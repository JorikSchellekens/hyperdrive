//! HdAttestations: who rebuilt which Ethereum contract into which Starknet
//! classes, with which hyperdrive. One deployment per network.
//!
//! Anyone may attest: an attestation is a claim signed by its sender (the
//! attester), not a fact the contract checks. Readers pick the attesters
//! they trust. The owner curates: it marks attestations featured (shown
//! first by the explorer) and flags revoked ones (a bad build, a wrong
//! address); it cannot edit or delete a record. Every write emits an event.
//!
//! Gas: one attestation writes the record (15 felts), one index entry per
//! address and the counters; nothing iterates over storage on writes.

/// What an attester claims.
#[derive(Copy, Drop, Serde, PartialEq, Debug, starknet::Store)]
pub struct Claim {
    /// EIP-155 chain id of the Ethereum contract (1 = mainnet).
    pub chain_id: u64,
    /// The Ethereum contract's address (160 bits).
    pub eth_address: felt252,
    /// keccak256 of the Ethereum contract's runtime code (as Sourcify
    /// matched it): pins the exact Ethereum code, not only its address.
    pub code_hash: u256,
    /// The Starknet contract built from it, or 0 for a class-only claim
    /// ("these sources build to these classes").
    pub starknet_address: starknet::ContractAddress,
    /// Class hash of the main class (it embeds the part class hashes).
    pub main_class: felt252,
    /// Poseidon of [main, parts...]: every class of the build.
    pub classes_hash: felt252,
    /// hyperdrive release as a short string (`'0.1.0'`).
    pub hyperdrive_version: felt252,
    /// hyperdrive git commit (the first 31 hex characters as a short string).
    pub hyperdrive_commit: felt252,
    /// Hash of the build configuration: hyperdrive.toml, the solc version
    /// and settings, remappings (see `hyperdrive verify --json`).
    pub config_hash: felt252,
    /// 0 rebuild (the attester rebuilt the classes from source), 1 zk (a
    /// proof of the build; reserved).
    pub kind: u8,
}

/// A stored attestation.
#[derive(Copy, Drop, Serde, PartialEq, Debug, starknet::Store)]
pub struct Attestation {
    pub claim: Claim,
    pub attester: starknet::ContractAddress,
    pub timestamp: u64,
    pub featured: bool,
    pub revoked: bool,
}

pub const KIND_REBUILD: u8 = 0;
pub const KIND_ZK: u8 = 1;

#[starknet::interface]
pub trait IAttestations<T> {
    /// Record a claim from the caller; returns its id (from 1).
    fn attest(ref self: T, claim: Claim) -> u64;
    fn get(self: @T, id: u64) -> Attestation;
    /// Number of attestations; ids run from 1 to count.
    fn count(self: @T) -> u64;
    /// Ids of the attestations of an Ethereum contract, oldest first.
    fn by_ethereum(self: @T, chain_id: u64, eth_address: felt252) -> Array<u64>;
    /// Ids of the attestations naming a Starknet contract, oldest first.
    fn by_starknet(self: @T, starknet_address: starknet::ContractAddress) -> Array<u64>;
    /// Ids currently featured, in the order they were first featured.
    fn featured(self: @T) -> Array<u64>;
    /// Owner: feature or unfeature an attestation.
    fn set_featured(ref self: T, id: u64, featured: bool);
    /// Owner: flag an attestation revoked (or clear the flag), with a reason.
    fn set_revoked(ref self: T, id: u64, revoked: bool, reason: felt252);
    fn owner(self: @T) -> starknet::ContractAddress;
    fn transfer_ownership(ref self: T, new_owner: starknet::ContractAddress);
}

#[starknet::contract]
pub mod HdAttestations {
    use starknet::storage::{
        Map, StorageMapReadAccess, StorageMapWriteAccess, StoragePointerReadAccess, StoragePointerWriteAccess,
    };
    use starknet::{ContractAddress, get_block_timestamp, get_caller_address};
    use super::{Attestation, Claim, KIND_ZK};

    #[storage]
    struct Storage {
        owner: ContractAddress,
        count: u64,
        records: Map<u64, Attestation>,
        /// (chain id, Ethereum address) -> number of attestations, and the
        /// i-th one's id under (chain id, address, i).
        eth_count: Map<(u64, felt252), u64>,
        eth_ids: Map<(u64, felt252, u64), u64>,
        sn_count: Map<ContractAddress, u64>,
        sn_ids: Map<(ContractAddress, u64), u64>,
        /// Every id ever featured, once, in order; `records[id].featured`
        /// says whether it still is.
        featured_count: u64,
        featured_ids: Map<u64, u64>,
        ever_featured: Map<u64, bool>,
    }

    // Events, emitted directly (the same layout `#[derive(starknet::Event)]`
    // gives, without the derive):
    //   Attested             keys [selector, id, eth_address, starknet_address]
    //                        data [chain_id, main_class, attester, kind]
    //   Featured             keys [selector, id]  data [featured]
    //   Revoked              keys [selector, id]  data [revoked, reason]
    //   OwnershipTransferred keys [selector]      data [previous, new_owner]
    fn emit(keys: Array<felt252>, data: Array<felt252>) {
        starknet::syscalls::emit_event_syscall(keys.span(), data.span()).unwrap();
    }

    fn flag(b: bool) -> felt252 {
        if b {
            1
        } else {
            0
        }
    }

    #[constructor]
    fn constructor(ref self: ContractState, owner: ContractAddress) {
        assert(owner.into() != 0_felt252, 'att: zero owner');
        self.owner.write(owner);
    }

    fn only_owner(self: @ContractState) {
        assert(get_caller_address() == self.owner.read(), 'att: not owner');
    }

    fn existing(self: @ContractState, id: u64) {
        assert(id != 0 && id <= self.count.read(), 'att: no such attestation');
    }

    #[abi(embed_v0)]
    impl AttestationsImpl of super::IAttestations<ContractState> {
        fn attest(ref self: ContractState, claim: Claim) -> u64 {
            assert(claim.kind <= KIND_ZK, 'att: unknown kind');
            assert(claim.eth_address != 0, 'att: zero eth address');
            let eth: u256 = claim.eth_address.into();
            assert(eth < 0x10000000000000000000000000000000000000000_u256, 'att: eth address over 160 bits');
            assert(claim.main_class != 0, 'att: zero class');
            let attester = get_caller_address();
            let id = self.count.read() + 1;
            self.count.write(id);
            self
                .records
                .write(id, Attestation { claim, attester, timestamp: get_block_timestamp(), featured: false, revoked: false });
            let ek = (claim.chain_id, claim.eth_address);
            let n = self.eth_count.read(ek);
            self.eth_ids.write((claim.chain_id, claim.eth_address, n), id);
            self.eth_count.write(ek, n + 1);
            if claim.starknet_address.into() != 0_felt252 {
                let n = self.sn_count.read(claim.starknet_address);
                self.sn_ids.write((claim.starknet_address, n), id);
                self.sn_count.write(claim.starknet_address, n + 1);
            }
            emit(
                array![selector!("Attested"), id.into(), claim.eth_address, claim.starknet_address.into()],
                array![claim.chain_id.into(), claim.main_class, attester.into(), claim.kind.into()],
            );
            id
        }

        fn get(self: @ContractState, id: u64) -> Attestation {
            existing(self, id);
            self.records.read(id)
        }

        fn count(self: @ContractState) -> u64 {
            self.count.read()
        }

        fn by_ethereum(self: @ContractState, chain_id: u64, eth_address: felt252) -> Array<u64> {
            let n = self.eth_count.read((chain_id, eth_address));
            let mut out = array![];
            let mut i = 0;
            while i != n {
                out.append(self.eth_ids.read((chain_id, eth_address, i)));
                i += 1;
            }
            out
        }

        fn by_starknet(self: @ContractState, starknet_address: ContractAddress) -> Array<u64> {
            let n = self.sn_count.read(starknet_address);
            let mut out = array![];
            let mut i = 0;
            while i != n {
                out.append(self.sn_ids.read((starknet_address, i)));
                i += 1;
            }
            out
        }

        fn featured(self: @ContractState) -> Array<u64> {
            let n = self.featured_count.read();
            let mut out = array![];
            let mut i = 0;
            while i != n {
                let id = self.featured_ids.read(i);
                if self.records.read(id).featured {
                    out.append(id);
                }
                i += 1;
            }
            out
        }

        fn set_featured(ref self: ContractState, id: u64, featured: bool) {
            only_owner(@self);
            existing(@self, id);
            let mut r = self.records.read(id);
            r.featured = featured;
            self.records.write(id, r);
            if featured && !self.ever_featured.read(id) {
                self.ever_featured.write(id, true);
                let n = self.featured_count.read();
                self.featured_ids.write(n, id);
                self.featured_count.write(n + 1);
            }
            emit(array![selector!("Featured"), id.into()], array![flag(featured)]);
        }

        fn set_revoked(ref self: ContractState, id: u64, revoked: bool, reason: felt252) {
            only_owner(@self);
            existing(@self, id);
            let mut r = self.records.read(id);
            r.revoked = revoked;
            self.records.write(id, r);
            emit(array![selector!("Revoked"), id.into()], array![flag(revoked), reason]);
        }

        fn owner(self: @ContractState) -> ContractAddress {
            self.owner.read()
        }

        fn transfer_ownership(ref self: ContractState, new_owner: ContractAddress) {
            only_owner(@self);
            assert(new_owner.into() != 0_felt252, 'att: zero owner');
            let previous = self.owner.read();
            self.owner.write(new_owner);
            emit(array![selector!("OwnershipTransferred")], array![previous.into(), new_owner.into()]);
        }
    }
}
