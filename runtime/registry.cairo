//! HdRegistry: the alias registry shared by all hyperdrive contracts on a
//! chain (one deployment per network). See runtime/rt/alias.cairo.

#[starknet::contract]
pub mod HdRegistry {
    use core::keccak::compute_keccak_byte_array;
    use starknet::get_caller_address;
    use starknet::SyscallResultTrait;
    use starknet::syscalls::call_contract_syscall;
    use starknet::storage::{
        Map, StorageMapReadAccess, StorageMapWriteAccess, StoragePointerReadAccess, StoragePointerWriteAccess,
    };

    const LOW160: u256 = 0xffffffffffffffffffffffffffffffffffffffff;

    #[storage]
    struct Storage {
        by_alias: Map<u256, felt252>,
        by_address: Map<felt252, u256>,
        nonce: Map<felt252, u64>,
        /// Alias the next contract of a deployer gets instead of its CREATE address.
        pinned: Map<felt252, u256>,
        admin: felt252,
        value_token: felt252,
        /// Aliases claimed by accounts (`claim`): registered, but without code.
        claimed: Map<u256, bool>,
        /// Declared classes by Solidity contract name (its selector), for `new`.
        classes: Map<felt252, felt252>,
        /// Adapter class for aliases linked to native Cairo contracts.
        adapters: Map<u256, felt252>,
        /// Deployed external libraries by name (its selector), for linkersymbol.
        libraries: Map<felt252, u256>,
        /// Value escrowed by a creator for its next child (`new C{value: v}`).
        endowment: Map<felt252, u256>,
        /// Low 160 bits of a registered contract's Starknet address -> that
        /// address (the first one registered with those bits): how contracts
        /// that see every contract at those bits (`contract_aliases =
        /// "starknet"`) reach contracts registered under another alias.
        by_low: Map<u256, felt252>,
        /// Low 160 bits of an account's Starknet address -> that account,
        /// recorded by the account itself (`register_account`): how a
        /// contract that sees the account at those bits pays it value.
        accounts: Map<u256, felt252>,
    }

    /// Address mode bits (rt::alias, hyperdrive.toml `[addresses]`): the
    /// contract ignores claims and sees every account as its low 160 bits.
    const ACCOUNTS_LOW160: u8 = 1;
    /// The contract's alias is the low 160 bits of its Starknet address.
    const STARKNET_ALIASES: u8 = 2;

    #[constructor]
    fn constructor(ref self: ContractState) {
        // The account that sent the deploying transaction: on a network the
        // caller is the Universal Deployer, which could not administer.
        let me: felt252 = starknet::get_tx_info().unbox().account_contract_address.into();
        self.admin.write(me);
    }

    fn only_admin(self: @ContractState) {
        let me: felt252 = get_caller_address().into();
        assert(me == self.admin.read(), 'hd: not registry admin');
    }

    fn free_alias(self: @ContractState, alias: u256) {
        assert(alias != 0 && alias == alias & LOW160, 'hd: bad alias');
        assert(self.by_alias.read(alias) == 0, 'hd: alias taken');
        assert(self.accounts.read(alias) == 0, 'hd: alias taken');
    }

    /// An account makes itself payable by contracts that see it at the low
    /// 160 bits of its Starknet address (every account, by default): it
    /// records `accounts[low160(caller)] := caller`, which `resolve_with`
    /// returns as a non-contract. Without it a contract cannot recover an
    /// account above 2^160 from those bits, and value sent to it fails
    /// (HD0112). No arguments: the caller registers only itself. Refused if
    /// those bits are a registered alias (contract, link, claim), the low
    /// bits of a registered contract, or another account's, or if the
    /// caller is a registered contract. Calling it again is a no-op.
    #[external(v0)]
    fn register_account(ref self: ContractState) {
        let me: felt252 = get_caller_address().into();
        let l = low160(me);
        assert(l != 0, 'hd: bad alias');
        let own = self.by_address.read(me);
        assert(own == 0 || self.claimed.read(own), 'hd: registered contract');
        let prev = self.accounts.read(l);
        if prev == me {
            return;
        }
        assert(prev == 0, 'hd: alias taken');
        assert(self.by_alias.read(l) == 0, 'hd: alias taken');
        assert(self.by_low.read(l) == 0, 'hd: alias taken');
        self.accounts.write(l, me);
        // Event `AccountRegistered`: data [account, alias.low, alias.high].
        starknet::syscalls::emit_event_syscall(
            array![selector!("AccountRegistered")].span(), array![me, l.low.into(), l.high.into()].span(),
        )
            .unwrap();
    }

    /// The account registered under `alias` (`register_account`), or 0.
    #[external(v0)]
    fn account_of(self: @ContractState, alias: u256) -> felt252 {
        self.accounts.read(alias)
    }

    /// Admin: the next contract `deployer` deploys is registered under
    /// `alias`. Used for links: a contract the source expects at a fixed
    /// Ethereum address (`[links] X = { translate = ... }`).
    #[external(v0)]
    fn pin(ref self: ContractState, deployer: felt252, alias: u256) {
        only_admin(@self);
        free_alias(@self, alias);
        self.pinned.write(deployer, alias);
    }

    /// Admin: the class `new Name(...)` deploys. `name` is the selector of
    /// the Solidity contract name.
    #[external(v0)]
    fn declare(ref self: ContractState, name: felt252, class_hash: felt252) {
        only_admin(@self);
        self.classes.write(name, class_hash);
    }

    /// Admin: `linkersymbol("...:Name")` resolves to `alias`.
    #[external(v0)]
    fn set_library(ref self: ContractState, name: felt252, alias: u256) {
        only_admin(@self);
        self.libraries.write(name, alias);
    }

    #[external(v0)]
    fn library(self: @ContractState, name: felt252) -> u256 {
        self.libraries.read(name)
    }

    #[external(v0)]
    fn class_of(self: @ContractState, name: felt252) -> felt252 {
        self.classes.read(name)
    }

    /// Admin, once: the ERC20 that stands in for native value (HD0110).
    #[external(v0)]
    fn set_value_token(ref self: ContractState, token: felt252) {
        only_admin(@self);
        assert(self.value_token.read() == 0, 'hd: value token already set');
        self.value_token.write(token);
    }

    #[external(v0)]
    fn value_token(self: @ContractState) -> felt252 {
        self.value_token.read()
    }

    /// Admin: resolve `alias` to an existing Starknet contract
    /// (`[links] X = { native = ... }`).
    #[external(v0)]
    fn link(ref self: ContractState, alias: u256, target: felt252) {
        only_admin(@self);
        free_alias(@self, alias);
        assert(self.accounts.read(low160(target)) == 0, 'hd: alias taken');
        self.by_alias.write(alias, target);
        if self.by_address.read(target) == 0 {
            self.by_address.write(target, alias);
        }
        record_low(ref self, target);
    }

    fn low160(addr: felt252) -> u256 {
        let w: u256 = addr.into();
        w & LOW160
    }

    /// `by_low(low160(addr)) := addr` unless those bits are already taken.
    fn record_low(ref self: ContractState, addr: felt252) {
        let l = low160(addr);
        if self.by_low.read(l) == 0 {
            self.by_low.write(l, addr);
        }
    }

    /// Called by a new contract from its constructor: assigns and records the
    /// alias `keccak256(rlp([alias(deployer), nonce(deployer)]))[12..]`.
    /// Value-token call by the registry; fails the transaction if refused.
    fn token_call(self: @ContractState, sel: felt252, args: Array<felt252>) {
        let ret = call_contract_syscall(self.value_token.read().try_into().unwrap(), sel, args.span())
            .unwrap_syscall();
        assert(ret.len() > 0 && *ret[0] != 0, 'hd: value transfer failed');
    }

    /// Called by a contract about to run `create` with value: escrows
    /// `amount` (pulled from the caller, who approved it) for its next child,
    /// which receives it when it registers, before its constructor runs.
    #[external(v0)]
    fn fund_create(ref self: ContractState, amount: u256) {
        let me: felt252 = get_caller_address().into();
        let reg: felt252 = starknet::get_contract_address().into();
        token_call(@self, selector!("transfer_from"), array![me, reg, amount.low.into(), amount.high.into()]);
        self.endowment.write(me, self.endowment.read(me) + amount);
    }

    /// Returns (alias, value): the value the deployer escrowed, now moved
    /// to the new contract. `register_with(deployer, 0)`: the alias of a
    /// contract built with `ethereum_accounts = true` and CREATE aliases.
    #[external(v0)]
    fn register(ref self: ContractState, deployer: felt252) -> (u256, u256) {
        register_impl(ref self, deployer, 0)
    }

    /// Called by a new contract from its constructor, with its address
    /// mode (bits ACCOUNTS_LOW160, STARKNET_ALIASES). The alias is a pinned
    /// alias if the deployer has one; else with STARKNET_ALIASES the low
    /// 160 bits of the caller's own Starknet address; else its CREATE
    /// address `keccak256(rlp([d, nonce(deployer)]))[12..]`, where d is the
    /// deployer as the new contract sees it: its registered alias, but with
    /// ACCOUNTS_LOW160 a claimed account counts as its low 160 bits. The
    /// alias is computed here, never chosen by the caller, and must be free.
    /// The deployer's nonce advances in every mode.
    #[external(v0)]
    fn register_with(ref self: ContractState, deployer: felt252, mode: u8) -> (u256, u256) {
        register_impl(ref self, deployer, mode)
    }

    fn register_impl(ref self: ContractState, deployer: felt252, mode: u8) -> (u256, u256) {
        let me: felt252 = get_caller_address().into();
        assert(self.by_address.read(me) == 0, 'hd: already registered');
        let reg = self.by_address.read(deployer);
        // Contracts start at nonce 1 (EIP-161), accounts at 0.
        let base = if reg != 0 && !self.claimed.read(reg) {
            1
        } else {
            0
        };
        let n = self.nonce.read(deployer) + base;
        self.nonce.write(deployer, n + 1 - base);
        let value: u256 = self.endowment.read(deployer);
        if value != 0 {
            self.endowment.write(deployer, 0);
            token_call(@self, selector!("transfer"), array![me, value.low.into(), value.high.into()]);
        }
        let pinned = self.pinned.read(deployer);
        let a = if pinned != 0 {
            self.pinned.write(deployer, 0);
            pinned
        } else if mode & STARKNET_ALIASES != 0 {
            low160(me)
        } else {
            let d = if mode & ACCOUNTS_LOW160 != 0 {
                contract_alias_or_low(@self, deployer)
            } else {
                alias_or_low(@self, deployer)
            };
            create_address(d, n)
        };
        assert(a != 0, 'hd: bad alias');
        assert(self.by_alias.read(a) == 0, 'hd: alias taken');
        // Registered accounts keep their low 160 bits: neither the alias
        // nor the contract's own low bits (`by_low`) may be one of them.
        assert(self.accounts.read(a) == 0, 'hd: alias taken');
        assert(self.accounts.read(low160(me)) == 0, 'hd: alias taken');
        self.by_alias.write(a, me);
        self.by_address.write(me, a);
        record_low(ref self, me);
        // Event `Registered`: data [contract, alias.low, alias.high]. Lets
        // tools find contracts created by other contracts.
        starknet::syscalls::emit_event_syscall(
            array![selector!("Registered")].span(), array![me, a.low.into(), a.high.into()].span(),
        )
            .unwrap();
        (a, value)
    }

    /// Called by a contract about to run CREATE2: its next child gets the
    /// alias `keccak256(0xff ++ alias(caller) ++ salt ++ inithash)[12..]`.
    /// Computed here, so a contract cannot choose an arbitrary alias.
    #[external(v0)]
    fn pin_create2(ref self: ContractState, salt: u256, inithash: u256) -> u256 {
        let me: felt252 = get_caller_address().into();
        let a = create2_address(alias_or_low(@self, me), salt, inithash);
        self.pinned.write(me, a);
        a
    }

    /// Called by a contract whose CREATE or CREATE2 failed: the EVM keeps
    /// the creator's nonce increment even though the child's registration
    /// was rolled back with its constructor. Also drops a CREATE2 pin.
    #[external(v0)]
    fn create_failed(ref self: ContractState) {
        let me: felt252 = get_caller_address().into();
        self.nonce.write(me, self.nonce.read(me) + 1);
        self.pinned.write(me, 0);
        // Refund value escrowed for the child that was not created.
        let value: u256 = self.endowment.read(me);
        if value != 0 {
            self.endowment.write(me, 0);
            token_call(@self, selector!("transfer"), array![me, value.low.into(), value.high.into()]);
        }
    }

    /// An account proves control of an Ethereum key and takes that key's
    /// address as its alias, so `msg.sender` is the same on both chains.
    /// The signature is EIP-191 `personal_sign` over the caller's Starknet
    /// address as 32 big-endian bytes.
    #[external(v0)]
    fn claim(ref self: ContractState, eth: u256, r: u256, s: u256, y_parity: bool) {
        let me: felt252 = get_caller_address().into();
        assert(self.by_address.read(me) == 0, 'hd: already registered');
        free_alias(@self, eth);
        let mut m: ByteArray = "\x19Ethereum Signed Message:\n32";
        let w: u256 = me.into();
        let mut k: u32 = 32;
        while k > 0 {
            k -= 1;
            let byte = (w / pow256(k)) % 0x100;
            m.append_byte(byte.try_into().unwrap());
        }
        let h = compute_keccak_byte_array(@m);
        let hash = u256 {
            high: core::integer::u128_byte_reverse(h.low), low: core::integer::u128_byte_reverse(h.high),
        };
        let eth_felt: felt252 = eth.try_into().unwrap();
        let addr: starknet::EthAddress = eth_felt.try_into().unwrap();
        starknet::eth_signature::verify_eth_signature(hash, starknet::secp256_trait::Signature { r, s, y_parity }, addr);
        self.by_alias.write(eth, me);
        self.by_address.write(me, eth);
        self.claimed.write(eth, true);
    }

    /// Alias of a registered Starknet address, or 0.
    #[external(v0)]
    fn alias_of(self: @ContractState, addr: felt252) -> u256 {
        self.by_address.read(addr)
    }

    /// Alias of a registered contract (or native link), or 0: unlike
    /// `alias_of`, 0 also for an account that claimed an Ethereum address.
    /// Contracts that ignore claims (ACCOUNTS_LOW160) see every account as
    /// its low 160 bits.
    #[external(v0)]
    fn contract_alias_of(self: @ContractState, addr: felt252) -> u256 {
        let a = self.by_address.read(addr);
        if a != 0 && self.claimed.read(a) {
            0
        } else {
            a
        }
    }

    /// `resolve` for a contract with address mode `mode`: with
    /// ACCOUNTS_LOW160 a claimed alias counts as unregistered; with
    /// STARKNET_ALIASES an alias registered by no one is looked up among the
    /// low 160 bits of registered contracts' Starknet addresses (`by_low`).
    #[external(v0)]
    fn resolve_with(self: @ContractState, alias: u256, mode: u8) -> (felt252, bool, felt252) {
        let mut a = self.by_alias.read(alias);
        let claimed = a != 0 && self.claimed.read(alias);
        if claimed && mode & ACCOUNTS_LOW160 != 0 {
            a = 0;
        }
        if a == 0 {
            if mode & STARKNET_ALIASES != 0 {
                let l = self.by_low.read(alias);
                if l != 0 {
                    return (l, true, 0);
                }
            }
            // An account that registered its low 160 bits, in every mode.
            return (self.accounts.read(alias), false, 0);
        }
        (a, !claimed, self.adapters.read(alias))
    }

    /// Starknet address registered under an alias (0 if none), whether it
    /// is a contract (false for accounts that claimed their alias), and the
    /// adapter class to call it through (0: it speaks `__evm_call`).
    #[external(v0)]
    fn resolve(self: @ContractState, alias: u256) -> (felt252, bool, felt252) {
        let a = self.by_alias.read(alias);
        if a == 0 {
            return (self.accounts.read(alias), false, 0);
        }
        (a, !self.claimed.read(alias), self.adapters.read(alias))
    }

    /// Admin: calls to the native contract linked at `alias` go through
    /// `adapter_class` (`[links] X = { native = ..., adapter = ... }`).
    #[external(v0)]
    fn set_adapter(ref self: ContractState, alias: u256, adapter_class: felt252) {
        only_admin(@self);
        assert(self.by_alias.read(alias) != 0, 'hd: link the alias first');
        self.adapters.write(alias, adapter_class);
    }

    fn alias_or_low(self: @ContractState, addr: felt252) -> u256 {
        let r = self.by_address.read(addr);
        if r != 0 {
            return r;
        }
        low160(addr)
    }

    /// `alias_or_low`, with claimed accounts as their low 160 bits.
    fn contract_alias_or_low(self: @ContractState, addr: felt252) -> u256 {
        let r = self.by_address.read(addr);
        if r != 0 && !self.claimed.read(r) {
            return r;
        }
        low160(addr)
    }

    /// The EVM CREATE2 address: keccak256(0xff ++ sender ++ salt ++ inithash)[12..].
    pub fn create2_address(sender: u256, salt: u256, inithash: u256) -> u256 {
        let mut b: ByteArray = "";
        b.append_byte(0xff);
        let mut k: u32 = 20;
        while k > 0 {
            k -= 1;
            b.append_byte(((sender / pow256(k)) % 0x100).try_into().unwrap());
        }
        b.append_word(salt.high.into(), 16);
        b.append_word(salt.low.into(), 16);
        b.append_word(inithash.high.into(), 16);
        b.append_word(inithash.low.into(), 16);
        let h = compute_keccak_byte_array(@b);
        let be = u256 {
            high: core::integer::u128_byte_reverse(h.low), low: core::integer::u128_byte_reverse(h.high),
        };
        be & LOW160
    }

    /// The EVM CREATE address for `sender` at `nonce`.
    pub fn create_address(sender: u256, nonce: u64) -> u256 {
        // rlp(nonce)
        let mut n: ByteArray = "";
        if nonce == 0 {
            n.append_byte(0x80);
        } else if nonce < 0x80 {
            n.append_byte(nonce.try_into().unwrap());
        } else {
            let mut be: ByteArray = "";
            let mut x = nonce;
            while x != 0 {
                be.append_byte((x % 0x100).try_into().unwrap());
                x = x / 0x100;
            }
            n.append_byte(0x80 + be.len().try_into().unwrap());
            let mut i = be.len();
            while i > 0 {
                i -= 1;
                n.append_byte(be[i]);
            }
        }
        let mut b: ByteArray = "";
        b.append_byte(0xc0 + 21 + n.len().try_into().unwrap());
        b.append_byte(0x94);
        let mut k: u32 = 20;
        while k > 0 {
            k -= 1;
            let byte = (sender / pow256(k)) % 0x100;
            b.append_byte(byte.try_into().unwrap());
        }
        b.append(@n);
        let h = compute_keccak_byte_array(@b);
        // compute_keccak_byte_array returns the digest little-endian.
        let be = u256 {
            high: core::integer::u128_byte_reverse(h.low), low: core::integer::u128_byte_reverse(h.high),
        };
        be & LOW160
    }

    fn pow256(k: u32) -> u256 {
        let mut r: u256 = 1;
        let mut i = 0;
        while i < k {
            r = r * 0x100;
            i += 1;
        }
        r
    }
}
