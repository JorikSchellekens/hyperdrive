//! HdRegistry: the alias registry shared by all hyperdrive contracts on a
//! chain (one deployment per network). See runtime/rt/alias.cairo.

#[starknet::contract]
pub mod HdRegistry {
    use core::keccak::compute_keccak_byte_array;
    use starknet::get_caller_address;
    use starknet::storage::{Map, StorageMapReadAccess, StorageMapWriteAccess};

    const LOW160: u256 = 0xffffffffffffffffffffffffffffffffffffffff;

    #[storage]
    struct Storage {
        by_alias: Map<u256, felt252>,
        by_address: Map<felt252, u256>,
        nonce: Map<felt252, u64>,
    }

    /// Called by a new contract from its constructor: assigns and records the
    /// alias `keccak256(rlp([alias(deployer), nonce(deployer)]))[12..]`.
    #[external(v0)]
    fn register(ref self: ContractState, deployer: felt252) -> u256 {
        let me: felt252 = get_caller_address().into();
        assert(self.by_address.read(me) == 0, 'hd: already registered');
        let d = alias_or_low(@self, deployer);
        let n = self.nonce.read(deployer);
        self.nonce.write(deployer, n + 1);
        let a = create_address(d, n);
        assert(self.by_alias.read(a) == 0, 'hd: alias taken');
        self.by_alias.write(a, me);
        self.by_address.write(me, a);
        a
    }

    /// Alias of a registered Starknet address, or 0.
    #[external(v0)]
    fn alias_of(self: @ContractState, addr: felt252) -> u256 {
        self.by_address.read(addr)
    }

    /// Starknet address registered under an alias, or 0.
    #[external(v0)]
    fn resolve(self: @ContractState, alias: u256) -> felt252 {
        self.by_alias.read(alias)
    }

    fn alias_or_low(self: @ContractState, addr: felt252) -> u256 {
        let r = self.by_address.read(addr);
        if r != 0 {
            return r;
        }
        let w: u256 = addr.into();
        w & LOW160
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
