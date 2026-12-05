//! HdValue: a minimal ERC20 standing in for native value in the local
//! runner. On a network, the registry's value token is ETH or STRK instead;
//! the runtime only uses `balance_of`, `transfer`, `transfer_from` and
//! `approve` (snake_case Starknet ERC20 interface).

#[starknet::contract]
pub mod HdValue {
    use starknet::get_caller_address;
    use starknet::storage::{
        Map, StorageMapReadAccess, StorageMapWriteAccess, StoragePointerReadAccess, StoragePointerWriteAccess,
    };

    #[storage]
    struct Storage {
        balances: Map<felt252, u256>,
        allowances: Map<(felt252, felt252), u256>,
        admin: felt252,
    }

    #[constructor]
    fn constructor(ref self: ContractState) {
        let me: felt252 = get_caller_address().into();
        self.admin.write(me);
    }

    #[external(v0)]
    fn balance_of(self: @ContractState, account: felt252) -> u256 {
        self.balances.read(account)
    }

    #[external(v0)]
    fn allowance(self: @ContractState, owner: felt252, spender: felt252) -> u256 {
        self.allowances.read((owner, spender))
    }

    #[external(v0)]
    fn transfer(ref self: ContractState, recipient: felt252, amount: u256) -> bool {
        let me: felt252 = get_caller_address().into();
        move_(ref self, me, recipient, amount);
        true
    }

    #[external(v0)]
    fn transfer_from(ref self: ContractState, sender: felt252, recipient: felt252, amount: u256) -> bool {
        let me: felt252 = get_caller_address().into();
        let a = self.allowances.read((sender, me));
        assert(a >= amount, 'ERC20: insufficient allowance');
        self.allowances.write((sender, me), a - amount);
        move_(ref self, sender, recipient, amount);
        true
    }

    #[external(v0)]
    fn approve(ref self: ContractState, spender: felt252, amount: u256) -> bool {
        let me: felt252 = get_caller_address().into();
        self.allowances.write((me, spender), amount);
        true
    }

    /// Admin: create `amount` for `to` (test funding).
    #[external(v0)]
    fn mint(ref self: ContractState, to: felt252, amount: u256) {
        let me: felt252 = get_caller_address().into();
        assert(me == self.admin.read(), 'HdValue: not admin');
        self.balances.write(to, self.balances.read(to) + amount);
    }

    fn move_(ref self: ContractState, from: felt252, to: felt252, amount: u256) {
        let b = self.balances.read(from);
        assert(b >= amount, 'ERC20: insufficient balance');
        self.balances.write(from, b - amount);
        if from != to {
            self.balances.write(to, self.balances.read(to) + amount);
        } else {
            self.balances.write(to, b);
        }
    }
}
