//! Native baseline: OpenZeppelin ERC721 with Enumerable, URI storage and
//! AccessControl, like tests/oz HyperNFT (safe mint with a per-token URI by
//! MINTER_ROLE).

#[starknet::contract]
pub mod NativeERC721 {
    use openzeppelin_access::accesscontrol::{AccessControlComponent, DEFAULT_ADMIN_ROLE};
    use openzeppelin_introspection::src5::SRC5Component;
    use openzeppelin_token::erc721::extensions::{ERC721EnumerableComponent, ERC721URIStorageComponent};
    use openzeppelin_token::erc721::{ERC721Component, ERC721OwnerOfDefaultImpl};
    use starknet::ContractAddress;
    use starknet::storage::{StoragePointerReadAccess, StoragePointerWriteAccess};

    const MINTER_ROLE: felt252 = selector!("MINTER_ROLE");

    component!(path: ERC721Component, storage: erc721, event: ERC721Event);
    component!(path: ERC721EnumerableComponent, storage: erc721_enumerable, event: ERC721EnumerableEvent);
    component!(path: ERC721URIStorageComponent, storage: erc721_uri_storage, event: ERC721URIStorageEvent);
    component!(path: AccessControlComponent, storage: accesscontrol, event: AccessControlEvent);
    component!(path: SRC5Component, storage: src5, event: SRC5Event);

    #[abi(embed_v0)]
    impl ERC721MixinImpl = ERC721Component::ERC721MixinImpl<ContractState>;
    impl ERC721InternalImpl = ERC721Component::InternalImpl<ContractState>;
    impl ERC721TokenURIImpl = ERC721URIStorageComponent::ERC721TokenURIStorageImpl<ContractState>;

    #[abi(embed_v0)]
    impl ERC721EnumerableImpl = ERC721EnumerableComponent::ERC721EnumerableImpl<ContractState>;
    impl ERC721EnumerableInternalImpl = ERC721EnumerableComponent::InternalImpl<ContractState>;
    impl ERC721URIStorageInternalImpl = ERC721URIStorageComponent::InternalImpl<ContractState>;

    // The ERC721 mixin already exposes SRC5's supports_interface.
    #[abi(embed_v0)]
    impl AccessControlImpl = AccessControlComponent::AccessControlImpl<ContractState>;
    #[abi(embed_v0)]
    impl AccessControlCamelImpl = AccessControlComponent::AccessControlCamelImpl<ContractState>;
    impl AccessControlInternalImpl = AccessControlComponent::InternalImpl<ContractState>;

    #[storage]
    struct Storage {
        #[substorage(v0)]
        erc721: ERC721Component::Storage,
        #[substorage(v0)]
        erc721_enumerable: ERC721EnumerableComponent::Storage,
        #[substorage(v0)]
        erc721_uri_storage: ERC721URIStorageComponent::Storage,
        #[substorage(v0)]
        accesscontrol: AccessControlComponent::Storage,
        #[substorage(v0)]
        src5: SRC5Component::Storage,
        next: u256,
    }

    #[event]
    #[derive(Drop, starknet::Event)]
    enum Event {
        #[flat]
        ERC721Event: ERC721Component::Event,
        #[flat]
        ERC721EnumerableEvent: ERC721EnumerableComponent::Event,
        #[flat]
        ERC721URIStorageEvent: ERC721URIStorageComponent::Event,
        #[flat]
        AccessControlEvent: AccessControlComponent::Event,
        #[flat]
        SRC5Event: SRC5Component::Event,
    }

    impl ERC721HooksImpl of ERC721Component::ERC721HooksTrait<ContractState> {
        fn before_update(
            ref self: ERC721Component::ComponentState<ContractState>, to: ContractAddress, token_id: u256, auth: ContractAddress,
        ) {
            let mut contract_state = self.get_contract_mut();
            contract_state.erc721_enumerable.before_update(to, token_id);
        }
    }

    #[constructor]
    fn constructor(ref self: ContractState, admin: ContractAddress) {
        self.erc721.initializer("Hyper NFT", "HNFT", "ipfs://hyper/");
        self.erc721_enumerable.initializer();
        self.accesscontrol.initializer();
        self.accesscontrol._grant_role(DEFAULT_ADMIN_ROLE, admin);
        self.accesscontrol._grant_role(MINTER_ROLE, admin);
    }

    #[external(v0)]
    fn mint(ref self: ContractState, to: ContractAddress, uri: ByteArray) -> u256 {
        self.accesscontrol.assert_only_role(MINTER_ROLE);
        let id = self.next.read();
        self.next.write(id + 1);
        self.erc721.safe_mint(to, id, array![].span());
        self.erc721_uri_storage.set_token_uri(id, uri);
        id
    }
}
