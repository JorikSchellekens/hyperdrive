//! Native baseline: OpenZeppelin Governor with settings (delay 1, period 50,
//! threshold 0), simple counting, votes with a 4% quorum fraction and core
//! execution, like the wider OZ set's Gov.sol.

#[starknet::contract]
pub mod NativeGovernor {
    use openzeppelin_governance::governor::extensions::{
        GovernorCoreExecutionComponent, GovernorCountingSimpleComponent, GovernorSettingsComponent,
        GovernorVotesQuorumFractionComponent,
    };
    use openzeppelin_governance::governor::{DefaultConfig, GovernorComponent};
    use openzeppelin_introspection::src5::SRC5Component;
    use openzeppelin_utils::cryptography::snip12::SNIP12Metadata;
    use starknet::ContractAddress;

    component!(path: GovernorComponent, storage: governor, event: GovernorEvent);
    component!(path: GovernorSettingsComponent, storage: governor_settings, event: GovernorSettingsEvent);
    component!(path: GovernorCountingSimpleComponent, storage: governor_counting, event: GovernorCountingEvent);
    component!(
        path: GovernorVotesQuorumFractionComponent, storage: governor_votes, event: GovernorVotesEvent,
    );
    component!(path: GovernorCoreExecutionComponent, storage: governor_execution, event: GovernorExecutionEvent);
    component!(path: SRC5Component, storage: src5, event: SRC5Event);

    #[abi(embed_v0)]
    impl GovernorImpl = GovernorComponent::GovernorImpl<ContractState>;
    impl GovernorInternalImpl = GovernorComponent::InternalImpl<ContractState>;

    #[abi(embed_v0)]
    impl GovernorSettingsAdminImpl = GovernorSettingsComponent::GovernorSettingsAdminImpl<ContractState>;
    impl GovernorSettingsImpl = GovernorSettingsComponent::GovernorSettings<ContractState>;
    impl GovernorSettingsInternalImpl = GovernorSettingsComponent::InternalImpl<ContractState>;

    #[abi(embed_v0)]
    impl QuorumFractionImpl = GovernorVotesQuorumFractionComponent::QuorumFractionImpl<ContractState>;
    impl GovernorQuorumImpl = GovernorVotesQuorumFractionComponent::GovernorQuorum<ContractState>;
    impl GovernorVotesImpl = GovernorVotesQuorumFractionComponent::GovernorVotes<ContractState>;
    impl GovernorVotesInternalImpl = GovernorVotesQuorumFractionComponent::InternalImpl<ContractState>;

    impl GovernorCountingImpl = GovernorCountingSimpleComponent::GovernorCounting<ContractState>;
    impl GovernorExecutionImpl = GovernorCoreExecutionComponent::GovernorExecution<ContractState>;

    #[abi(embed_v0)]
    impl SRC5Impl = SRC5Component::SRC5Impl<ContractState>;

    #[storage]
    struct Storage {
        #[substorage(v0)]
        governor: GovernorComponent::Storage,
        #[substorage(v0)]
        governor_settings: GovernorSettingsComponent::Storage,
        #[substorage(v0)]
        governor_counting: GovernorCountingSimpleComponent::Storage,
        #[substorage(v0)]
        governor_votes: GovernorVotesQuorumFractionComponent::Storage,
        #[substorage(v0)]
        governor_execution: GovernorCoreExecutionComponent::Storage,
        #[substorage(v0)]
        src5: SRC5Component::Storage,
    }

    #[event]
    #[derive(Drop, starknet::Event)]
    enum Event {
        #[flat]
        GovernorEvent: GovernorComponent::Event,
        #[flat]
        GovernorSettingsEvent: GovernorSettingsComponent::Event,
        #[flat]
        GovernorCountingEvent: GovernorCountingSimpleComponent::Event,
        #[flat]
        GovernorVotesEvent: GovernorVotesQuorumFractionComponent::Event,
        #[flat]
        GovernorExecutionEvent: GovernorCoreExecutionComponent::Event,
        #[flat]
        SRC5Event: SRC5Component::Event,
    }

    pub impl SNIP12MetadataImpl of SNIP12Metadata {
        fn name() -> felt252 {
            'Gov'
        }
        fn version() -> felt252 {
            'v1'
        }
    }

    #[constructor]
    fn constructor(ref self: ContractState, votes_token: ContractAddress) {
        self.governor.initializer();
        self.governor_settings.initializer(1, 50, 0);
        // 4% (the denominator is 1000).
        self.governor_votes.initializer(votes_token, 40);
    }
}
