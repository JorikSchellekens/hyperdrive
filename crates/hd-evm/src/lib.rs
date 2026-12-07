//! Reference execution on revm: the ground truth hyperdrive is compared
//! against. Runs solc's IR-pipeline bytecode for the same contract.

use anyhow::{Result, anyhow};
use revm::context::{BlockEnv, CfgEnv, TxEnv};
use revm::context_interface::result::{ExecutionResult, Output};
use revm::database::{CacheDB, EmptyDB};
use revm::handler::{MainnetContext, MainnetEvm};
use revm::primitives::{Address, Bytes, TxKind, U256};
use revm::context_interface::CreateScheme;
use revm::interpreter::{CreateInputs, CreateOutcome};
use revm::{Context, DatabaseRef, ExecuteCommitEvm, InspectCommitEvm, Inspector, MainBuilder, MainContext};

/// How a call ended on the EVM.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Outcome {
    Success(Vec<u8>),
    Revert(Vec<u8>),
    /// Exceptional halt (invalid opcode, out of gas, ...).
    Halt(String),
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Log {
    /// Emitting contract.
    pub address: Address,
    pub topics: Vec<[u8; 32]>,
    pub data: Vec<u8>,
}

#[derive(Debug, Clone)]
pub struct CallResult {
    pub outcome: Outcome,
    pub logs: Vec<Log>,
    pub gas_used: u64,
}

type Ctx = MainnetContext<CacheDB<EmptyDB>>;

/// A contract creation about to run (CREATE, CREATE2 or a creation
/// transaction), as a [`CreateHook`] sees it.
#[derive(Debug, Clone)]
pub struct CreateRequest {
    pub creator: Address,
    /// The CREATE2 salt, None for CREATE and creation transactions.
    pub salt: Option<U256>,
    pub init_code: Vec<u8>,
    pub value: U256,
    /// The creator's balance before the creation.
    pub creator_balance: U256,
}

/// Chooses the address of each contract creation (None: the EVM's own).
/// The local runner uses it to put contracts where the Starknet side's
/// address mode puts them (`contract_aliases = "starknet"`).
pub type CreateHook = Box<dyn FnMut(&CreateRequest) -> Option<Address>>;

/// The inspector behind [`Evm::set_create_hook`].
#[derive(Default)]
pub struct Hook {
    f: Option<CreateHook>,
}

impl Inspector<Ctx> for Hook {
    fn create(&mut self, ctx: &mut Ctx, inputs: &mut CreateInputs) -> Option<CreateOutcome> {
        let f = self.f.as_mut()?;
        let creator = inputs.caller();
        let creator_balance = revm::context_interface::JournalTr::load_account(&mut ctx.journaled_state, creator).map(|a| a.data.info.balance).unwrap_or_default();
        let salt = match inputs.scheme() {
            CreateScheme::Create2 { salt } => Some(salt),
            _ => None,
        };
        let req = CreateRequest { creator, salt, init_code: inputs.init_code().to_vec(), value: inputs.value(), creator_balance };
        if let Some(address) = f(&req) {
            inputs.set_scheme(CreateScheme::Custom { address });
        }
        None
    }
}

pub struct Evm {
    evm: MainnetEvm<Ctx, Hook>,
    pub timestamp: u64,
    pub number: u64,
}

impl Default for Evm {
    fn default() -> Self {
        Self::new()
    }
}

/// `'SN_LOCAL'`: the chain id of the local Starknet runner, as a number.
pub const CHAIN_ID: u64 = 0x534e5f4c4f43414c;

/// A 160-bit address from the low bytes of a word-sized integer.
pub fn address(v: u128) -> Address {
    let mut b = [0u8; 20];
    b[4..].copy_from_slice(&v.to_be_bytes());
    Address::from(b)
}

/// Block n's hash on the local chains: (n + 1) * 0x9e3779b97f4a7c15f39cc0605cedc835
/// (below 2^192, so also a felt). The Starknet harness sets the same values
/// (hd_lower::contract::TEST_BLOCK_HASH_FACTOR).
pub fn test_block_hash(n: u64) -> [u8; 32] {
    (U256::from(n) + U256::from(1)).wrapping_mul(U256::from(0x9e3779b97f4a7c15f39cc0605cedc835u128)).to_be_bytes()
}

impl Evm {
    pub fn new() -> Self {
        let ctx = Context::mainnet().with_db(CacheDB::<EmptyDB>::default()).modify_cfg_chained(|c: &mut CfgEnv| {
            c.disable_nonce_check = true;
            // The local runner's Starknet chain id, so block.chainid agrees.
            c.chain_id = CHAIN_ID;
        });
        Evm { evm: ctx.build_mainnet_with_inspector(Hook::default()), timestamp: 1_700_000_000, number: 1 }
    }

    /// Choose contract creation addresses from now on (see [`CreateHook`]).
    pub fn set_create_hook(&mut self, f: CreateHook) {
        self.evm.inspector.f = Some(f);
    }

    fn set_block(&mut self) {
        let (t, n) = (self.timestamp, self.number);
        let block: &mut BlockEnv = &mut self.evm.ctx.block;
        block.timestamp = U256::from(t);
        block.number = U256::from(n);
        block.basefee = 0;
        // PREVRANDAO (and DIFFICULTY) is what hyperdrive's rt::env::prevrandao
        // gives on the runner's Starknet: the hash of block n - 10, else 0.
        let r = if n >= 10 { test_block_hash(n - 10) } else { [0u8; 32] };
        block.prevrandao = Some(r.into());
        block.difficulty = U256::from_be_bytes(r);
        // BLOCKHASH sees the hashes the local Starknet runner gives
        // get_block_hash_syscall (hd_lower's TEST_BLOCK_HASH_FACTOR).
        let hashes = &mut self.evm.ctx.journaled_state.database.cache.block_hashes;
        for b in n.saturating_sub(256)..n {
            hashes.entry(U256::from(b)).or_insert_with(|| test_block_hash(b).into());
        }
    }

    fn transact(&mut self, caller: Address, kind: TxKind, data: Vec<u8>) -> Result<ExecutionResult> {
        self.transact_value(caller, kind, data, U256::ZERO)
    }

    fn transact_value(&mut self, caller: Address, kind: TxKind, data: Vec<u8>, value: U256) -> Result<ExecutionResult> {
        self.set_block();
        let tx = TxEnv::builder()
            .caller(caller)
            .kind(kind)
            .data(Bytes::from(data))
            .value(value)
            .gas_limit(16_000_000)
            .gas_price(0)
            .chain_id(Some(CHAIN_ID))
            .build()
            .map_err(|e| anyhow!("building EVM transaction: {e:?}"))?;
        if self.evm.inspector.f.is_some() {
            return self.evm.inspect_tx_commit(tx).map_err(|e| anyhow!("EVM error: {e:?}"));
        }
        self.evm.transact_commit(tx).map_err(|e| anyhow!("EVM error: {e:?}"))
    }

    /// Deploy creation bytecode with ABI-encoded constructor args appended.
    /// Deploy; on success returns the address and the constructor's logs.
    pub fn deploy(&mut self, deployer: Address, code: &[u8], args: &[u8]) -> Result<std::result::Result<(Address, Vec<Log>), Outcome>> {
        let mut data = code.to_vec();
        data.extend_from_slice(args);
        match self.transact(deployer, TxKind::Create, data)? {
            ExecutionResult::Success { output: Output::Create(_, Some(addr)), logs, .. } => {
                let logs = logs.iter().map(|l| Log { address: l.address, topics: l.data.topics().iter().map(|t| t.0).collect(), data: l.data.data.to_vec() }).collect();
                Ok(Ok((addr, logs)))
            }
            other => Ok(Err(outcome(other).0)),
        }
    }

    /// Call `to` with `value` wei attached.
    pub fn call(&mut self, caller: Address, to: Address, calldata: &[u8], value: U256) -> Result<CallResult> {
        let r = self.transact_value(caller, TxKind::Call(to), calldata.to_vec(), value)?;
        let gas_used = r.tx_gas_used();
        let (outcome, logs) = outcome(r);
        Ok(CallResult { outcome, logs, gas_used })
    }

    /// Set an account's nonce (CREATE addresses derive from it). hyperdrive
    /// counts only deployments per deployer, so the runner aligns the EVM
    /// nonce with that count before each deployment.
    pub fn set_nonce(&mut self, addr: Address, nonce: u64) {
        let db = &mut self.evm.ctx.journaled_state.database;
        let mut info = db.cache.accounts.get(&addr).map(|a| a.info.clone()).unwrap_or_default();
        info.nonce = nonce;
        db.insert_account_info(addr, info);
    }

    /// Move a deployed contract's code and storage to `to` (as Foundry's
    /// `deployCodeTo` does): how a scenario places a contract at the fixed
    /// address the source expects. The old address is left empty.
    pub fn relocate(&mut self, from: Address, to: Address) -> Result<()> {
        let db = &mut self.evm.ctx.journaled_state.database;
        let acc = db.cache.accounts.get(&from).cloned().ok_or_else(|| anyhow!("no account at {from}"))?;
        db.insert_account_info(to, acc.info.clone());
        for (k, v) in acc.storage.iter() {
            db.insert_account_storage(to, *k, *v).map_err(|e| anyhow!("{e:?}"))?;
        }
        db.insert_account_info(from, Default::default());
        if let Some(a) = db.cache.accounts.get_mut(&from) {
            a.storage.clear();
        }
        Ok(())
    }

    /// Set an account's balance in wei.
    pub fn set_balance(&mut self, addr: Address, wei: U256) {
        let db = &mut self.evm.ctx.journaled_state.database;
        let mut info = db.cache.accounts.get(&addr).map(|a| a.info.clone()).unwrap_or_default();
        info.balance = wei;
        db.insert_account_info(addr, info);
    }

    pub fn balance(&self, addr: Address) -> U256 {
        let db = &self.evm.ctx.journaled_state.database;
        db.cache.accounts.get(&addr).map(|a| a.info.balance).unwrap_or_default()
    }

    /// Storage slots of `addr` that hold a value (touched by execution).
    pub fn storage_slots(&self, addr: Address) -> Vec<[u8; 32]> {
        let db = &self.evm.ctx.journaled_state.database;
        let mut slots: Vec<[u8; 32]> = db
            .cache
            .accounts
            .get(&addr)
            .map(|a| a.storage.keys().map(|k| k.to_be_bytes()).collect())
            .unwrap_or_default();
        slots.sort();
        slots
    }

    pub fn sload(&self, addr: Address, slot: [u8; 32]) -> Result<[u8; 32]> {
        let db = &self.evm.ctx.journaled_state.database;
        let v = db.storage_ref(addr, U256::from_be_bytes(slot)).map_err(|e| anyhow!("{e:?}"))?;
        Ok(v.to_be_bytes())
    }
}

fn outcome(r: ExecutionResult) -> (Outcome, Vec<Log>) {
    let logs = |ls: &[revm::primitives::Log]| {
        ls.iter()
            .map(|l| Log { address: l.address, topics: l.data.topics().iter().map(|t| t.0).collect(), data: l.data.data.to_vec() })
            .collect()
    };
    match r {
        ExecutionResult::Success { output, logs: ls, .. } => {
            let data = match output {
                Output::Call(b) => b.to_vec(),
                Output::Create(b, _) => b.to_vec(),
            };
            (Outcome::Success(data), logs(&ls))
        }
        ExecutionResult::Revert { output, .. } => (Outcome::Revert(output.to_vec()), Vec::new()),
        ExecutionResult::Halt { reason, .. } => (Outcome::Halt(format!("{reason:?}")), Vec::new()),
    }
}
