mod abi;
mod cmd;
mod cost;
mod native;
mod net;
mod pipeline;
mod project;
mod srcmap;
mod timings;
mod slotmap;
mod typed_abi;
mod ui;
mod validate;

use std::path::PathBuf;

use clap::{CommandFactory, Parser, Subcommand};

/// Compile unmodified Ethereum Solidity to Starknet.
#[derive(Parser)]
#[command(
    name = "hyperdrive",
    version,
    propagate_version = true,
    after_help = "\
Getting started:
  hyperdrive init my-token && cd my-token
  hyperdrive check src/Counter.sol       what changes on Starknet, line by line
  hyperdrive test                        Foundry tests and scenarios on Cairo
  hyperdrive run src/Counter.sol --args 5 \"increment()\" \"number()\"

Exit codes: 0 success; 1 the command ran and found a problem (failing test,
EVM mismatch, blocking diagnostic); 2 bad usage; 3 could not run (missing
file, solc error, toolchain or network problem).
Colors follow the terminal; set NO_COLOR=1 or pass --color never to turn them off."
)]
struct Cli {
    /// solc release to use (fetched and verified automatically).
    #[arg(long, global = true, default_value = hd_solc::DEFAULT_VERSION, value_name = "VERSION")]
    solc: String,

    /// Print the wall time of each pipeline phase.
    #[arg(long, global = true)]
    timings: bool,
    /// When to use colors.
    #[arg(long, global = true, value_enum, default_value_t = ColorMode::Auto)]
    color: ColorMode,

    #[command(subcommand)]
    command: Cmd,
}

#[derive(Clone, Copy, clap::ValueEnum)]
enum ColorMode {
    Auto,
    Always,
    Never,
}

#[derive(Subcommand)]
enum Cmd {
    /// Create a project or add hyperdrive to a Foundry repo.
    #[command(after_help = "\
Examples:
  hyperdrive init my-token       new project in ./my-token
  hyperdrive init                in a Foundry project: adds hyperdrive.toml (and out/ to .gitignore),
                                 keeps foundry.toml, src/, test/ and remappings as they are")]
    Init {
        /// Directory to create or set up (default: the current directory).
        dir: Option<PathBuf>,
        /// Overwrite files hyperdrive would create.
        #[arg(long)]
        force: bool,
    },
    /// Check and fetch the toolchain (solc, Cairo corelib).
    ///
    /// Fetches what is missing into ~/.hyperdrive and says how long that took.
    #[command(after_help = "Example:\n  hyperdrive doctor")]
    Doctor,
    /// Report EVM differences at their Solidity lines.
    ///
    /// Lists every place the contract depends on the EVM environment, with a
    /// diagnostic code and its tier.
    #[command(after_help = "\
Examples:
  hyperdrive check src/Token.sol
  hyperdrive check src/Token.sol --json | jq '.findings[].code'
  hyperdrive explain HD0151      what a code means and how to resolve it

Exits with 1 when a finding blocks the build (blocked, or divergent and not
acknowledged in hyperdrive.toml).")]
    Check {
        /// Solidity file.
        file: PathBuf,
        #[command(flatten)]
        sel: Select,
        /// Show full diagnostics for mapped findings too.
        #[arg(long, short)]
        verbose: bool,
        /// Machine-readable output on stdout (for CI and tools).
        #[arg(long)]
        json: bool,
    },
    /// Compile to Starknet classes (Sierra + CASM).
    ///
    /// Writes the deployable classes and ASSUMPTIONS.md to out/<Contract>/.
    #[command(after_help = "Examples:\n  hyperdrive build src/Token.sol\n  hyperdrive build src/Pool.sol --contract Pool")]
    Build {
        /// Solidity file.
        file: PathBuf,
        #[command(flatten)]
        sel: Select,
    },
    /// Deploy locally and execute calls.
    #[command(after_help = "\
Examples:
  hyperdrive run src/Counter.sol --args 5 \"increment()\" \"number()\"
  hyperdrive run src/Token.sol --args '\"Hyper\", \"HYP\", 1000' \"transfer(bob, 10)\" \"bob: balanceOf(bob)\"
  hyperdrive run src/Wallet.sol \"fund{value: 5}()\" \"holdings()\"")]
    Run {
        /// Solidity file.
        file: PathBuf,
        /// Steps in order: `name(args)`, `bob: name(args)`, `inst.name(args)`,
        /// `name{value: 1 ether}(args)`, `deploy Name(args) as inst`,
        /// `deploy Name(args) as inst at LINK`, `from bob`, and on a native
        /// link `frank: strk.approve(vault, 5)` (the account calls the
        /// native contract directly). Without a deploy step the main
        /// contract is deployed first with --args. Accounts: alice, bob,
        /// carol, dave, erin (Ethereum key) and frank (an address above
        /// 2^160, as real Starknet accounts have); each starts with 100
        /// ether of the value token.
        steps: Vec<String>,
        #[command(flatten)]
        exec: Exec,
        #[command(flatten)]
        sel: Select,
    },
    /// Run locally and compare against revm.
    ///
    /// Like `run`, but also runs solc's EVM bytecode on revm and compares
    /// returns, reverts, events and storage.
    #[command(after_help = "Example:\n  hyperdrive diff src/Counter.sol --args 5 \"increment()\" \"bob: reset()\"\n\nExits with 1 on any mismatch.")]
    Diff {
        /// Solidity file.
        file: PathBuf,
        /// Same steps as `run`.
        steps: Vec<String>,
        #[command(flatten)]
        exec: Exec,
        #[command(flatten)]
        sel: Select,
    },
    /// Run Foundry tests (*.t.sol) and scenarios on Cairo.
    ///
    /// Foundry tests: every contract with `test*` functions (usually `is
    /// Test`) is compiled with the contracts it creates; each test runs on
    /// the state `setUp()` left, with forge-std cheatcodes (prank, deal,
    /// warp, roll, expectRevert, expectEmit, assertions, makeAddr, ...).
    /// Results are reported like `forge test`, with Cairo steps and
    /// Starknet L2 gas in place of EVM gas. Projects without forge-std get
    /// hyperdrive's minimal one.
    ///
    /// Scenarios: one call per line next to `Name.sol` (`name(args)`,
    /// `bob: name(args)`, `deploy <ctor args>`, `from <account>`, `#`
    /// comments), each run on Cairo and on revm and compared call by call,
    /// on optimized and unoptimized Yul.
    #[command(after_help = "\
Examples:
  hyperdrive test                                  everything under the current directory
  hyperdrive test test/Token.t.sol --match-test Transfer
  hyperdrive test test/ --compare                  also run `forge test` and compare results
  hyperdrive test --json > results.json            for CI

Exits with 1 when a test fails, a scenario mismatches the EVM, or (with
--compare) forge disagrees.")]
    Test {
        /// Test files, scenario files, Solidity files or directories (default: current directory).
        paths: Vec<PathBuf>,
        /// Scenarios to run at once (default: half the cores, at most 4).
        #[arg(long, short)]
        jobs: Option<usize>,
        /// Only Foundry tests whose name contains this text.
        #[arg(long, value_name = "TEXT")]
        match_test: Option<String>,
        /// Only test contracts whose name contains this text.
        #[arg(long, value_name = "TEXT")]
        match_contract: Option<String>,
        /// Also run `forge test` on the same files and compare pass/fail per test.
        #[arg(long)]
        compare: bool,
        /// Inputs tried per fuzz test (deterministic; edge values first).
        #[arg(long, default_value_t = 32, value_name = "N")]
        fuzz_runs: u32,
        /// Machine-readable results on stdout.
        #[arg(long)]
        json: bool,
    },
    /// Measure L2 gas, class sizes, and native Cairo baselines.
    ///
    /// Prices every scenario call in Starknet L2 gas.
    #[command(after_help = "\
Examples:
  hyperdrive bench examples/Token.scenario
  hyperdrive bench examples --csv costs.csv
  hyperdrive bench examples/Token.scenario --profile 5   the 5 most expensive functions per call
  hyperdrive bench examples --json

Exits with 1 when a class exceeds Starknet's class size limit.")]
    Bench {
        /// Scenario files, Solidity files or directories (default: current directory).
        paths: Vec<PathBuf>,
        /// Also write the per-call table as CSV.
        #[arg(long, value_name = "FILE")]
        csv: Option<PathBuf>,
        /// Profile each call and show its N most expensive functions.
        #[arg(long, value_name = "N", default_value_t = 0)]
        profile: usize,
        /// Machine-readable results on stdout (the report goes to stderr).
        #[arg(long)]
        json: bool,
    },
    /// Verify the Lean 4 proofs and generate a certificate.
    ///
    /// Checks the Lean proofs (no sorry, standard axioms only); with a
    /// contract, writes its certificate. The theorem list is in docs/proofs.md.
    #[command(after_help = "Examples:\n  hyperdrive prove\n  hyperdrive prove src/Token.sol     writes out/Token/CERTIFICATE.md")]
    Prove {
        /// Solidity file to certify (optional).
        file: Option<PathBuf>,
        #[command(flatten)]
        sel: Select,
    },
    /// Declare and deploy a contract to Starknet.
    ///
    /// Declares the registry and precompile classes once per network, then
    /// the contract's classes, and deploys the contract.
    Deploy {
        file: PathBuf,
        #[command(flatten)]
        net: NetArgs,
        #[command(flatten)]
        acct: AccountArgs,
        /// Constructor arguments in Solidity syntax, comma separated. A
        /// Starknet address where Solidity takes an address is mapped to
        /// its EVM alias through the registry. `$deployer` is the deploying
        /// account.
        #[arg(long, default_value = "")]
        args: String,
        /// A call on the new contract in the deployment's transaction, e.g.
        /// `"initialize($deployer)"` for an implementation that must be
        /// initialized before use (nobody can initialize it in between).
        #[arg(long, value_name = "CALL")]
        init: Option<String>,
        /// Print the plan and estimated fees; send nothing. The declarations
        /// and the deployment are estimated as one sequence.
        #[arg(long)]
        dry_run: bool,
        /// The token msg.value moves, when this creates the network's
        /// registry: strk (Starknet's native token, the default), eth, none
        /// or an ERC20 address.
        #[arg(long, default_value = "strk")]
        value_token: String,
        /// Deployment salt (default: random).
        #[arg(long)]
        salt: Option<String>,
        /// Also print a JSON summary (steps, fees in FRI) on stdout.
        #[arg(long)]
        json: bool,
        #[command(flatten)]
        sel: Select,
    },
    /// Read a deployed contract (Solidity syntax).
    ///
    /// Calls without a transaction, e.g. `"balanceOf(0x123)"`.
    Call {
        file: PathBuf,
        /// The call in Solidity syntax.
        call: String,
        #[command(flatten)]
        net: NetArgs,
        /// Contract address (default: its last `deploy` on this network).
        #[arg(long)]
        at: Option<String>,
        #[command(flatten)]
        sel: Select,
    },
    /// Send a transaction to a deployed contract (simulates first).
    ///
    /// The call is in Solidity syntax, e.g. `"transfer(0x123, 5)"` or
    /// `"deposit{value: 1 ether}()"`. A revert in the simulation costs nothing.
    Invoke {
        file: PathBuf,
        /// The call in Solidity syntax.
        call: String,
        #[command(flatten)]
        net: NetArgs,
        #[command(flatten)]
        acct: AccountArgs,
        /// Contract address (default: its last `deploy` on this network).
        #[arg(long)]
        at: Option<String>,
        /// Simulate and estimate the fee; send nothing.
        #[arg(long)]
        dry_run: bool,
        #[command(flatten)]
        sel: Select,
    },
    /// Rebuild a Sourcify contract and check it against Starknet.
    ///
    /// Fetches the verified sources and compiler input from Sourcify, lays
    /// them out as a project, checks and builds with the contract's solc
    /// version, and prints the class hashes a correct deployment has. With
    /// --starknet, compares them with the deployed contract's class. With
    /// --attest, records the result in the network's attestation registry.
    #[command(after_help = "\
Examples:
  hyperdrive verify 0x000000000022D473030F116dDEE9F6B43aC78BA3
  hyperdrive verify 0x0000...8BA3 --starknet 0x04ab... --network sepolia
  hyperdrive verify 0x0000...8BA3 --starknet 0x04ab... --network sepolia --attest --account me
  hyperdrive verify 0x0000...8BA3 --json

Exits with 1 when the build fails or the deployed class differs.")]
    Verify {
        /// Ethereum address of the verified contract.
        #[arg(value_name = "ETH_ADDRESS")]
        eth_address: String,
        /// EIP-155 chain id of the Ethereum contract.
        #[arg(long, default_value_t = 1)]
        chain: u64,
        /// Project directory for the sources and build (default ~/.hyperdrive/verify/<chain>/<address>).
        #[arg(long)]
        dir: Option<PathBuf>,
        /// hyperdrive.toml to build with (acknowledgements, links, split).
        #[arg(long)]
        config: Option<PathBuf>,
        /// Reuse the sources an earlier verify laid out in --dir instead of fetching them.
        #[arg(long)]
        offline: bool,
        /// Starknet address of the deployment to compare with.
        #[arg(long, value_name = "ADDRESS")]
        starknet: Option<String>,
        #[command(flatten)]
        net: NetArgs,
        /// Record the result in the network's HdAttestations (needs an account).
        #[arg(long)]
        attest: bool,
        #[command(flatten)]
        acct: AccountArgs,
        /// HdAttestations address (default: the one `hyperdrive attestations deploy` recorded).
        #[arg(long)]
        registry: Option<String>,
        /// Build with this solc instead of the deployed one (solc's IR
        /// pipeline is incomplete before 0.8.13); the result cannot verify.
        #[arg(long, value_name = "VERSION")]
        build_solc: Option<String>,
        /// Machine-readable report on stdout.
        #[arg(long)]
        json: bool,
    },
    /// Manage on-chain verification attestations.
    ///
    /// The attestation registry records who rebuilt which Ethereum contract
    /// into which Starknet classes.
    #[command(subcommand)]
    Attestations(AttCmd),
    /// Explain a diagnostic code (or list all codes).
    #[command(after_help = "Examples:\n  hyperdrive explain\n  hyperdrive explain HD0151")]
    Explain {
        /// A code such as HD0151 (omit to list all).
        code: Option<String>,
        /// Print the reference as Markdown (used for the README).
        #[arg(long)]
        markdown: bool,
    },
    /// Call a native Cairo contract with raw felts.
    ///
    /// Sends a transaction to a native Starknet (Cairo) contract entry point
    /// with raw felt arguments. Simulates first.
    #[command(after_help = "\
Example: approve a spender on a native token (a u256 is two felts, low then high):
  hyperdrive starknet-invoke 0x0471..c938d approve 0x06e8..253a 1000000000000000000000 0 --network sepolia --account me")]
    StarknetInvoke {
        /// The contract's Starknet address.
        contract: String,
        /// The entry point name.
        entry: String,
        /// Arguments as felts (decimal or 0x hex).
        args: Vec<String>,
        #[command(flatten)]
        net: NetArgs,
        #[command(flatten)]
        acct: AccountArgs,
        /// Simulate and estimate the fee; send nothing.
        #[arg(long)]
        dry_run: bool,
    },
    /// Print the solc Yul that hyperdrive compiles.
    #[command(after_help = "Examples:\n  hyperdrive yul src/Token.sol\n  hyperdrive yul src/Token.sol --raw --unoptimized")]
    Yul {
        /// Solidity file.
        file: PathBuf,
        #[command(flatten)]
        sel: Select,
        /// Print solc's text verbatim, including @src debug comments.
        #[arg(long)]
        raw: bool,
    },
    /// Inspect or clear the build cache.
    ///
    /// The cache lives in ~/.hyperdrive/cache.
    Cache {
        /// Delete every cached entry.
        #[arg(long)]
        clean: bool,
    },
    /// Generate shell completions.
    #[command(after_help = "\
Examples:
  hyperdrive completions zsh > ~/.zfunc/_hyperdrive     (with fpath+=~/.zfunc in .zshrc)
  hyperdrive completions bash > ~/.local/share/bash-completion/completions/hyperdrive
  hyperdrive completions fish > ~/.config/fish/completions/hyperdrive.fish")]
    Completions {
        /// bash, zsh, fish, elvish or powershell.
        shell: clap_complete::Shell,
    },
}

#[derive(Subcommand)]
enum AttCmd {
    /// Deploy HdAttestations on a network once (the account becomes its owner).
    Deploy {
        #[command(flatten)]
        net: NetArgs,
        #[command(flatten)]
        acct: AccountArgs,
        #[arg(long)]
        json: bool,
    },
    /// List attestations of an Ethereum address, a Starknet address, or `featured`.
    Show {
        what: String,
        /// Chain id of an Ethereum address.
        #[arg(long, default_value_t = 1)]
        chain: u64,
        #[command(flatten)]
        net: NetArgs,
        #[arg(long)]
        registry: Option<String>,
        #[arg(long)]
        json: bool,
    },
    /// Owner: feature an attestation (or --off to unfeature).
    Feature {
        id: u64,
        #[arg(long)]
        off: bool,
        #[command(flatten)]
        net: NetArgs,
        #[command(flatten)]
        acct: AccountArgs,
        #[arg(long)]
        registry: Option<String>,
    },
    /// Owner: flag an attestation revoked (or --undo), with a short reason.
    Revoke {
        id: u64,
        #[arg(long, default_value = "")]
        reason: String,
        #[arg(long)]
        undo: bool,
        #[command(flatten)]
        net: NetArgs,
        #[command(flatten)]
        acct: AccountArgs,
        #[arg(long)]
        registry: Option<String>,
    },
}

/// Which contract to compile and from which Yul.
#[derive(clap::Args)]
struct Select {
    /// Contract name (default: the one named after the file, else the last deployable contract in it).
    #[arg(long, short, value_name = "NAME")]
    contract: Option<String>,
    /// Use solc's unoptimized Yul instead of the optimized Yul.
    #[arg(long)]
    unoptimized: bool,
}

/// Deployment and execution settings for `run` and `diff`.
#[derive(clap::Args)]
struct Exec {
    /// Constructor arguments, comma separated (e.g. `--args "5, alice"`).
    #[arg(long, default_value = "", value_name = "ARGS")]
    args: String,
    /// Default sender: alice, bob, carol, dave, erin or a 0x address.
    #[arg(long, default_value = "alice", value_name = "ACCOUNT")]
    from: String,
}

/// Which Starknet network.
#[derive(clap::Args)]
struct NetArgs {
    /// `devnet` (127.0.0.1:5050), a name configured in ~/.hyperdrive/networks.toml
    /// (`sepolia`, `mainnet`, ...), or an RPC URL.
    #[arg(long, default_value = "devnet")]
    network: String,
}

/// The signing account: one of --account, --keystore, --private-key-env.
#[derive(clap::Args)]
struct AccountArgs {
    /// An account of sncast's accounts file, or `devnet` / `devnet:N` for a
    /// devnet predeployed account.
    #[arg(long)]
    account: Option<String>,
    /// sncast accounts file (default ~/.starknet_accounts/starknet_open_zeppelin_accounts.json).
    #[arg(long)]
    accounts_file: Option<PathBuf>,
    /// Encrypted keystore file; its password is read from STARKNET_KEYSTORE_PASSWORD.
    #[arg(long)]
    keystore: Option<PathBuf>,
    /// Environment variable holding the account's private key.
    #[arg(long, value_name = "VAR")]
    private_key_env: Option<String>,
    /// Account address (with --keystore or --private-key-env).
    #[arg(long)]
    address: Option<String>,
}

impl AccountArgs {
    fn spec(&self) -> net::AccountSpec<'_> {
        net::AccountSpec {
            account: self.account.as_deref(),
            accounts_file: self.accounts_file.as_deref(),
            keystore: self.keystore.as_deref(),
            private_key_env: self.private_key_env.as_deref(),
            address: self.address.as_deref(),
        }
    }
}

impl Select {
    fn options<'a>(&'a self, solc: &'a str) -> project::Options<'a> {
        project::Options { solc, contract: self.contract.as_deref(), unoptimized: self.unoptimized }
    }
}

/// Exit code: the command ran and found a problem.
const FOUND_PROBLEM: i32 = 1;
/// Exit code: the command could not run.
const COULD_NOT_RUN: i32 = 3;

fn run(file: &std::path::Path, steps: &[String], exec: &Exec, opts: &project::Options, diff: bool) -> anyhow::Result<bool> {
    let args = cmd::run::RunArgs { ctor_args: &exec.args, from: &exec.from, steps, diff, quiet: false, bench: false, profile: 0, typed: false };
    cmd::run::run(file, opts, args)
}

fn colors(mode: ColorMode) {
    let no_color = std::env::var_os("NO_COLOR").is_some_and(|v| !v.is_empty());
    match mode {
        ColorMode::Always => owo_colors::set_override(true),
        ColorMode::Never => owo_colors::set_override(false),
        ColorMode::Auto if no_color => owo_colors::set_override(false),
        ColorMode::Auto => {}
    }
}

/// Stack size for worker threads: the Cairo compiler recurses deeply.
pub const STACK: usize = 256 * 1024 * 1024;

/// Run on a thread with [`STACK`]: the compiler's passes recurse over the
/// Yul, and the main thread's default stack overflows on deeply nested
/// sources (API3's Api3ServerV1).
fn main() {
    let t = std::thread::Builder::new().name("hyperdrive".into()).stack_size(STACK).spawn(cli).expect("spawn the main worker thread");
    if t.join().is_err() {
        std::process::exit(101); // it panicked and printed why
    }
}

fn cli() {
    let cli = Cli::parse();
    if cli.timings {
        timings::enable();
    }
    colors(cli.color);
    let solc = cli.solc.as_str();
    // Ok(true): success; Ok(false): ran and found a problem; Err: could not run.
    let result: anyhow::Result<bool> = match cli.command {
        Cmd::Init { dir, force } => cmd::init::run(dir.as_deref(), force).map(|_| true),
        Cmd::Doctor => cmd::doctor::run(solc).map(|_| true),
        Cmd::Cache { clean } => cmd::cache::run(clean).map(|_| true),
        Cmd::Yul { file, sel, raw } => cmd::yul::run(&file, &sel.options(solc), raw).map(|_| true),
        Cmd::Check { file, sel, verbose, json } => cmd::check::run(&file, &sel.options(solc), verbose, json),
        Cmd::Build { file, sel } => cmd::build::run(&file, &sel.options(solc)).map(|_| true),
        Cmd::Run { file, steps, exec, sel } => run(&file, &steps, &exec, &sel.options(solc), false),
        Cmd::Diff { file, steps, exec, sel } => run(&file, &steps, &exec, &sel.options(solc), true),
        Cmd::Test { paths, jobs, match_test, match_contract, compare, fuzz_runs, json } => {
            let args = cmd::forge::Args {
                solc,
                match_test: match_test.as_deref(),
                match_contract: match_contract.as_deref(),
                compare,
                json,
                fuzz_runs,
            };
            cmd::test::run_all(&paths, &args, jobs)
        }
        Cmd::Bench { paths, csv, profile, json } => cmd::bench::run(&paths, solc, csv.as_deref(), profile, json),
        Cmd::Prove { file, sel } => cmd::prove::run(file.as_deref(), &sel.options(solc)).map(|_| true),
        Cmd::Explain { code, markdown } => {
            if markdown { cmd::check::explain_markdown() } else { cmd::check::explain(code.as_deref()) }.map(|_| true)
        }
        Cmd::Completions { shell } => {
            clap_complete::generate(shell, &mut Cli::command(), "hyperdrive", &mut std::io::stdout());
            Ok(true)
        }
        Cmd::Deploy { file, net, acct, args, init, dry_run, value_token, salt, json, sel } => cmd::deploy::deploy(
            &file,
            &sel.options(solc),
            cmd::deploy::DeployArgs {
                network: &net.network,
                account: acct.spec(),
                args: &args,
                dry_run,
                value_token: &value_token,
                salt: salt.as_deref(),
                init: init.as_deref(),
                json,
            },
        )
        .map(|_| true),
        Cmd::Verify { eth_address, chain, dir, config, offline, starknet, net, attest, acct, registry, build_solc, json } => cmd::verify::run(cmd::verify::VerifyArgs {
            address: &eth_address,
            chain,
            dir: dir.as_deref(),
            config: config.as_deref(),
            offline,
            starknet: starknet.as_deref(),
            network: &net.network,
            json,
            attest: attest.then(|| acct.spec()),
            registry: registry.as_deref(),
            build_solc: build_solc.as_deref(),
        }),
        Cmd::Attestations(c) => match c {
            AttCmd::Deploy { net, acct, json } => cmd::attestations::deploy(&net.network, acct.spec(), json),
            AttCmd::Show { what, chain, net, registry, json } => cmd::attestations::show(&what, chain, &net.network, registry.as_deref(), json),
            AttCmd::Feature { id, off, net, acct, registry } => {
                cmd::attestations::curate("set_featured", id, !off, None, &net.network, acct.spec(), registry.as_deref())
            }
            AttCmd::Revoke { id, reason, undo, net, acct, registry } => {
                cmd::attestations::curate("set_revoked", id, !undo, Some(&reason), &net.network, acct.spec(), registry.as_deref())
            }
        },
        Cmd::Call { file, call, net, at, sel } => {
            let a = cmd::deploy::CallArgs { network: &net.network, call: &call, at: at.as_deref(), account: None, dry_run: false };
            cmd::deploy::call(&file, &sel.options(solc), a)
        }
        Cmd::Invoke { file, call, net, acct, at, dry_run, sel } => {
            let a = cmd::deploy::CallArgs { network: &net.network, call: &call, at: at.as_deref(), account: Some(acct.spec()), dry_run };
            cmd::deploy::call(&file, &sel.options(solc), a)
        }
        Cmd::StarknetInvoke { contract, entry, args, net, acct, dry_run } => {
            cmd::deploy::starknet_invoke(&net.network, &contract, &entry, &args, acct.spec(), dry_run)
        }
    };
    timings::report();
    match result {
        Ok(true) => {}
        Ok(false) => std::process::exit(FOUND_PROBLEM),
        Err(e) => {
            ui::error(&format!("{e:#}"));
            std::process::exit(COULD_NOT_RUN);
        }
    }
}

#[cfg(test)]
mod cli_tests {
    #[test]
    fn cli_is_consistent() {
        use clap::CommandFactory;
        super::Cli::command().debug_assert();
    }
}
