mod abi;
mod cmd;
mod cost;
mod native;
mod pipeline;
mod project;
mod srcmap;
mod timings;
mod slotmap;
mod ui;
mod validate;

use std::path::PathBuf;

use clap::{Parser, Subcommand};

/// Compile Solidity to Starknet, with every environment difference made explicit.
#[derive(Parser)]
#[command(name = "hyperdrive", version, propagate_version = true)]
struct Cli {
    /// solc release to use (fetched and verified automatically).
    #[arg(long, global = true, default_value = hd_solc::DEFAULT_VERSION)]
    solc: String,

    /// Print the wall time of each pipeline phase.
    #[arg(long, global = true)]
    timings: bool,

    #[command(subcommand)]
    command: Cmd,
}

#[derive(Subcommand)]
enum Cmd {
    /// Show toolchain status and fetch anything missing.
    Doctor,
    /// Show or empty the build cache (~/.hyperdrive/cache).
    Cache {
        /// Delete every cached entry.
        #[arg(long)]
        clean: bool,
    },
    /// Print the Yul that solc produces for a contract (what hyperdrive compiles).
    Yul {
        /// Solidity file.
        file: PathBuf,
        #[command(flatten)]
        sel: Select,
        /// Print solc's text verbatim, including @src debug comments.
        #[arg(long)]
        raw: bool,
    },
    /// Report every place the contract depends on the EVM environment.
    Check {
        file: PathBuf,
        #[command(flatten)]
        sel: Select,
        /// Show full diagnostics for mapped findings too.
        #[arg(long, short)]
        verbose: bool,
        /// Machine-readable output (for CI and AI tools).
        #[arg(long)]
        json: bool,
    },
    /// Compile to a deployable Starknet contract class (Sierra + CASM) in out/<Contract>/.
    Build {
        file: PathBuf,
        #[command(flatten)]
        sel: Select,
    },
    /// Deploy locally and run calls on the compiled Cairo, e.g. `"add(10)" "bob: reset()"`.
    Run {
        file: PathBuf,
        /// Steps in order: `name(args)`, `bob: name(args)`, `inst.name(args)`,
        /// `name{value: 1 ether}(args)`, `deploy Name(args) as inst`,
        /// `deploy Name(args) as inst at LINK`, `from bob`. Without a deploy
        /// step the main contract is deployed first with --args. Accounts:
        /// alice, bob, carol, dave, and erin (Ethereum key); each starts with
        /// 100 ether of the value token.
        steps: Vec<String>,
        #[command(flatten)]
        exec: Exec,
        #[command(flatten)]
        sel: Select,
    },
    /// Like `run`, but also runs solc's EVM bytecode on revm and compares returns, reverts, events and storage.
    Diff {
        file: PathBuf,
        /// Same steps as `run`.
        steps: Vec<String>,
        #[command(flatten)]
        exec: Exec,
        #[command(flatten)]
        sel: Select,
    },
    /// Run every `Name.scenario` (next to `Name.sol`) on Cairo and the EVM and compare.
    ///
    /// Scenario format: one call per line (`name(args)` or `bob: name(args)`),
    /// optional `deploy <ctor args>` and `from <account>` lines, `#` comments.
    Test {
        /// Scenario files, Solidity files or directories (default: current directory).
        paths: Vec<PathBuf>,
        /// Scenarios to run at once (default: half the cores, at most 4).
        #[arg(long, short)]
        jobs: Option<usize>,
    },
    /// Price every scenario call in Starknet L2 gas, with class sizes and native baselines.
    Bench {
        /// Scenario files, Solidity files or directories (default: current directory).
        paths: Vec<PathBuf>,
        /// Also write the per-call table as CSV.
        #[arg(long)]
        csv: Option<PathBuf>,
        /// Profile each call and show its N most expensive functions.
        #[arg(long, value_name = "N", default_value_t = 0)]
        profile: usize,
    },
    /// Check the Lean proof that the lowering is correct; with a contract, write its certificate.
    Prove {
        /// Solidity file to certify (optional).
        file: Option<PathBuf>,
        #[command(flatten)]
        sel: Select,
    },
    /// Explain a diagnostic code (or list all codes).
    Explain { code: Option<String> },
}

/// Which contract to compile and from which Yul.
#[derive(clap::Args)]
struct Select {
    /// Contract name (default: the last deployable contract in the file).
    #[arg(long, short)]
    contract: Option<String>,
    /// Use solc's unoptimized Yul instead of the optimized Yul.
    #[arg(long)]
    unoptimized: bool,
}

/// Deployment and execution settings for `run` and `diff`.
#[derive(clap::Args)]
struct Exec {
    /// Constructor arguments, comma separated (e.g. `--args "5, alice"`).
    #[arg(long, default_value = "")]
    args: String,
    /// Default sender: alice, bob, carol, dave, erin or a 0x address.
    #[arg(long, default_value = "alice")]
    from: String,
}

impl Select {
    fn options<'a>(&'a self, solc: &'a str) -> project::Options<'a> {
        project::Options { solc, contract: self.contract.as_deref(), unoptimized: self.unoptimized }
    }
}

fn run(file: &std::path::Path, steps: &[String], exec: &Exec, opts: &project::Options, diff: bool) -> anyhow::Result<()> {
    let args = cmd::run::RunArgs { ctor_args: &exec.args, from: &exec.from, steps, diff, quiet: false, bench: false, profile: 0 };
    if !cmd::run::run(file, opts, args)? {
        std::process::exit(1);
    }
    Ok(())
}

/// Stack size for worker threads: the Cairo compiler recurses deeply.
pub const STACK: usize = 256 * 1024 * 1024;

fn main() {
    let cli = Cli::parse();
    if cli.timings {
        timings::enable();
    }
    let result = match cli.command {
        Cmd::Doctor => cmd::doctor::run(&cli.solc),
        Cmd::Cache { clean } => cmd::cache::run(clean),
        Cmd::Yul { file, sel, raw } => cmd::yul::run(&file, &sel.options(&cli.solc), raw),
        Cmd::Check { file, sel, verbose, json } => cmd::check::run(&file, &sel.options(&cli.solc), verbose, json).map(|clean| {
            if !clean {
                std::process::exit(1)
            }
        }),
        Cmd::Build { file, sel } => cmd::build::run(&file, &sel.options(&cli.solc)),
        Cmd::Run { file, steps, exec, sel } => run(&file, &steps, &exec, &sel.options(&cli.solc), false),
        Cmd::Diff { file, steps, exec, sel } => run(&file, &steps, &exec, &sel.options(&cli.solc), true),
        Cmd::Test { paths, jobs } => cmd::test::run(&paths, &cli.solc, jobs).map(|ok| {
            if !ok {
                std::process::exit(1)
            }
        }),
        Cmd::Bench { paths, csv, profile } => cmd::bench::run(&paths, &cli.solc, csv.as_deref(), profile).map(|_| ()),
        Cmd::Prove { file, sel } => cmd::prove::run(file.as_deref(), &sel.options(&cli.solc)),
        Cmd::Explain { code } => cmd::check::explain(code.as_deref()),
    };
    timings::report();
    if let Err(e) = result {
        eprintln!("error: {e:#}");
        std::process::exit(1);
    }
}
