mod cmd;
mod project;
mod ui;

use std::path::PathBuf;

use clap::{Parser, Subcommand};

/// Compile Solidity to Starknet, with every environment difference made explicit.
#[derive(Parser)]
#[command(name = "hyperdrive", version, propagate_version = true)]
struct Cli {
    /// solc release to use (fetched and verified automatically).
    #[arg(long, global = true, default_value = hd_solc::DEFAULT_VERSION)]
    solc: String,

    #[command(subcommand)]
    command: Cmd,
}

#[derive(Subcommand)]
enum Cmd {
    /// Show toolchain status and fetch anything missing.
    Doctor,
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

impl Select {
    fn options<'a>(&'a self, solc: &'a str) -> project::Options<'a> {
        project::Options { solc, contract: self.contract.as_deref(), unoptimized: self.unoptimized }
    }
}

fn main() {
    let cli = Cli::parse();
    let result = match cli.command {
        Cmd::Doctor => cmd::doctor::run(&cli.solc),
        Cmd::Yul { file, sel, raw } => cmd::yul::run(&file, &sel.options(&cli.solc), raw),
        Cmd::Check { file, sel, verbose, json } => cmd::check::run(&file, &sel.options(&cli.solc), verbose, json).map(|clean| {
            if !clean {
                std::process::exit(1)
            }
        }),
        Cmd::Explain { code } => cmd::check::explain(code.as_deref()),
    };
    if let Err(e) = result {
        eprintln!("error: {e:#}");
        std::process::exit(1);
    }
}
