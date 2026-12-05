//! Compile a generated Cairo project (in memory) to Sierra, in Starknet
//! test mode so the in-process runner can execute its contracts.

use std::path::Path;

use anyhow::{Result, anyhow};
use cairo_lang_compiler::db::RootDatabase;
use cairo_lang_compiler::diagnostics::DiagnosticsReporter;
use cairo_lang_compiler::project::setup_project;
use cairo_lang_filesystem::cfg::{Cfg, CfgSet};
use cairo_lang_filesystem::db::init_dev_corelib;
use cairo_lang_filesystem::ids::CrateInput;
use cairo_lang_sierra::program::Program;
use cairo_lang_starknet::contract::ContractInfo;
use cairo_lang_starknet::starknet_plugin_suite;
use cairo_lang_test_plugin::{TestsCompilationConfig, compile_test_prepared_db, test_plugin_suite};
use cairo_lang_utils::ordered_hash_map::OrderedHashMap;
use cairo_lang_sierra::ids::FunctionId;
use cairo_lang_sierra_to_casm::metadata::MetadataComputationConfig;
use starknet_types_core::felt::Felt as Felt252;

/// A Cairo crate as a set of files.
pub struct Project {
    /// Crate name (the root module).
    pub name: String,
    /// `(path relative to src/, contents)`; must include `lib.cairo`.
    pub files: Vec<(String, String)>,
}

impl Project {
    /// Write the project to `dir` (as `dir/cairo_project.toml`, `dir/src/...`).
    pub fn write(&self, dir: &Path) -> Result<()> {
        let src = dir.join("src");
        if src.exists() {
            std::fs::remove_dir_all(&src)?;
        }
        for (rel, text) in &self.files {
            let p = src.join(rel);
            std::fs::create_dir_all(p.parent().unwrap())?;
            std::fs::write(p, text)?;
        }
        std::fs::write(
            dir.join("cairo_project.toml"),
            format!("[crate_roots]\n{} = \"src\"\n\n[config.global]\nedition = \"2025_12\"\n", self.name),
        )?;
        Ok(())
    }
}

/// A compiled program plus what the runner needs to execute contracts.
pub struct Compiled {
    pub program: Program,
    pub contracts_info: OrderedHashMap<Felt252, ContractInfo>,
    pub function_set_costs: OrderedHashMap<FunctionId, cairo_lang_sierra::extensions::gas::CostTokenMap<i32>>,
}

impl Compiled {
    pub fn metadata_config(&self) -> MetadataComputationConfig {
        MetadataComputationConfig { function_set_costs: self.function_set_costs.clone(), ..Default::default() }
    }
}

/// The lowering's inlining strategy. `HD_INLINE` = `avoid` or a weight
/// threshold overrides Cairo's default (experiments only).
fn optimizations() -> cairo_lang_lowering::optimizations::config::Optimizations {
    use cairo_lang_lowering::optimizations::config::Optimizations;
    use cairo_lang_lowering::utils::InliningStrategy;
    let s = match std::env::var("HD_INLINE").ok().as_deref() {
        Some("avoid") => InliningStrategy::Avoid,
        Some(n) => n.parse().map(InliningStrategy::InlineSmallFunctions).unwrap_or_default(),
        None => InliningStrategy::Default,
    };
    Optimizations::enabled_with_default_movable_functions(s)
}

/// Compile the project written at `dir`. Errors carry the Cairo diagnostics.
pub fn compile(dir: &Path, corelib: &Path) -> Result<Compiled> {
    let mut db = RootDatabase::builder()
        .with_default_plugin_suite(starknet_plugin_suite())
        .with_default_plugin_suite(test_plugin_suite())
        .with_cfg(CfgSet::from_iter([Cfg::name("test"), Cfg::kv("target", "test")]))
        .with_optimizations(optimizations())
        .build()?;
    init_dev_corelib(&mut db, corelib.join("src"));
    let crates: Vec<CrateInput> = setup_project(&mut db, dir).map_err(|e| anyhow!("{e}"))?;

    let mut diags = String::new();
    let reporter = DiagnosticsReporter::write_to_string(&mut diags).with_crates(&crates).allow_warnings();
    let crate_ids = CrateInput::into_crate_ids(&db, crates.clone());
    let config = TestsCompilationConfig {
        starknet: true,
        add_statements_functions: false,
        add_statements_code_locations: false,
        add_functions_debug_info: false,
        replace_ids: true,
        contract_crate_ids: Some(&crate_ids),
        executable_crate_ids: None,
        contract_declarations: None,
        add_type_names: false,
    };
    let compiled = compile_test_prepared_db(&db, config, crates, reporter);
    let compiled = match compiled {
        Ok(c) => c,
        Err(e) => return Err(anyhow!("Cairo compilation failed: {e}\n{}", errors_only(&diags))),
    };
    Ok(Compiled {
        program: compiled.sierra_program.program,
        contracts_info: compiled.metadata.contracts_info,
        function_set_costs: compiled.metadata.function_set_costs,
    })
}

/// A deployable Starknet class: Sierra contract class and its CASM.
pub struct ContractArtifacts {
    pub sierra_json: String,
    pub casm_json: String,
    /// Number of Sierra felts and CASM bytecode words (size indicators).
    pub sierra_len: usize,
    pub casm_len: usize,
}

/// Compile one contract module (`crate::module::Contract`) of the project at
/// `dir` for deployment (no test code, no harness).
pub fn contract_class(dir: &Path, corelib: &Path, contract_path: &str) -> Result<ContractArtifacts> {
    use cairo_lang_compiler::CompilerConfig;
    use cairo_lang_starknet::compile::compile_contract_in_prepared_db;
    use cairo_lang_starknet_classes::casm_contract_class::CasmContractClass;

    let mut db = RootDatabase::builder().with_default_plugin_suite(starknet_plugin_suite()).with_optimizations(optimizations()).build()?;
    init_dev_corelib(&mut db, corelib.join("src"));
    let crates: Vec<CrateInput> = setup_project(&mut db, dir).map_err(|e| anyhow!("{e}"))?;
    let mut diags = String::new();
    let config = CompilerConfig {
        diagnostics_reporter: DiagnosticsReporter::write_to_string(&mut diags).with_crates(&crates).allow_warnings(),
        replace_ids: true,
        ..Default::default()
    };
    let crate_ids = CrateInput::into_crate_ids(&db, crates.clone());
    let class = compile_contract_in_prepared_db(&db, Some(contract_path), crate_ids, config)
        .map_err(|e| anyhow!("Cairo compilation failed: {e}\n{}", errors_only(&diags)))?;
    let sierra_len = class.sierra_program.len();
    let sierra_json = serde_json::to_string_pretty(&class)?;
    let extracted = class.extract_sierra_program(false).map_err(|e| anyhow!("{e:?}"))?;
    // Debug aid: HD_DUMP_SIERRA=path writes the Sierra program, so a CASM
    // error's statement number (#N) can be traced to its function.
    if let Ok(path) = std::env::var("HD_DUMP_SIERRA") {
        let mut program = extracted.program.clone();
        if let Some(info) = &class.sierra_program_debug_info {
            info.populate(&mut program);
        }
        let mut out = String::new();
        for f in &program.funcs {
            out.push_str(&format!("func {} {}\n", f.entry_point.0, f.id));
        }
        for (i, st) in program.statements.iter().enumerate() {
            out.push_str(&format!("{i}: {st}\n"));
        }
        // One file per class: HD_DUMP_SIERRA=dir/x.sierra writes dir/x.<Contract>.sierra.
        let name = contract_path.rsplit("::").next().unwrap_or("class");
        let path = std::path::Path::new(&path);
        let file = path.with_extension(format!("{name}.sierra"));
        std::fs::write(&file, out)?;
    }
    let casm = CasmContractClass::from_contract_class(class, extracted, false, usize::MAX)
        .map_err(|e| anyhow!("Sierra to CASM failed: {e}"))?;
    Ok(ContractArtifacts {
        sierra_json,
        casm_len: casm.bytecode.len(),
        casm_json: serde_json::to_string_pretty(&casm)?,
        sierra_len,
    })
}

/// Cairo diagnostics without the warnings (each diagnostic is a block
/// separated by a blank line), so a failure shows its errors first.
fn errors_only(diags: &str) -> String {
    let errors: Vec<_> = diags.split("\n\n").filter(|b| !b.trim_start().starts_with("warning")).map(str::trim).filter(|b| !b.is_empty()).collect();
    errors.join("\n\n")
}
