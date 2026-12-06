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

/// A source crate the project depends on (e.g. an OpenZeppelin package).
pub struct Dep {
    /// Crate name, as `use` paths name it.
    pub name: String,
    /// Absolute path of its `src` directory.
    pub src: std::path::PathBuf,
    /// Its Cairo edition.
    pub edition: String,
}

impl Project {
    /// Write the project to `dir` (as `dir/cairo_project.toml`, `dir/src/...`).
    pub fn write(&self, dir: &Path) -> Result<()> {
        self.write_with_deps(dir, &[])
    }

    /// `write`, with source crates the project (and each dependency) may
    /// use. Dependencies are compiled without `cfg(test)`, so their own
    /// test modules stay out.
    pub fn write_with_deps(&self, dir: &Path, deps: &[Dep]) -> Result<()> {
        let src = dir.join("src");
        if src.exists() {
            std::fs::remove_dir_all(&src)?;
        }
        for (rel, text) in &self.files {
            let p = src.join(rel);
            std::fs::create_dir_all(p.parent().unwrap())?;
            std::fs::write(p, text)?;
        }
        let mut toml = format!("[crate_roots]\n{} = \"src\"\n", self.name);
        for d in deps {
            toml.push_str(&format!("{} = {:?}\n", d.name, d.src.display().to_string()));
        }
        toml.push_str("\n[config.global]\nedition = \"2025_12\"\n");
        if !deps.is_empty() {
            let all: String = deps.iter().map(|d| format!("{n} = {{ discriminator = \"{n}\" }}\n", n = d.name)).collect();
            toml.push_str(&format!("\n[config.override.{}]\nedition = \"2025_12\"\n\n[config.override.{}.dependencies]\n{all}", self.name, self.name));
            for d in deps {
                // A package may name itself (`use openzeppelin_token::...` inside it).
                let others: String = deps.iter().map(|o| format!("{n} = {{ discriminator = \"{n}\" }}\n", n = o.name)).collect();
                toml.push_str(&format!(
                    "\n[config.override.{n}]\nedition = \"{e}\"\ncfg_set = []\n\n[config.override.{n}.dependencies]\n{others}",
                    n = d.name,
                    e = d.edition
                ));
            }
        }
        std::fs::write(dir.join("cairo_project.toml"), toml)?;
        Ok(())
    }
}

/// A compiled program plus what the runner needs to execute contracts.
pub struct Compiled {
    pub program: Program,
    pub contracts_info: OrderedHashMap<Felt252, ContractInfo>,
    pub function_set_costs: OrderedHashMap<FunctionId, cairo_lang_sierra::extensions::gas::CostTokenMap<i32>>,
    /// Where each Sierra statement came from in the contract modules.
    pub locations: Locations,
}

/// Sierra statement index -> `(file under src/, 0-based line)` in the
/// project's contract modules, innermost first (a statement of an inlined
/// function lists the inlined code, then each call site it was inlined at).
/// From the compiler's debug info; the runtime, infrastructure and harness
/// modules are left out. Used to point a revert at its Solidity source.
pub type Locations = std::collections::HashMap<usize, Vec<(String, u32)>>;

/// Modules of every project that are not lowered contract code.
fn is_contract_module(rel: &str) -> bool {
    !(rel.starts_with("rt/") || matches!(rel, "rt.cairo" | "registry.cairo" | "value_token.cairo" | "precompiles.cairo" | "harness.cairo" | "lib.cairo"))
}

/// The statements' code locations from a program's debug info.
fn code_locations(info: Option<&cairo_lang_sierra::debug_info::DebugInfo>, dir: &Path) -> Locations {
    use cairo_lang_sierra_generator::debug_info::{SourceCodeSpan, SourceFileFullPath};
    let Some(v) = info.and_then(|i| i.annotations.get("github.com/software-mansion/cairo-coverage")) else { return Locations::new() };
    let Ok(map) = serde_json::from_value::<std::collections::HashMap<usize, Vec<(SourceFileFullPath, SourceCodeSpan, bool)>>>(
        v["statements_code_locations"].clone(),
    ) else {
        return Locations::new();
    };
    let src = dir.join("src");
    let src = src.canonicalize().unwrap_or(src);
    let rel = |p: &str| {
        let p = Path::new(p);
        let p = p.canonicalize().unwrap_or_else(|_| p.to_path_buf());
        p.strip_prefix(&src).ok().map(|r| r.to_string_lossy().to_string())
    };
    let mut paths: std::collections::HashMap<String, Option<String>> = std::collections::HashMap::new();
    map.into_iter()
        .filter_map(|(idx, locs)| {
            let v: Vec<(String, u32)> = locs
                .into_iter()
                .filter_map(|(f, span, _)| {
                    let r = paths.entry(f.0.clone()).or_insert_with(|| rel(&f.0)).clone()?;
                    is_contract_module(&r).then_some((r, span.start.line as u32))
                })
                .collect();
            (!v.is_empty()).then_some((idx, v))
        })
        .collect()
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
        // Debug info only (the program is the same): revert locations.
        add_statements_code_locations: true,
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
    let locations = code_locations(compiled.sierra_program.debug_info.as_ref(), dir);
    Ok(Compiled {
        program: compiled.sierra_program.program,
        contracts_info: compiled.metadata.contracts_info,
        function_set_costs: compiled.metadata.function_set_costs,
        locations,
    })
}

/// A deployable Starknet class: Sierra contract class and its CASM.
pub struct ContractArtifacts {
    pub sierra_json: String,
    pub casm_json: String,
    /// Number of Sierra felts and CASM bytecode words (size indicators).
    pub sierra_len: usize,
    pub casm_len: usize,
    /// CASM felts of each Sierra function, by its debug name (code Cairo
    /// inlined counts in the function it was inlined into). Lets the class
    /// splitter estimate the size of a class made of two others: their
    /// functions, each counted once.
    pub fn_sizes: Vec<(String, usize)>,
}

/// Compile one contract module (`crate::module::Contract`) of the project at
/// `dir` for deployment (no test code, no harness).
pub fn contract_class(dir: &Path, corelib: &Path, contract_path: &str) -> Result<ContractArtifacts> {
    let db = contract_db(dir, corelib)?;
    class_in_db(&db.0, &db.1, contract_path)
}

/// A database with the project at `dir` loaded for contract compilation.
fn contract_db(dir: &Path, corelib: &Path) -> Result<(RootDatabase, Vec<CrateInput>)> {
    let mut db = RootDatabase::builder().with_default_plugin_suite(starknet_plugin_suite()).with_optimizations(optimizations()).build()?;
    init_dev_corelib(&mut db, corelib.join("src"));
    let crates: Vec<CrateInput> = setup_project(&mut db, dir).map_err(|e| anyhow!("{e}"))?;
    Ok((db, crates))
}

/// Compile one contract in a prepared database. Several contracts compiled
/// in the same database share its parsing and type checking (salsa).
fn class_in_db(db: &RootDatabase, crates: &[CrateInput], contract_path: &str) -> Result<ContractArtifacts> {
    use cairo_lang_compiler::CompilerConfig;
    use cairo_lang_starknet::compile::compile_contract_in_prepared_db;

    let mut diags = String::new();
    let config = CompilerConfig {
        diagnostics_reporter: DiagnosticsReporter::write_to_string(&mut diags).with_crates(crates).allow_warnings(),
        replace_ids: true,
        // HD_DUMP_SIERRA: which function (inlined ones included) each statement came from.
        add_statements_functions: std::env::var_os("HD_DUMP_SIERRA").is_some(),
        ..Default::default()
    };
    let crate_ids = CrateInput::into_crate_ids(db, crates.to_vec());
    let class = compile_contract_in_prepared_db(db, Some(contract_path), crate_ids, config)
        .map_err(|e| anyhow!("Cairo compilation failed: {e}\n{}", errors_only(&diags)))?;
    artifacts(class, contract_path)
}

/// `contract_class` for several contract modules of one project, compiled
/// in one database (the project is analysed once).
pub fn contract_classes_in_dir(dir: &Path, corelib: &Path, contract_paths: &[&str]) -> Result<Vec<ContractArtifacts>> {
    use cairo_lang_compiler::CompilerConfig;
    use cairo_lang_starknet::compile::compile_prepared_db;
    use cairo_lang_defs::ids::TopLevelLanguageElementId;
    use cairo_lang_starknet::contract::find_contracts;

    let mut db = RootDatabase::builder().with_default_plugin_suite(starknet_plugin_suite()).with_optimizations(optimizations()).build()?;
    init_dev_corelib(&mut db, corelib.join("src"));
    let crates: Vec<CrateInput> = setup_project(&mut db, dir).map_err(|e| anyhow!("{e}"))?;
    let mut diags = String::new();
    let config = CompilerConfig {
        diagnostics_reporter: DiagnosticsReporter::write_to_string(&mut diags).with_crates(&crates).allow_warnings(),
        replace_ids: true,
        add_statements_functions: std::env::var_os("HD_DUMP_SIERRA").is_some(),
        ..Default::default()
    };
    let crate_ids = CrateInput::into_crate_ids(&db, crates.clone());
    let found = find_contracts(&db, &crate_ids);
    let mut chosen = Vec::new();
    for path in contract_paths {
        let c = found.iter().find(|c| c.submodule_id.full_path(&db) == *path).ok_or_else(|| anyhow!("no contract `{path}` in the project"))?;
        chosen.push(c);
    }
    let classes = compile_prepared_db(&db, &chosen, config).map_err(|e| anyhow!("Cairo compilation failed: {e}\n{}", errors_only(&diags)))?;
    classes.into_iter().zip(contract_paths).map(|(class, path)| artifacts(class, path)).collect()
}

/// Sierra and CASM of a compiled contract class.
fn artifacts(class: cairo_lang_starknet_classes::contract_class::ContractClass, contract_path: &str) -> Result<ContractArtifacts> {
    use cairo_lang_starknet_classes::casm_contract_class::CasmContractClass;
    let sierra_len = class.sierra_program.len();
    let sierra_json = serde_json::to_string_pretty(&class)?;
    let extracted = class.extract_sierra_program(false).map_err(|e| anyhow!("{e:?}"))?;
    // Debug aid: HD_DUMP_SIERRA=path writes the Sierra program, so a CASM
    // error's statement number (#N) can be traced to its function, and
    // `<path>.<Contract>.casm_sizes`: CASM felts per Sierra function, largest
    // first (where a class's size goes).
    // `<path>.<Contract>.casm_attr`: CASM felts per (Sierra function, stack of
    // source functions, innermost first), so code Cairo inlined is charged
    // to the function it came from.
    let stmt_fns: Option<std::collections::HashMap<usize, Vec<String>>> = class
        .sierra_program_debug_info
        .as_ref()
        .and_then(|i| i.annotations.get("github.com/software-mansion/cairo-profiler"))
        .and_then(|v| v.get("statements_functions"))
        .and_then(|v| serde_json::from_value::<std::collections::HashMap<String, Vec<String>>>(v.clone()).ok())
        .map(|m| m.into_iter().filter_map(|(k, v)| Some((k.parse().ok()?, v))).collect());
    let dump = std::env::var("HD_DUMP_SIERRA").ok().map(|path| {
        let mut program = extracted.program.clone();
        if let Some(info) = &class.sierra_program_debug_info {
            info.populate(&mut program);
        }
        (path, program)
    });
    if let Some((path, program)) = &dump {
        let mut out = String::new();
        for f in &program.funcs {
            out.push_str(&format!("func {} {}\n", f.entry_point.0, f.id));
        }
        for (i, st) in program.statements.iter().enumerate() {
            out.push_str(&format!("{i}: {st}\n"));
        }
        // One file per class: HD_DUMP_SIERRA=dir/x.sierra writes dir/x.<Contract>.sierra.
        let name = contract_path.rsplit("::").next().unwrap_or("class");
        let file = std::path::Path::new(path).with_extension(format!("{name}.sierra"));
        std::fs::write(&file, out)?;
    }
    let names: Vec<(usize, String)> = {
        let mut program = extracted.program.clone();
        if let Some(info) = &class.sierra_program_debug_info {
            info.populate(&mut program);
        }
        let mut v: Vec<(usize, String)> = program.funcs.iter().map(|f| (f.entry_point.0, f.id.to_string())).collect();
        v.sort();
        v
    };
    let (casm, debug) = CasmContractClass::from_contract_class_with_debug_info(class, extracted, false, usize::MAX)
        .map_err(|e| anyhow!("Sierra to CASM failed: {e}"))?;
    let fn_sizes: Vec<(String, usize)> = names
        .iter()
        .enumerate()
        .map(|(k, (start, name))| {
            let end = names.get(k + 1).map(|s| s.0).unwrap_or(debug.sierra_statement_info.len());
            (name.clone(), debug.sierra_statement_info[*start..end].iter().map(|i| i.end_offset - i.start_offset).sum())
        })
        .collect();
    if let Some((path, program)) = &dump {
        let mut starts: Vec<(usize, String)> = program.funcs.iter().map(|f| (f.entry_point.0, f.id.to_string())).collect();
        starts.sort();
        let mut sizes: Vec<(usize, String)> = Vec::new();
        for (k, (start, name)) in starts.iter().enumerate() {
            let end = starts.get(k + 1).map(|s| s.0).unwrap_or(debug.sierra_statement_info.len());
            let n: usize = debug.sierra_statement_info[*start..end].iter().map(|i| i.end_offset - i.start_offset).sum();
            sizes.push((n, name.clone()));
        }
        sizes.sort_by(|a, b| b.cmp(a));
        let mut out: String = sizes.iter().map(|(n, f)| format!("{n} {f}\n")).collect();
        // Then each statement's CASM felts: `#<statement> <felts>`.
        for (i, s) in debug.sierra_statement_info.iter().enumerate() {
            out.push_str(&format!("#{i} {}\n", s.end_offset - s.start_offset));
        }
        let name = contract_path.rsplit("::").next().unwrap_or("class");
        std::fs::write(std::path::Path::new(path).with_extension(format!("{name}.casm_sizes")), out)?;
        if let Some(m) = &stmt_fns {
            let mut agg: std::collections::BTreeMap<(String, String), usize> = Default::default();
            for (k, (start, name)) in starts.iter().enumerate() {
                let end = starts.get(k + 1).map(|s| s.0).unwrap_or(debug.sierra_statement_info.len());
                for i in *start..end {
                    let n = debug.sierra_statement_info[i].end_offset - debug.sierra_statement_info[i].start_offset;
                    let inner = m.get(&i).map(|v| v.join(" < ")).unwrap_or_else(|| "?".into());
                    *agg.entry((name.clone(), inner)).or_default() += n;
                }
            }
            let out: String = agg.iter().map(|((f, i), n)| format!("{n}\t{f}\t{i}\n")).collect();
            std::fs::write(std::path::Path::new(path).with_extension(format!("{name}.casm_attr")), out)?;
        }
    }
    Ok(ContractArtifacts {
        sierra_json,
        casm_len: casm.bytecode.len(),
        casm_json: serde_json::to_string_pretty(&casm)?,
        sierra_len,
        fn_sizes,
    })
}

/// Cairo diagnostics without the warnings (each diagnostic is a block
/// separated by a blank line), so a failure shows its errors first.
fn errors_only(diags: &str) -> String {
    let errors: Vec<_> = diags.split("\n\n").filter(|b| !b.trim_start().starts_with("warning")).map(str::trim).filter(|b| !b.is_empty()).collect();
    errors.join("\n\n")
}

// ---- cached compilation from memory ------------------------------------------

/// Where a result came from, for progress output and `--timings`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Source {
    Cache,
    Compiled,
}

/// The compile options that are not in the source: part of every key.
fn options_key(k: &mut crate::cache::Key) {
    k.str(&std::env::var("HD_INLINE").unwrap_or_default());
}

#[derive(serde::Serialize, serde::Deserialize)]
struct CachedProgram {
    program: Program,
    contracts_info: Vec<(Felt252, ContractInfo)>,
    function_set_costs: Vec<(FunctionId, cairo_lang_sierra::extensions::gas::CostTokenMap<i32>)>,
    locations: Vec<(usize, Vec<(String, u32)>)>,
}

/// [`compile`] for a project given as files, through the build cache.
pub fn compile_project(project: &Project, corelib: &Path) -> Result<(Compiled, Source)> {
    let mut k = crate::cache::Key::new("test-program");
    k.str(&project.name).files(&project.files).str(&crate::cache::corelib_fingerprint(corelib)?);
    options_key(&mut k);
    let key = k.finish();
    if let Some(c) = crate::cache::get(&key).and_then(|b| serde_json::from_slice::<CachedProgram>(&b).ok()) {
        return Ok((
            Compiled {
                program: c.program,
                contracts_info: c.contracts_info.into_iter().collect(),
                function_set_costs: c.function_set_costs.into_iter().collect(),
                locations: c.locations.into_iter().collect(),
            },
            Source::Cache,
        ));
    }
    let scratch = crate::cache::Scratch::new()?;
    project.write(&scratch.0)?;
    let c = compile(&scratch.0, corelib)?;
    let entry = CachedProgram {
        program: c.program.clone(),
        contracts_info: c.contracts_info.iter().map(|(k, v)| (*k, v.clone())).collect(),
        function_set_costs: c.function_set_costs.iter().map(|(k, v)| (k.clone(), v.clone())).collect(),
        locations: c.locations.iter().map(|(k, v)| (*k, v.clone())).collect(),
    };
    crate::cache::put(&key, &serde_json::to_vec(&entry)?)?;
    Ok((c, Source::Compiled))
}

#[derive(serde::Serialize, serde::Deserialize)]
struct CachedClass {
    sierra_json: String,
    casm_json: String,
    sierra_len: usize,
    casm_len: usize,
    #[serde(default)]
    fn_sizes: Vec<(String, usize)>,
}

/// Deployable classes `paths` (`crate::module::Contract`) of a project given
/// as files, through the build cache. Classes not in the cache are compiled
/// together in one database, so they share the frontend work.
pub fn contract_classes(project: &Project, corelib: &Path, paths: &[String]) -> Result<Vec<(ContractArtifacts, Source)>> {
    let dump = std::env::var_os("HD_DUMP_SIERRA").is_some();
    let base = {
        let mut k = crate::cache::Key::new("contract-class");
        k.str(&project.name).files(&project.files).str(&crate::cache::corelib_fingerprint(corelib)?);
        options_key(&mut k);
        k.finish()
    };
    let key = |path: &str| {
        let mut k = crate::cache::Key::new("contract-class-path");
        k.str(&base).str(path);
        k.finish()
    };
    let mut out: Vec<Option<(ContractArtifacts, Source)>> = paths
        .iter()
        .map(|p| {
            if dump {
                return None;
            }
            let c: CachedClass = serde_json::from_slice(&crate::cache::get(&key(p))?).ok()?;
            Some((
                ContractArtifacts { sierra_json: c.sierra_json, casm_json: c.casm_json, sierra_len: c.sierra_len, casm_len: c.casm_len, fn_sizes: c.fn_sizes },
                Source::Cache,
            ))
        })
        .collect();
    if out.iter().any(Option::is_none) {
        let scratch = crate::cache::Scratch::new()?;
        project.write(&scratch.0)?;
        let (db, crates) = contract_db(&scratch.0, corelib)?;
        for (i, p) in paths.iter().enumerate() {
            if out[i].is_some() {
                continue;
            }
            let a = class_in_db(&db, &crates, p)?;
            let entry = CachedClass { sierra_json: a.sierra_json.clone(), casm_json: a.casm_json.clone(), sierra_len: a.sierra_len, casm_len: a.casm_len, fn_sizes: a.fn_sizes.clone() };
            crate::cache::put(&key(p), &serde_json::to_vec(&entry)?)?;
            out[i] = Some((a, Source::Compiled));
        }
    }
    Ok(out.into_iter().map(Option::unwrap).collect())
}
