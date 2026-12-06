//! CASM bytecode of a Sierra contract class, attributed to functions:
//! `cargo run -p hd-cairo --example casm_size -- <x.contract_class.json> [depth] [libfunc-of-fn-substring]`.
use cairo_lang_sierra::program::GenStatement;
use cairo_lang_sierra_to_casm::compiler::{SierraToCasmConfig, compile};
use cairo_lang_sierra_to_casm::metadata::{MetadataComputationConfig, calc_metadata};
use cairo_lang_sierra_type_size::ProgramRegistryInfo;
use cairo_lang_starknet_classes::contract_class::ContractClass;
use std::collections::HashMap;

fn main() {
    let a: Vec<String> = std::env::args().collect();
    let depth: usize = a.get(2).and_then(|d| d.parse().ok()).unwrap_or(3);
    let class: ContractClass = serde_json::from_str(&std::fs::read_to_string(&a[1]).unwrap()).unwrap();
    let p = class.extract_sierra_program(true).unwrap().program;
    let info = ProgramRegistryInfo::new(&p).unwrap();
    let meta = calc_metadata(&p, &info, MetadataComputationConfig::default()).unwrap();
    let casm = compile(&p, &info, &meta, SierraToCasmConfig { gas_usage_check: true, max_bytecode_size: usize::MAX }).unwrap();
    let st = &casm.debug_info.sierra_statement_info;
    let total = st.last().map(|s| s.end_offset).unwrap_or(0);
    let mut f: Vec<(usize, String)> = p.funcs.iter().map(|f| (f.entry_point.0, f.id.to_string())).collect();
    f.sort();
    let names: HashMap<_, _> = p.libfunc_declarations.iter().map(|d| (d.id.clone(), d.long_id.generic_id.to_string())).collect();
    let mut by: HashMap<String, usize> = HashMap::new();
    let mut lf: HashMap<String, (usize, usize)> = HashMap::new();
    for (i, (e, name)) in f.iter().enumerate() {
        let end = f.get(i + 1).map(|x| x.0).unwrap_or(p.statements.len());
        let key = name.split("::").take(depth).collect::<Vec<_>>().join("::");
        for j in *e..end {
            let sz = st[j].end_offset - st[j].start_offset;
            *by.entry(key.clone()).or_default() += sz;
            if a.get(3).is_some_and(|s| name.ends_with(s.as_str())) {
                let k = match &p.statements[j] { GenStatement::Invocation(inv) => names[&inv.libfunc_id].clone(), _ => "return".into() };
                let e = lf.entry(k).or_default();
                e.0 += 1;
                e.1 += sz;
            }
        }
    }
    println!("{total} CASM felts");
    let mut v: Vec<_> = by.into_iter().collect();
    v.sort_by(|a, b| b.1.cmp(&a.1));
    for (k, c) in v.iter().take(std::env::var("TOP").ok().and_then(|t| t.parse().ok()).unwrap_or(25)) { println!("{c:7} {:5.1}%  {k}", 100.0 * *c as f64 / total as f64); }
    let mut v: Vec<_> = lf.into_iter().collect();
    v.sort_by(|a, b| b.1.1.cmp(&a.1.1));
    for (k, (n, c)) in v.iter().take(25) { println!("  {c:7} felts {n:6}x  {k}"); }
}
