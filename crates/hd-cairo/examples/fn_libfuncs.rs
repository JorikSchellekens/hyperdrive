//! Libfunc histogram of one function in a Sierra contract class:
//! `cargo run -p hd-cairo --example fn_libfuncs -- <x.contract_class.json> <function substring>`.
use cairo_lang_sierra::program::{GenStatement, Statement};
use cairo_lang_starknet_classes::contract_class::ContractClass;
use std::collections::HashMap;

fn main() {
    let a: Vec<String> = std::env::args().collect();
    let class: ContractClass = serde_json::from_str(&std::fs::read_to_string(&a[1]).unwrap()).unwrap();
    let p = class.extract_sierra_program(true).unwrap().program;
    let mut f: Vec<(usize, String)> = p.funcs.iter().map(|f| (f.entry_point.0, f.id.to_string())).collect();
    f.sort();
    let names: HashMap<_, _> = p.libfunc_declarations.iter().map(|d| (d.id.clone(), d.long_id.generic_id.to_string())).collect();
    let mut h: HashMap<String, usize> = HashMap::new();
    let mut total = 0;
    for (i, (e, name)) in f.iter().enumerate() {
        if !name.ends_with(&a[2]) { continue; }
        let end = f.get(i + 1).map(|x| x.0).unwrap_or(p.statements.len());
        for s in &p.statements[*e..end] {
            total += 1;
            let k = match s { GenStatement::Invocation(inv) => names[&inv.libfunc_id].clone(), Statement::Return(_) => "return".into() };
            *h.entry(k).or_default() += 1;
        }
    }
    let mut v: Vec<_> = h.into_iter().collect();
    v.sort_by(|a, b| b.1.cmp(&a.1));
    println!("{total} statements");
    for (k, c) in v.iter().take(30) { println!("{c:7}  {k}"); }
}
