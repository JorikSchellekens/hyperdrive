//! Attribute a Sierra contract class's statements to modules:
//! `cargo run -p hd-cairo --example class_size -- <x.contract_class.json> [depth]`.
use cairo_lang_starknet_classes::contract_class::ContractClass;
use std::collections::HashMap;

fn main() {
    let a: Vec<String> = std::env::args().collect();
    let depth: usize = a.get(2).and_then(|d| d.parse().ok()).unwrap_or(3);
    let class: ContractClass = serde_json::from_str(&std::fs::read_to_string(&a[1]).unwrap()).unwrap();
    let p = class.extract_sierra_program(true).unwrap().program;
    let mut f: Vec<(usize, String)> = p.funcs.iter().map(|f| (f.entry_point.0, f.id.to_string())).collect();
    f.sort();
    let n = p.statements.len();
    let mut by: HashMap<String, usize> = HashMap::new();
    for (i, (e, name)) in f.iter().enumerate() {
        let end = f.get(i + 1).map(|x| x.0).unwrap_or(n);
        let key = name.split("::").take(depth).collect::<Vec<_>>().join("::");
        *by.entry(key).or_default() += end - e;
    }
    let mut v: Vec<_> = by.into_iter().collect();
    v.sort_by(|a, b| b.1.cmp(&a.1));
    println!("{n} statements");
    for (k, c) in v.iter().take(30) {
        println!("{c:7} {:5.1}%  {k}", 100.0 * *c as f64 / n as f64);
    }
}
