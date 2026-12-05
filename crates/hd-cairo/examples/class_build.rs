//! Compile one contract of a generated project and print its sizes:
//! `cargo run -p hd-cairo --example class_build -- <out/X/cairo> <crate::module::Contract> <corelib>`.
fn main() {
    let a: Vec<String> = std::env::args().collect();
    let r = hd_cairo::compile::contract_class(a[1].as_ref(), a[3].as_ref(), &a[2]).unwrap();
    println!("sierra {} casm {}", r.sierra_len, r.casm_len);
    if let Some(p) = a.get(4) {
        std::fs::write(p, r.sierra_json).unwrap();
    }
}
