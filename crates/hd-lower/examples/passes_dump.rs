//! Print a contract's runtime Yul after slot hashing and the Yul -> Yul
//! passes, as the lowering sees it:
//! `cargo run -p hd-lower --example passes_dump -- <file.yul>` (a file as
//! `hyperdrive yul` prints it).
fn main() {
    let a: Vec<String> = std::env::args().collect();
    let text = std::fs::read_to_string(&a[1]).unwrap();
    let o = hd_yul::parse_object(&text).unwrap();
    let an = hd_lower::slots::analyze(&o);
    let o = hd_lower::slots::rewrite(&o, &an);
    let rt = o.runtime().unwrap();
    let p = hd_lower::passes::run(rt);
    println!("{}", hd_yul::print_block(&p.code));
}
