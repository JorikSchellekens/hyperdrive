//! Library linking, a Yul -> Yul pass (what solc's linker does to EVM
//! bytecode): `linkersymbol("file:Lib")` becomes the literal address of
//! library `file:Lib` when the build links it.
//!
//! A linked library is its own class (built separately; hyperdrive
//! `pipeline::link_libraries`), and its address is an alias derived from
//! that class hash (`alias_of`). Calls to it are solc's: `delegatecall`
//! to that address, which rt::call runs as a library call of the class
//! the generated `crate::libs` table gives for it (contract::libs_module).
//! The pass only replaces an expression whose value is fixed for the whole
//! execution by the literal of that value, so behaviour is unchanged given
//! that `linkersymbol` returns it (justification: on the EVM, the linker
//! writes the same constant into the bytecode before deployment).
//! Libraries the build does not link keep `linkersymbol`, which reads the
//! alias registry (rt::env::linkersymbol, HD0171).

use std::collections::BTreeMap;

use alloy_primitives::U256;
use hd_yul::{Block, Expr, LitKind, Literal, Object, Stmt};

/// The address standing for a linked library: the low 160 bits of its
/// class hash. Registry aliases of contracts are CREATE/CREATE2 addresses
/// or low bits of Starknet addresses, so a collision with one is as
/// unlikely as a 160-bit hash collision (assumption A-LIBRARY).
/// Lean: `LinkProof.aliasBytes`, `aliasOf_eq`.
pub fn alias_of(class_hash: &[u8; 32]) -> [u8; 20] {
    let mut a = [0u8; 20];
    a.copy_from_slice(&class_hash[12..]);
    a
}

/// rt::precompile::is_precompile: 0x01..=0x11 and 0x100.
fn is_precompile(a: &[u8; 20]) -> bool {
    let v = U256::from_be_slice(a);
    (v != U256::ZERO && v <= U256::from(0x11u64)) || v == U256::from(0x100u64)
}

/// Check the table `crate::libs` will hold, as (name, alias, class hash),
/// before it is generated: every alias nonzero and not a precompile
/// address, every class hash nonzero, and no two libraries with the same
/// alias. Then `class_of` gives each library's class for its alias and 0
/// for every other address (Lean: `LinkProof.checkTable`,
/// `classOf_lookup`, `classOf_ne_zero`). A build fails otherwise.
pub fn check_table(libs: &[(String, [u8; 20], [u8; 32])]) -> Result<(), String> {
    for (i, (name, alias, hash)) in libs.iter().enumerate() {
        if *alias == [0u8; 20] {
            return Err(format!("library {name} would have address 0 (its class hash ends in 20 zero bytes)"));
        }
        if is_precompile(alias) {
            return Err(format!("library {name} would have a precompile's address"));
        }
        if *hash == [0u8; 32] {
            return Err(format!("library {name} has class hash 0"));
        }
        if let Some((other, ..)) = libs[i + 1..].iter().find(|(_, b, _)| b == alias) {
            return Err(format!(
                "libraries {name} and {other} would have the same address 0x{} (the low 160 bits of their class hashes collide)",
                alias.iter().map(|b| format!("{b:02x}")).collect::<String>()
            ));
        }
    }
    Ok(())
}

/// The `file:Lib` names of `linkersymbol` calls in `o` and its sub-objects.
pub fn symbols(o: &Object) -> Vec<String> {
    let mut out = Vec::new();
    fn block(b: &Block, out: &mut Vec<String>) {
        for s in &b.stmts {
            stmt(s, out);
        }
    }
    fn stmt(s: &Stmt, out: &mut Vec<String>) {
        match s {
            Stmt::Block(b) => block(b, out),
            Stmt::Function(f) => block(&f.body, out),
            Stmt::Let { value, .. } => {
                if let Some(e) = value {
                    expr(e, out)
                }
            }
            Stmt::Assign { value, .. } | Stmt::Expr(value) => expr(value, out),
            Stmt::If { cond, body, .. } => {
                expr(cond, out);
                block(body, out)
            }
            Stmt::Switch { expr: e, cases, default, .. } => {
                expr(e, out);
                for c in cases {
                    block(&c.body, out);
                }
                if let Some(d) = default {
                    block(d, out)
                }
            }
            Stmt::For { init, cond, post, body, .. } => {
                block(init, out);
                expr(cond, out);
                block(post, out);
                block(body, out)
            }
            Stmt::Break(_) | Stmt::Continue(_) | Stmt::Leave(_) => {}
        }
    }
    fn expr(e: &Expr, out: &mut Vec<String>) {
        if let Expr::Call { name, args, .. } = e {
            if name.name == "linkersymbol"
                && let Some(Expr::Lit(l)) = args.first()
            {
                out.push(l.text.trim_matches('"').to_string());
            }
            for a in args {
                expr(a, out);
            }
        }
    }
    fn object(o: &Object, out: &mut Vec<String>) {
        block(&o.code, out);
        for c in &o.objects {
            object(c, out);
        }
    }
    object(o, &mut out);
    out.sort();
    out.dedup();
    out
}

/// Replace `linkersymbol("file:Lib")` by the literal address of every
/// library in `addresses`.
pub fn apply(o: &Object, addresses: &BTreeMap<String, [u8; 20]>) -> Object {
    let mut o = o.clone();
    if !addresses.is_empty() {
        object(&mut o, addresses);
    }
    o
}

fn object(o: &mut Object, m: &BTreeMap<String, [u8; 20]>) {
    block(&mut o.code, m);
    for c in &mut o.objects {
        object(c, m);
    }
}

fn block(b: &mut Block, m: &BTreeMap<String, [u8; 20]>) {
    for s in &mut b.stmts {
        stmt(s, m);
    }
}

fn stmt(s: &mut Stmt, m: &BTreeMap<String, [u8; 20]>) {
    match s {
        Stmt::Block(b) => block(b, m),
        Stmt::Function(f) => block(&mut f.body, m),
        Stmt::Let { value, .. } => {
            if let Some(e) = value {
                expr(e, m)
            }
        }
        Stmt::Assign { value, .. } | Stmt::Expr(value) => expr(value, m),
        Stmt::If { cond, body, .. } => {
            expr(cond, m);
            block(body, m)
        }
        Stmt::Switch { expr: e, cases, default, .. } => {
            expr(e, m);
            for c in cases {
                block(&mut c.body, m);
            }
            if let Some(d) = default {
                block(d, m)
            }
        }
        Stmt::For { init, cond, post, body, .. } => {
            block(init, m);
            expr(cond, m);
            block(post, m);
            block(body, m)
        }
        Stmt::Break(_) | Stmt::Continue(_) | Stmt::Leave(_) => {}
    }
}

/// Lean: `LinkProof.linkE` (proofs/Hyperdrive/Link.lean, `link_correct`).
fn expr(e: &mut Expr, m: &BTreeMap<String, [u8; 20]>) {
    let Expr::Call { name, args, loc } = e else { return };
    if name.name == "linkersymbol"
        && let [Expr::Lit(l)] = args.as_slice()
        && let Some(a) = m.get(l.text.trim_matches('"'))
    {
        let value = U256::from_be_slice(a);
        *e = Expr::Lit(Literal { value, kind: LitKind::Number, text: format!("{value:#x}"), loc: *loc });
        return;
    }
    for a in args {
        expr(a, m);
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn links_known_libraries_only() {
        let src = r#"object "C" { code { let a := linkersymbol("x.sol:L") let b := linkersymbol("x.sol:M") } }"#;
        let o = hd_yul::parse_object(src).unwrap();
        assert_eq!(symbols(&o), vec!["x.sol:L".to_string(), "x.sol:M".to_string()]);
        let mut m = BTreeMap::new();
        m.insert("x.sol:L".to_string(), [0x11u8; 20]);
        let linked = apply(&o, &m);
        assert_eq!(symbols(&linked), vec!["x.sol:M".to_string()]);
        let text = hd_yul::print_object(&linked);
        assert!(text.contains("0x1111111111111111111111111111111111111111"), "{text}");
    }

    #[test]
    fn links_only_single_literal_calls() {
        let src = r#"object "C" { code { let a := linkersymbol("x.sol:L", 1) } }"#;
        let o = hd_yul::parse_object(src).unwrap();
        let mut m = BTreeMap::new();
        m.insert("x.sol:L".to_string(), [0x11u8; 20]);
        let text = hd_yul::print_object(&apply(&o, &m));
        assert!(text.contains("linkersymbol"), "{text}");
    }

    #[test]
    fn table_check() {
        let lib = |n: &str, a: u8, h: u8| (n.to_string(), [a; 20], [h; 32]);
        assert!(check_table(&[lib("a", 0x21, 1), lib("b", 0x22, 2)]).is_ok());
        let e = check_table(&[lib("a", 0x21, 1), lib("b", 0x21, 2)]).unwrap_err();
        assert!(e.contains("same address"), "{e}");
        assert!(check_table(&[lib("a", 0, 1)]).unwrap_err().contains("address 0"));
        assert!(check_table(&[lib("a", 0x21, 0)]).unwrap_err().contains("class hash 0"));
        let mut p = [0u8; 20];
        p[19] = 0x05;
        assert!(check_table(&[("p".into(), p, [1; 32])]).unwrap_err().contains("precompile"));
        p[18] = 0x01;
        p[19] = 0x00;
        assert!(check_table(&[("p".into(), p, [1; 32])]).unwrap_err().contains("precompile"));
    }

    #[test]
    fn alias_is_the_low_160_bits() {
        let mut h = [0u8; 32];
        h[31] = 7;
        h[12] = 1;
        let a = alias_of(&h);
        assert_eq!(a[0], 1);
        assert_eq!(a[19], 7);
    }
}
