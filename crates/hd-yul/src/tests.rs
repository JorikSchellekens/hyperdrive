use crate::*;

const COUNTER_IR: &str = include_str!("../tests/fixtures/counter.ir.yul");
const COUNTER_OPT: &str = include_str!("../tests/fixtures/counter.opt.yul");

/// Printing is a fixpoint: print(parse(print(parse(x)))) == print(parse(x)).
fn roundtrip(src: &str) {
    let once = print_object(&parse_object(src).unwrap());
    let twice = print_object(&parse_object(&once).unwrap_or_else(|e| panic!("reparse failed: {e}\n{once}")));
    assert_eq!(once, twice);
}

#[test]
fn parses_solc_ir() {
    roundtrip(COUNTER_IR);
    roundtrip(COUNTER_OPT);
}

#[test]
fn finds_runtime_object_and_use_src() {
    let o = parse_object(COUNTER_OPT).unwrap();
    assert_eq!(o.name, "Counter_82");
    assert_eq!(o.runtime().unwrap().name, "Counter_82_deployed");
    assert_eq!(o.use_src, vec![(0, "Counter.sol".to_string())]);
}

fn find_call<'a>(b: &'a Block, name: &str) -> Option<&'a Expr> {
    fn in_expr<'a>(e: &'a Expr, name: &str) -> Option<&'a Expr> {
        match e {
            Expr::Call { name: n, args, .. } => {
                if n.name == name { Some(e) } else { args.iter().find_map(|a| in_expr(a, name)) }
            }
            _ => None,
        }
    }
    b.stmts.iter().find_map(|s| match s {
        Stmt::Block(b) => find_call(b, name),
        Stmt::Expr(e) => in_expr(e, name),
        Stmt::Let { value: Some(e), .. } | Stmt::Assign { value: e, .. } => in_expr(e, name),
        Stmt::If { cond, body, .. } => in_expr(cond, name).or_else(|| find_call(body, name)),
        _ => None,
    })
}

#[test]
fn src_comments_map_to_solidity() {
    let o = parse_object(COUNTER_OPT).unwrap();
    let caller = find_call(&o.code, "caller").expect("constructor reads msg.sender");
    let src = caller.loc().src.unwrap();
    assert_eq!((src.source, src.start, src.end), (0, 374, 384));
}

#[test]
fn literals() {
    let b = parse_block(r#"{ let a := 0x10 let b := "ab" let c := hex"ff00" let d := true }"#).unwrap();
    let vals: Vec<_> = b
        .stmts
        .iter()
        .map(|s| match s {
            Stmt::Let { value: Some(Expr::Lit(l)), .. } => l.value,
            _ => unreachable!(),
        })
        .collect();
    use alloy_primitives::U256;
    assert_eq!(vals[0], U256::from(16));
    assert_eq!(vals[1], U256::from(0x6162u64) << 240);
    assert_eq!(vals[2], U256::from(0xff00u64) << 240);
    assert_eq!(vals[3], U256::from(1));
}

#[test]
fn errors_have_positions() {
    let src = "{\n  let x := \n}";
    let err = parse_block(src).unwrap_err();
    assert_eq!(err.line_col(src), (3, 1));
    assert!(err.message.contains("expected expression"), "{}", err.message);
}

#[test]
fn control_flow() {
    let src = r#"{
        function f(a, b) -> r {
            for { let i := 0 } lt(i, a) { i := add(i, 1) } {
                if eq(i, b) { break }
                switch i
                case 0 { continue }
                default { r := add(r, i) }
            }
            leave
        }
    }"#;
    let b = parse_block(src).unwrap();
    let printed = print_block(&b);
    assert_eq!(print_block(&parse_block(&printed).unwrap()), printed);
}
