use hd_cairo::{Project, compile, toolchain};

#[test]
fn runtime_compiles() {
    let corelib = toolchain::find_corelib().unwrap().expect("run `hyperdrive doctor` first");
    hd_lower::runtime::assert_current(&std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../../runtime"));
    let mut files: Vec<(String, String)> =
        hd_lower::runtime::FILES.iter().map(|(p, t)| (p.to_string(), t.to_string())).collect();
    files.push(("slot_trace.cairo".into(), hd_lower::contract::slot_trace(true)));
    files.push(("addr_mode.cairo".into(), hd_lower::contract::addr_mode(1)));
    files.push(("precompile_mode.cairo".into(), hd_lower::contract::precompile_mode(false)));
    files.push(("libs.cairo".into(), hd_lower::contract::libs_module(&[])));
    files.push(("lib.cairo".into(), "pub mod rt;\npub mod slot_trace;\npub mod addr_mode;\npub mod precompile_mode;\npub mod libs;\n".into()));
    // One directory per process: worktrees and checkouts on this machine
    // share the temp dir, and a concurrent run writing its own runtime
    // sources into a shared one made a run compile the wrong ones.
    let dir = std::env::temp_dir().join(format!("hd-runtime-compiles-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    Project { name: "hd_test".into(), files }.write(&dir).unwrap();
    let r = compile(&dir, &corelib);
    let _ = std::fs::remove_dir_all(&dir);
    if let Err(e) = r {
        panic!("{e}");
    }
}
