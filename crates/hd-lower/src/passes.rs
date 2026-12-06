//! The Yul -> Yul optimisation passes that run before the lowering, each
//! separate from it and individually justified in its own module, so the
//! lowering itself stays syntax-directed (and its Lean proof unchanged).
//!
//! `HD_NO_OPT=fold,memfwd,scratch` (or `all`) switches passes off, for measuring what
//! each one pays.

use hd_yul::Object;

fn enabled(pass: &str) -> bool {
    match std::env::var("HD_NO_OPT") {
        Ok(v) => !v.split(',').any(|p| p == pass || p == "all"),
        Err(_) => true,
    }
}

/// Run the enabled passes on one object's code (not its nested objects).
pub fn run(o: &Object) -> Object {
    let mut o = o.clone();
    // Forwarding exposes literal offsets (0x80, 0xa0, ...) that folding
    // propagates, which lets forwarding see further; a few rounds reach a
    // fixed point on solc's output.
    for _ in 0..3 {
        let before = o.code.clone();
        if enabled("fold") {
            o = crate::fold::fold_object(&o);
        }
        if enabled("memfwd") {
            o = crate::memfwd::forward_object(&o);
        }
        if o.code == before {
            break;
        }
    }
    if enabled("fold") {
        o = crate::fold::fold_object(&o);
    }
    // After forwarding has turned slot hashes of known words into
    // `hd.slot_hash_words`, the scratch stores that fed them may be dead.
    if enabled("scratch") {
        o = crate::scratch::eliminate_object(&o);
    }
    o
}
