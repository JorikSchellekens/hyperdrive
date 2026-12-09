//! The Yul -> Yul optimisation passes that run before the lowering, each
//! separate from it and individually justified in its own module, so the
//! lowering itself stays syntax-directed (and its Lean proof unchanged).
//!
//! Each pass runs only when its input passes the well-formedness check its
//! proof needs (crate::wf; Lean: Pipeline/Passes.lean `foldG`, `memfwdG`,
//! `scratchG`). The lowering checks the parsed Yul first and fails the build
//! when it is not well formed, so the first pass always runs.
//!
//! `HD_NO_OPT=fold,memfwd,scratch` (or `all`) switches passes off, for measuring what
//! each one pays. Child-offset propagation (crate::dataprop) is not an
//! optimisation: `all` leaves it on, only `HD_NO_OPT=dataprop` (for
//! comparing the bare lowering with its Lean transcription) switches it off.

use hd_yul::Object;

fn enabled(pass: &str) -> bool {
    match std::env::var("HD_NO_OPT") {
        Ok(v) => !v.split(',').any(|p| p == pass || p == "all"),
        Err(_) => true,
    }
}

/// A pass whose input fails its check is skipped (sound, but it would mean a
/// pass does not preserve well-formedness: say so in debug builds).
fn skipped(pass: &str, o: &Object) -> Object {
    if cfg!(debug_assertions) {
        eprintln!("hd: the input of {pass} in object {} fails its well-formedness check; pass skipped", o.name);
    }
    o.clone()
}

/// `foldG`
fn fold(o: &Object) -> Object {
    if crate::wf::pass_ok(o) { crate::fold::fold_object(o) } else { skipped("fold", o) }
}

/// `memfwdG`
fn memfwd(o: &Object) -> Object {
    if crate::wf::pass_ok(o) { crate::memfwd::forward_object(o) } else { skipped("memfwd", o) }
}

/// `scratchG`
fn scratch(o: &Object) -> Object {
    if crate::wf::scratch_ok(o) { crate::scratch::eliminate_object(o) } else { skipped("scratch", o) }
}

/// Run the enabled passes on one object's code (not its nested objects).
/// Child-offset propagation (crate::dataprop, Lean `dataG`) always runs
/// first: which runtime call a `datacopy` lowers to depends on it.
pub fn run(o: &Object) -> Object {
    let no_dataprop = std::env::var("HD_NO_OPT").is_ok_and(|v| v.split(',').any(|p| p == "dataprop"));
    let mut o = if no_dataprop { o.clone() } else { crate::dataprop::propagate_object(o) };
    // Forwarding exposes literal offsets (0x80, 0xa0, ...) that folding
    // propagates, which lets forwarding see further; a few rounds reach a
    // fixed point on solc's output.
    for _ in 0..3 {
        let before = o.code.clone();
        if enabled("fold") {
            o = fold(&o);
        }
        if enabled("memfwd") {
            o = memfwd(&o);
        }
        if o.code == before {
            break;
        }
    }
    if enabled("fold") {
        o = fold(&o);
    }
    // After forwarding has turned slot hashes of known words into
    // `hd.slot_hash_words`, the scratch stores that fed them may be dead.
    if enabled("scratch") {
        o = scratch(&o);
    }
    o
}
