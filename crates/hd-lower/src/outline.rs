//! Outlining inside a function: when one external function's code does not
//! fit in a class even alone (class splitting, crate::split, works by whole
//! dispatcher cases), some of the Yul functions it calls run in outline
//! classes instead, reached by library call (rt::outline).
//!
//! Two pieces, both outside the lowering proper:
//!
//! - In a class that calls an outlined function, the function's body is
//!   replaced at lowering time by a stub that sends its arguments and the
//!   frame to the outline class and takes back its results, the frame and
//!   how it ended (crate::lower::lower_object_with). Everything else in the class is
//!   lowered as before.
//! - An outline class is the runtime object's functions, unchanged, plus an
//!   entry point per outlined function. Its Yul object ([`object`]) holds
//!   the functions defined outside function bodies and, as its top-level
//!   code, one never-executed call of each outlined function on unknown
//!   arguments followed by a `return` of memory at a non-literal range
//!   (a read of every byte). The Yul -> Yul passes (crate::passes) only use
//!   facts that hold at every call site and only remove stores that no later
//!   read can see (scratch.rs also needs solc's `mstore(64, ..)` first, which
//!   this object lacks), so this call site makes them assume nothing about
//!   the memory the function starts with, and keep
//!   every store it leaves for its caller: exactly what is true of a call
//!   from another class.
//!
//! Why behaviour is unchanged (SPEC "Outlining inside a function"): Yul
//! functions see only their arguments, the frame (memory, calldata,
//! returndata, ...) and the world (storage, balances, other contracts).
//! The library call runs on this contract's storage with the same caller
//! and address; the stub moves the arguments and every part of the frame
//! the function can read into the outline class, and every part it can
//! change back; results, `return` and `stop` come back as values, and a
//! failing halt panics with the same data in either class (proved: Lean
//! `OutlineProof.outline_correct`, with the builtins' invariants proved from
//! their transcriptions: `OutlineEnvProof.outline_correct_env`).

use std::collections::{BTreeMap, BTreeSet, HashMap};

use alloy_primitives::U256;
use anyhow::Result;
use hd_yul::{Block, FunctionDef, Object, Stmt};

/// Functions defined outside function bodies (each with its nested ones).
fn top_functions(b: &Block, out: &mut Vec<FunctionDef>) {
    for s in &b.stmts {
        match s {
            Stmt::Function(f) => out.push(f.clone()),
            Stmt::Block(b) | Stmt::If { body: b, .. } => top_functions(b, out),
            Stmt::Switch { cases, default, .. } => {
                for c in cases {
                    top_functions(&c.body, out);
                }
                if let Some(d) = default {
                    top_functions(d, out);
                }
            }
            Stmt::For { init, post, body, .. } => {
                top_functions(init, out);
                top_functions(post, out);
                top_functions(body, out);
            }
            _ => {}
        }
    }
}

/// Whether the runtime object defines every function in `fns`.
pub fn defines<'a>(runtime: &Object, fns: impl IntoIterator<Item = &'a String>) -> bool {
    let mut defs = Vec::new();
    top_functions(&runtime.code, &mut defs);
    fns.into_iter().all(|f| defs.iter().any(|d| &d.name.name == f))
}

/// The Yul object of an outline class holding `fns` (see the module doc).
pub fn object(runtime: &Object, fns: &[String]) -> Result<Object> {
    let mut defs = Vec::new();
    top_functions(&runtime.code, &mut defs);
    let arity: HashMap<&str, (usize, usize)> = defs.iter().map(|f| (f.name.name.as_str(), (f.params.len(), f.returns.len()))).collect();
    let mut text = String::from("switch calldataload(0)\n");
    for (i, f) in fns.iter().enumerate() {
        let Some(&(np, nr)) = arity.get(f.as_str()) else { anyhow::bail!("outlined function `{f}` is not defined in the runtime object") };
        let args: Vec<String> = (0..np).map(|k| format!("calldataload({})", 32 * (k + 1))).collect();
        let call = format!("{f}({})", args.join(", "));
        let bind = if nr == 0 { call } else { format!("let {} := {call}", (0..nr).map(|k| format!("hd_r{k}")).collect::<Vec<_>>().join(", ")) };
        text.push_str(&format!("case {i} {{ {bind} return(0, calldatasize()) }}\n"));
    }
    let site = hd_yul::parse_object(&format!("object \"o\" {{ code {{ {text} }} }}"))?;
    let mut stmts: Vec<Stmt> = defs.into_iter().map(Stmt::Function).collect();
    stmts.extend(site.code.stmts);
    Ok(Object { code: Block { stmts, loc: runtime.code.loc }, ..runtime.clone() })
}

/// Yul call graph of the runtime object: weight of each function's own
/// body and the user functions it calls.
struct Graph {
    weight: HashMap<String, usize>,
    calls: HashMap<String, BTreeSet<String>>,
}

impl Graph {
    fn of(runtime: &Object) -> Graph {
        let mut fns = Vec::new();
        crate::memfwd::collect_functions(&runtime.code, &mut fns);
        let names: BTreeSet<String> = fns.iter().map(|f| f.name.name.clone()).collect();
        let mut weight = HashMap::new();
        let mut calls = HashMap::new();
        for f in fns {
            let mut c = BTreeSet::new();
            weight.insert(f.name.name.clone(), crate::split::weight_of(&f.body, &mut c));
            calls.insert(f.name.name.clone(), c.into_iter().filter(|n| names.contains(n)).collect());
        }
        Graph { weight, calls }
    }

    /// The functions a class compiles, entered from `start`: what they
    /// reach, not entering functions outlined elsewhere (`stubbed` but not
    /// `own`, the class's own outlined functions), which are stubs there.
    fn class_fns(&self, start: &BTreeSet<String>, own: &BTreeSet<String>, stubbed: &BTreeSet<String>) -> BTreeSet<String> {
        let mut done = BTreeSet::new();
        let mut todo: Vec<String> = start.iter().cloned().collect();
        while let Some(n) = todo.pop() {
            if !self.weight.contains_key(&n) || !done.insert(n.clone()) {
                continue;
            }
            if own.contains(&n) || !stubbed.contains(&n) {
                todo.extend(self.calls[&n].iter().cloned());
            }
        }
        done
    }

    fn deps(&self, outline: &[Vec<String>]) -> Vec<BTreeSet<usize>> {
        let stubbed: BTreeSet<String> = outline.iter().flatten().cloned().collect();
        let owner: HashMap<&str, usize> = outline.iter().enumerate().flat_map(|(k, fs)| fs.iter().map(move |f| (f.as_str(), k))).collect();
        outline
            .iter()
            .enumerate()
            .map(|(k, fs)| {
                let own: BTreeSet<String> = fs.iter().cloned().collect();
                self.class_fns(&own, &own, &stubbed).iter().filter_map(|f| owner.get(f.as_str()).copied()).filter(|&j| j != k).collect()
            })
            .collect()
    }

    /// Yul weight of that class: a stub weighs 1.
    fn class(&self, start: &BTreeSet<String>, own: &BTreeSet<String>, stubbed: &BTreeSet<String>) -> usize {
        self.class_fns(start, own, stubbed).iter().map(|n| if stubbed.contains(n) && !own.contains(n) { 1 } else { self.weight[n] }).sum()
    }
}

/// Outline classes for one dispatcher case `sel` of `runtime` whose class
/// is estimated at `load` (Yul weight, crate::split::Shared::load) against
/// `capacity`: functions to outline, grouped by class. Greedy and nested:
/// while a class (the case's part, then each outline class) is over
/// `capacity`, outline one function it reaches, as a new outline class; an
/// outline class's own functions are compiled there, and what it calls in
/// other outline classes is a stub there too. The function is the best
/// fit: the smallest saving that brings the class within capacity (and
/// whose own class fits, if any does), else the largest saving. That
/// outlines few functions, each as far from the hot helpers as it can be:
/// each outlined call pays a LibraryCall and copies memory both ways. At the end, classes are packed together while
/// they fit. None if no choice gets every class within capacity.
pub fn choose(runtime: &Object, sel: U256, load: usize, capacity: usize) -> Option<Vec<Vec<String>>> {
    let g = Graph::of(runtime);
    let d = crate::split::Defs::of(&runtime.code);
    let mut roots = BTreeSet::new();
    let mut found = false;
    crate::split::visit_cases(&runtime.code, &d, &mut |v, body| {
        if v == sel {
            found = true;
            crate::split::weight_of(body, &mut roots);
        }
    });
    if !found {
        return None;
    }
    let roots: BTreeSet<String> = roots.into_iter().filter(|n| g.weight.contains_key(n)).collect();
    let mut stubbed: BTreeSet<String> = BTreeSet::new();
    // The part: its estimate is `load`, of which the Yul weight below is the
    // part this choice can change.
    let part_fixed = load.saturating_sub(g.class(&roots, &BTreeSet::new(), &stubbed));
    // Classes to bring within capacity: the part (None), then each outline class.
    let mut todo: Vec<Option<String>> = vec![None];
    let mut groups: Vec<String> = Vec::new();
    while let Some(c) = todo.pop() {
        let own: BTreeSet<String> = match &c {
            None => BTreeSet::new(),
            Some(x) => [x.clone()].into(),
        };
        let start = match &c {
            None => roots.clone(),
            Some(_) => own.clone(),
        };
        let fixed = if c.is_none() { part_fixed } else { 0 };
        loop {
            let now = fixed + g.class(&start, &own, &stubbed);
            if now <= capacity {
                break;
            }
            // Best fit: the function with the smallest saving that brings
            // the class within capacity, preferring one whose own class
            // fits too; if none is enough, the largest saving.
            let need = now - capacity;
            let mut best: Option<((u8, usize), usize, String)> = None;
            for x in g.class_fns(&start, &own, &stubbed) {
                if stubbed.contains(&x) || own.contains(&x) {
                    continue;
                }
                let mut s = stubbed.clone();
                s.insert(x.clone());
                let saved = now - (fixed + g.class(&start, &own, &s));
                let one: BTreeSet<String> = [x.clone()].into();
                let fits = g.class(&one, &one, &s) <= capacity;
                let rank = match (saved >= need, fits) {
                    (true, true) => (0, saved),
                    (true, false) => (1, saved),
                    (false, _) => (2, usize::MAX - saved),
                };
                if best.as_ref().is_none_or(|(r, _, n)| rank < *r || (rank == *r && x < *n)) {
                    best = Some((rank, saved, x));
                }
            }
            let (_, saved, x) = best?;
            if saved == 0 {
                return None;
            }
            stubbed.insert(x.clone());
            groups.push(x.clone());
            todo.push(Some(x));
        }
    }
    let _ = groups;
    Some(pack_graph(&g, &stubbed, capacity))
}

/// The functions in `fns` grouped into outline classes: heaviest first,
/// each into the class where it adds least while the class stays within
/// `capacity` and the classes' calls stay acyclic (crate::outline::order).
pub fn pack(runtime: &Object, fns: &BTreeSet<String>, capacity: usize) -> Vec<Vec<String>> {
    pack_graph(&Graph::of(runtime), fns, capacity)
}

fn pack_graph(g: &Graph, stubbed: &BTreeSet<String>, capacity: usize) -> Vec<Vec<String>> {
    let mut groups: Vec<String> = stubbed.iter().filter(|f| g.weight.contains_key(*f)).cloned().collect();
    let weight = |fs: &BTreeSet<String>| g.class(fs, fs, stubbed);
    groups.sort_by_key(|x| (std::cmp::Reverse(weight(&[x.clone()].into())), x.clone()));
    let mut classes: Vec<BTreeSet<String>> = Vec::new();
    for x in groups {
        let best = classes
            .iter()
            .enumerate()
            .filter_map(|(i, have)| {
                let mut u = have.clone();
                u.insert(x.clone());
                let w = weight(&u);
                let mut with = classes.clone();
                with[i] = u;
                let with: Vec<Vec<String>> = with.into_iter().map(|c| c.into_iter().collect()).collect();
                (w <= capacity && order(&g.deps(&with)).is_some()).then(|| (w - weight(have), i))
            })
            .min();
        match best {
            Some((_, i)) => {
                classes[i].insert(x);
            }
            None => classes.push([x].into()),
        }
    }
    classes.into_iter().map(|c| c.into_iter().collect()).collect()
}

/// For each outline class (0-based), the outline classes its code calls
/// (through stubs): their class hashes are embedded in it.
pub fn deps(runtime: &Object, outline: &[Vec<String>]) -> Vec<BTreeSet<usize>> {
    Graph::of(runtime).deps(outline)
}

/// An order to compile the outline classes in, each after those it calls;
/// None if their calls form a cycle.
pub fn order(deps: &[BTreeSet<usize>]) -> Option<Vec<usize>> {
    let mut done: Vec<usize> = Vec::new();
    while done.len() < deps.len() {
        let next = (0..deps.len()).find(|k| !done.contains(k) && deps[*k].iter().all(|d| done.contains(d)))?;
        done.push(next);
    }
    Some(done)
}

/// Outlined functions by name: (outline class, 1-based; entry id in it).
pub fn stubs(outline: &[Vec<String>]) -> BTreeMap<String, (usize, usize)> {
    let mut m = BTreeMap::new();
    for (k, fs) in outline.iter().enumerate() {
        for (i, f) in fs.iter().enumerate() {
            m.insert(f.clone(), (k + 1, i));
        }
    }
    m
}

#[cfg(test)]
mod tests {
    use super::*;

    fn obj(code: &str) -> Object {
        hd_yul::parse_object(&format!("object \"t\" {{ code {{ {code} }} }}")).unwrap()
    }

    #[test]
    fn chooses_the_heavy_callee_and_builds_its_object() {
        let heavy = (0..40).map(|i| format!("sstore({i}, add(a, {i}))")).collect::<Vec<_>>().join(" ");
        let o = obj(&format!(
            "function big(a) -> r {{ {heavy} r := a }} function small(a) -> r {{ r := add(a, 1) }} \
             switch shr(224, calldataload(0)) case 0x11 {{ sstore(0, big(small(calldataload(4)))) }} default {{ revert(0, 0) }}"
        ));
        let load = 400;
        let got = choose(&o, U256::from(0x11), load, 300).unwrap();
        assert_eq!(got, vec![vec!["big".to_string()]]);
        let oo = object(&o, &got[0]).unwrap();
        // A saved plan applies only to Yul that has its functions.
        assert!(defines(&o, &got[0]));
        assert!(!defines(&o, &["big".to_string(), "gone".to_string()]));
        let text = format!("{:?}", oo.code);
        assert!(text.contains("\"big\""));
        // The original dispatcher (on shr(224, ..)) is gone.
        assert!(!text.contains("\"shr\""));
        assert!(choose(&o, U256::from(0x99), load, 300).is_none());
        // The caller's `big` is a stub; the outline class runs the real one.
        let caller = crate::lower::lower_object_with(&o, &stubs(&got), &[]).unwrap();
        assert!(caller.contains("pub fn f_big(ref ctx: Ctx, v_a: u256) -> u256 {"));
        assert!(caller.contains("rt::outline::call(ref ctx, super::outline_class(1), 0, array![v_a].span())"));
        assert!(!caller.contains("sstore(39"));
        let callee = crate::lower::lower_object_with(&oo, &BTreeMap::new(), &got[0]).unwrap();
        assert!(callee.contains("fn __hd_outlined_0(ref ctx: Ctx, args: Span<u256>)"));
        assert!(callee.contains("let r0 = f_big(ref ctx, rt::outline::at(args, 0));"));
        assert!(callee.contains("pub fn outlined(ref ctx: Ctx, id: felt252, args: Span<u256>)"));
    }
}
