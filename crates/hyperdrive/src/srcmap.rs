//! Point a revert at the Solidity that caused it.
//!
//! The lowering carries solc's `@src` annotations into the generated Cairo
//! as `// @src <source>:<start>:<end>` comments (comments only, so the
//! compiled classes are unchanged). The Cairo compiler's debug info maps
//! each Sierra statement to Cairo lines, and a traced re-run of a failed
//! call (hd_cairo::Chain::trace_call) gives the statements it stopped at.
//! Here a Cairo line becomes the nearest `// @src` comment above it in the
//! same function, and that becomes a Solidity file, line and column.

use std::collections::HashMap;

use owo_colors::{OwoColorize, Stream::Stdout};

use crate::pipeline::Built;

/// A Solidity range: (source id, byte start, byte end).
type Src = (u32, usize, usize);

pub struct SrcMap<'a> {
    files: HashMap<&'a str, Vec<&'a str>>,
    sources: &'a std::collections::BTreeMap<u32, (String, String)>,
}

impl<'a> SrcMap<'a> {
    pub fn new(b: &'a Built) -> Self {
        let files = b.project.files.iter().map(|(p, t)| (p.as_str(), t.lines().collect())).collect();
        SrcMap { files, sources: &b.unit.sources }
    }

    fn line(&self, file: &str, line: u32) -> Option<&'a str> {
        self.files.get(file)?.get(line as usize).copied()
    }

    /// Is this Cairo line a lowered Yul `revert` or `invalid`?
    fn is_halt(&self, file: &str, line: u32) -> bool {
        // The lowering halts with `rt::ctx::revert(..)` and `rt::ctx::invalid()`
        // (crate::halts in hd-lower); older lowerings returned `Err(..)`.
        self.line(file, line).is_some_and(|l| {
            l.contains("rt::ctx::revert(") || l.contains("rt::ctx::invalid()") || l.contains("halt_revert(") || l.contains("Err(Halt::Invalid)")
        })
    }

    /// No function starts between lines `a` and `b` (inclusive of `b`).
    fn same_function(&self, file: &str, a: u32, b: u32) -> bool {
        let Some(lines) = self.files.get(file) else { return false };
        lines.iter().take(b as usize + 1).skip(a as usize + 1).all(|l| {
            let t = l.trim_start();
            !(t.starts_with("pub fn ") || t.starts_with("fn ") || t.starts_with("pub mod ") || t.starts_with("mod "))
        })
    }

    /// The first `revert`/`invalid` line after `line` in the same function.
    fn next_halt(&self, file: &str, line: u32) -> Option<u32> {
        let lines = self.files.get(file)?;
        for (i, l) in lines.iter().enumerate().skip(line as usize + 1) {
            if self.is_halt(file, i as u32) {
                return Some(i as u32);
            }
            let t = l.trim_start();
            if t.starts_with("pub fn ") || t.starts_with("fn ") || t.starts_with("pub mod ") || t.starts_with("mod ") {
                return None;
            }
        }
        None
    }

    /// The source frames (outermost first) where a traced call stopped.
    ///
    /// After a revert or panic the call unwinds (each frame returns its
    /// `Err` with `?`), so the trace ends in a
    /// descent through shallower and shallower frames: where it stopped is
    /// where that final descent starts. Then:
    /// - the Cairo compiler merges identical tails of blocks (two
    ///   `revert(0, 0x24)` after different `mstore`s share code), so a
    ///   statement on a `revert` line may carry another revert's line; the
    ///   last statement before it in the same function does not, and the
    ///   revert that ran is the first one after it in the source.
    pub fn stop_frames(&self, t: &hd_cairo::Traced, revert: bool) -> Option<Vec<(String, u32)>> {
        let inner = |fr: &Vec<(String, u32)>| fr.last().cloned();
        let code = |fr: &Vec<(String, u32)>| inner(fr).is_some_and(|(f, l)| self.src_at(&f, l).is_some());
        let tail: Vec<&(usize, Vec<(String, u32)>)> = t.tail.iter().filter(|(_, fr)| code(fr)).collect();
        if tail.is_empty() {
            return None;
        }
        // Walk back through the unwinding: each step back is a deeper
        // frame that returned its `Err`, an inlined callee, or a step that
        // moved up the source (propagating an `Err` out of nested blocks);
        // a step down the source is ordinary execution.
        let unwinding = |pf: &Vec<(String, u32)>, cf: &Vec<(String, u32)>| match pf.iter().zip(cf.iter()).position(|(a, b)| a != b) {
            None => true,
            Some(k) => pf[k].0 == cf[k].0 && pf[k].1 > cf[k].1,
        };
        let mut s = tail.len() - 1;
        while s > 0 {
            let ((pd, pf), (cd, cf)) = (tail[s - 1], tail[s]);
            if pd > cd || (pd == cd && unwinding(pf, cf)) {
                s -= 1;
            } else {
                break;
            }
        }
        // The deepest point of the final run of non-increasing depth: where
        // the unwinding started if it passed through other statements.
        // Its last statement: a function lowered without `Result`
        // (crate::halts in hd-lower) panics where it halts, so the run ends
        // at the halt rather than at an `Err` propagation.
        let mut deep = (1..tail.len()).rev().find(|&i| tail[i].0 > tail[i - 1].0).unwrap_or(0);
        while deep + 1 < tail.len() && tail[deep + 1].0 == tail[deep].0 {
            deep += 1;
        }
        let strict = self.resolve(&tail, s, revert);
        // Prefer a candidate that reaches the contract's own code.
        let own = |fr: &Option<Vec<(String, u32)>>| fr.as_ref().is_some_and(|f| self.srcs(f).iter().any(|x| !self.is_contract_level(*x)));
        if own(&strict) {
            return strict;
        }
        let deep = self.resolve(&tail, deep, revert);
        if own(&deep) { deep } else { strict }
    }

    /// The frames of the statement the call stopped at, given that the
    /// unwinding starts at `tail[s]` (see [`Self::stop_frames`]).
    fn resolve(&self, tail: &[&(usize, Vec<(String, u32)>)], s: usize, revert: bool) -> Option<Vec<(String, u32)>> {
        let halt = |fr: &Vec<(String, u32)>| fr.last().is_some_and(|(f, l)| self.is_halt(f, *l));
        let depth = tail[s].0;
        let mut run: Vec<&Vec<(String, u32)>> = tail[..=s].iter().rev().take_while(|(d, _)| *d == depth).map(|(_, fr)| fr).collect();
        run.reverse();
        let last = *run.last()?;
        let same_fn = |fr: &Vec<(String, u32)>| {
            fr.len() == last.len()
                && fr[..fr.len() - 1] == last[..last.len() - 1]
                && match (fr.last(), last.last()) {
                    (Some((f1, l1)), Some((f2, l2))) => f1 == f2 && self.same_function(f1, *l1.min(l2), *l1.max(l2)),
                    _ => false,
                }
        };
        let mut at = if revert && halt(last) {
            match run.iter().rev().skip(1).find(|fr| !halt(fr) && same_fn(fr)) {
                Some(fr) => (*fr).clone(),
                None => return Some(last.clone()),
            }
        } else {
            last.clone()
        };
        if revert
            && let Some((f, l)) = at.pop()
        {
            let l = if self.is_halt(&f, l) { l } else { self.next_halt(&f, l).unwrap_or(l) };
            at.push((f, l));
        }
        Some(at)
    }

    /// The `@src` in force at a Cairo line: the nearest comment above it.
    fn src_at(&self, file: &str, line: u32) -> Option<Src> {
        self.src_on_path(file, line, |_| true)
    }

    /// The nearest `@src` comment above `line` that `want` accepts, on the
    /// path control took to reach it: statements before it in its block
    /// and in each enclosing block, skipping nested blocks and the other
    /// branches of an `if`/`else if` chain, and not leaving the function.
    fn src_on_path(&self, file: &str, line: u32, want: impl Fn(Src) -> bool) -> Option<Src> {
        let lines = self.files.get(file)?;
        // > 0 while walking (upwards) through a block not on the path.
        let mut skip = 0usize;
        for l in lines.get(..=line as usize)?.iter().rev() {
            let t = l.trim();
            if let Some(rest) = t.strip_prefix("// @src ") {
                if skip > 0 {
                    continue;
                }
                let mut it = rest.split(':').map(|x| x.trim().parse::<i64>().ok());
                if let (Some(Some(s)), Some(Some(a)), Some(Some(b))) = (it.next(), it.next(), it.next())
                    && s >= 0
                    && a >= 0
                    && b >= a
                    && want((s as u32, a as usize, b as usize))
                {
                    return Some((s as u32, a as usize, b as usize));
                }
                continue;
            }
            if t.starts_with("pub fn ") || t.starts_with("fn ") || t.starts_with("pub mod ") || t.starts_with("mod ") {
                return None;
            }
            // Upwards, a `{` leaves a block and a `}` enters one; in
            // `} else {` the `{` (our branch) comes first.
            for c in t.chars().rev() {
                match c {
                    '{' => skip = skip.saturating_sub(1),
                    '}' => skip += 1,
                    _ => {}
                }
            }
        }
        None
    }

    /// Solidity ranges of `frames` (outermost first), without repeats.
    fn srcs(&self, frames: &[(String, u32)]) -> Vec<Src> {
        let mut out: Vec<Src> = Vec::new();
        for (f, l) in frames {
            if let Some(s) = self.src_at(f, *l)
                && self.sources.get(&s.0).is_some_and(|(_, text)| s.2 <= text.len())
                && out.last() != Some(&s)
            {
                out.push(s);
            }
        }
        out
    }

    /// `file:line:col`, the source line and a caret under the range.
    fn render_one(&self, s: Src, label: &str) -> Vec<String> {
        let Some((name, text)) = self.sources.get(&s.0) else { return Vec::new() };
        let before = &text[..s.1];
        let line_no = before.matches('\n').count() + 1;
        let line_start = before.rfind('\n').map_or(0, |i| i + 1);
        let line_end = text[s.1..].find('\n').map_or(text.len(), |i| s.1 + i);
        let src_line = &text[line_start..line_end];
        let col = text[line_start..s.1].chars().count();
        let width = text[s.1..s.2.min(line_end)].chars().count().max(1);
        let gutter = " ".repeat(line_no.to_string().len());
        let arrow = "-->".if_supports_color(Stdout, |t| t.blue().bold().to_string()).to_string();
        let bar = "|".if_supports_color(Stdout, |t| t.blue().bold().to_string()).to_string();
        let num = line_no.to_string().if_supports_color(Stdout, |t| t.blue().bold().to_string()).to_string();
        let caret = format!("{}{}", " ".repeat(col), "^".repeat(width));
        let caret = format!("{caret} {label}").if_supports_color(Stdout, |t| t.red().bold().to_string()).to_string();
        // Tabs would misalign the caret.
        let src_line = src_line.replace('\t', " ");
        vec![
            format!("{gutter}{arrow} {name}:{line_no}:{}", col + 1),
            format!("{gutter} {bar}"),
            format!("{num} {bar} {src_line}"),
            format!("{gutter} {bar} {caret}"),
        ]
    }

    /// solc attributes the checks it generates (ABI decoding, callvalue,
    /// checked arithmetic) to the whole contract (`contract C { ... }`).
    fn is_contract_level(&self, s: Src) -> bool {
        self.sources.get(&s.0).is_some_and(|(_, text)| {
            let t = &text[s.1..s.2];
            ["contract ", "abstract contract ", "library ", "interface "].iter().any(|k| t.starts_with(k))
        })
    }

    /// Lines for a call that reverted (`revert`) or failed, from its trace.
    pub fn describe(&self, t: &hd_cairo::Traced, revert: bool) -> Vec<String> {
        let Some(frames) = self.stop_frames(t, revert) else { return Vec::new() };
        let srcs = self.srcs(&frames);
        if std::env::var_os("HD_DEBUG_TRACE").is_some() {
            for (d, fr) in t.tail.iter().rev().take(40).rev() {
                eprintln!("  depth {d} {fr:?} -> {:?}", self.srcs(fr));
            }
            eprintln!("stop frames {frames:?} -> {srcs:?}");
        }
        let Some(&inner) = srcs.last() else { return Vec::new() };
        let label = if revert { "reverted here" } else { "failed here" };
        // The innermost frame in the contract's own code: a helper solc
        // generated (`panic_error_0x11`, `revert_error_...`) is attributed
        // to the whole contract, its call site is not.
        if let Some(i) = srcs.iter().rposition(|s| !self.is_contract_level(*s)) {
            return self.render(&srcs[..=i], srcs[i], label);
        }
        // A generated check (e.g. the overflow check of `x += y`): the
        // nearest statement of the contract's own code on the path to it.
        let recent = frames.iter().rev().find_map(|(f, l)| self.src_on_path(f, *l, |s| !self.is_contract_level(s)));
        match recent {
            Some(s) => self.render(&srcs, s, &format!("{} in a check solc generated after this", if revert { "reverted" } else { "failed" })),
            None => self.render(&srcs, inner, &format!("{label}, in code solc generated (ABI decoding, value or overflow checks)")),
        }
    }

    /// The innermost Solidity location with its source line, then up to
    /// two callers.
    fn render(&self, srcs: &[Src], inner: Src, label: &str) -> Vec<String> {
        let mut out = self.render_one(inner, label);
        for s in srcs.iter().rev().skip(1).filter(|s| !self.is_contract_level(**s)).take(2) {
            let Some((name, text)) = self.sources.get(&s.0) else { continue };
            let line_no = text[..s.1].matches('\n').count() + 1;
            let line_start = text[..s.1].rfind('\n').map_or(0, |i| i + 1);
            let col = text[line_start..s.1].chars().count() + 1;
            // The whole source line: the range is often just an argument.
            let line_end = text[s.1..].find('\n').map_or(text.len(), |i| s.1 + i);
            let snippet: String = text[line_start..line_end].chars().take(80).collect();
            out.push(format!("  called from {name}:{line_no}:{col}  {}", snippet.trim().if_supports_color(Stdout, |t| t.dimmed())));
        }
        out
    }
}
