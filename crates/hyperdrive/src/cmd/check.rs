//! `hyperdrive check`: the environment report.

use std::collections::BTreeMap;
use std::path::Path;

use anyhow::Result;
use ariadne::{Color, Config as AConfig, IndexType, Label, Report as AReport, ReportKind, sources};
use hd_check::{Finding, Report, Tier};
use owo_colors::{OwoColorize, Stream::Stderr, Stream::Stdout};

use crate::project::{self, Options, Unit};
use crate::ui;

pub fn run(path: &Path, opts: &Options, verbose: bool, json: bool) -> Result<bool> {
    let unit = project::load(path, opts)?;
    let report = hd_check::check(&unit.yul, &unit.config);
    if json {
        println!("{}", serde_json::to_string_pretty(&to_json(&unit, &report))?);
        return Ok(report.is_clean());
    }
    render(&unit, &report, verbose);
    Ok(report.is_clean())
}

/// Print the full report. Shared with `build`, which refuses unclean reports.
pub fn render(unit: &Unit, report: &Report, verbose: bool) {
    // One diagnostic per code, with a label at every location.
    let mut groups: Vec<(&str, Vec<&Finding>)> = Vec::new();
    for f in &report.findings {
        let loud = match f.code.tier {
            Tier::Blocked | Tier::Info => true,
            Tier::Divergent => f.acknowledged.is_none(),
            _ => verbose,
        };
        if !loud {
            continue;
        }
        match groups.iter_mut().find(|(c, _)| *c == f.code.code) {
            Some((_, v)) => v.push(f),
            None => groups.push((f.code.code, vec![f])),
        }
    }
    for (_, fs) in &groups {
        diagnostic(unit, fs);
    }
    if !verbose {
        compact(unit, report);
    }
    summary(unit, report);
}

pub(crate) fn location(unit: &Unit, f: &Finding) -> String {
    match f.src() {
        Some(s) => match unit.sources.get(&s.source) {
            Some((name, text)) => {
                let (line, col) = line_col(text, s.start as usize);
                format!("{name}:{line}:{col}")
            }
            None => "?".into(),
        },
        None => format!("generated code{}", f.function.as_deref().map(|n| format!(" in `{n}`")).unwrap_or_default()),
    }
}

pub(crate) fn line_col(text: &str, offset: usize) -> (usize, usize) {
    let before = &text[..offset.min(text.len())];
    (before.matches('\n').count() + 1, before.len() - before.rfind('\n').map_or(0, |n| n + 1) + 1)
}

pub(crate) fn diagnostic(unit: &Unit, fs: &[&Finding]) {
    let f = fs[0];
    let (kind, color) = match f.code.tier {
        Tier::Blocked => (ReportKind::Error, Color::Red),
        Tier::Divergent => (ReportKind::Warning, Color::Yellow),
        _ => (ReportKind::Custom("note", Color::Cyan), Color::Cyan),
    };
    let colored = crate::ui::stderr_colors();
    let located: Vec<_> = fs
        .iter()
        .filter_map(|f| f.src().and_then(|s| unit.sources.get(&s.source).map(|(name, _)| (s, name.clone()))))
        .collect();
    let Some((first, first_name)) = located.first().cloned() else {
        // No Solidity location: compiler-generated code.
        eprintln!(
            "{}[{}]: {}\n  in {}{}\n  help: {}\n",
            kind_word(f.code.tier),
            f.code.code,
            f.code.title,
            location(unit, f),
            f.detail.as_deref().map(|d| format!(": {d}")).unwrap_or_default(),
            f.code.help
        );
        return;
    };
    let span = |s: hd_yul::SrcRange| s.start as usize..(s.end as usize).max(s.start as usize + 1);
    let mut r = AReport::build(kind, (first_name.clone(), span(first)))
        .with_config(AConfig::default().with_index_type(IndexType::Byte).with_color(colored))
        .with_code(f.code.code)
        .with_message(f.code.title);
    for (s, name) in &located {
        r = r.with_label(Label::new((name.clone(), span(*s))).with_message(label_for(f)).with_color(color));
    }
    if !f.code.help.is_empty() {
        r = r.with_help(f.code.help);
    }
    r = r.with_note(format!("details: hyperdrive explain {}", f.code.code));
    let files: Vec<_> = unit.sources.values().map(|(n, t)| (n.clone(), t.clone())).collect();
    let _ = r.finish().eprint(sources(files));
}

fn kind_word(t: Tier) -> &'static str {
    match t {
        Tier::Blocked => "error",
        Tier::Divergent => "warning",
        _ => "note",
    }
}

fn label_for(f: &Finding) -> String {
    if let Some(d) = &f.detail {
        return d.clone();
    }
    match f.code.tier {
        Tier::Info => "note".into(),
        Tier::Blocked => "cannot be preserved on Starknet".into(),
        Tier::Divergent => "behaves differently on Starknet".into(),
        Tier::Mapped => "mapped".into(),
        Tier::Exact => "exact".into(),
    }
}

/// One line per code for mapped and acknowledged findings.
fn compact(unit: &Unit, report: &Report) {
    let mut groups: BTreeMap<(&str, bool), Vec<&Finding>> = BTreeMap::new();
    for f in &report.findings {
        let quiet = f.code.tier == Tier::Mapped || f.acknowledged.is_some();
        if quiet {
            groups.entry((f.code.code, f.acknowledged.is_some())).or_default().push(f);
        }
    }
    for (title, acked) in [("mapped (assumptions listed in the certificate)", false), ("acknowledged", true)] {
        let rows: Vec<_> = groups.iter().filter(|((_, a), _)| *a == acked).collect();
        if rows.is_empty() {
            continue;
        }
        eprintln!("{}", title.if_supports_color(Stderr, |t| t.bold()));
        for ((code, _), fs) in rows {
            let f = fs[0];
            let extra = if acked {
                format!("\"{}\"", f.acknowledged.as_deref().unwrap_or(""))
            } else {
                let links: std::collections::BTreeSet<_> = fs.iter().filter_map(|f| f.link.as_deref()).collect();
                let l = links.into_iter().collect::<Vec<_>>().join(", ");
                if l.is_empty() { location(unit, f) } else { format!("{}  (link {l})", location(unit, f)) }
            };
            eprintln!(
                "  {}  {:<58} {:>3}x  {}",
                code.if_supports_color(Stderr, |t| t.cyan()),
                f.code.title,
                fs.len(),
                extra.if_supports_color(Stderr, |t| t.dimmed())
            );
        }
        eprintln!();
    }
}

fn summary(unit: &Unit, report: &Report) {
    let divergent = report.count(Tier::Divergent);
    let acked = report.findings.iter().filter(|f| f.acknowledged.is_some()).count();
    let blocked = report.count(Tier::Blocked);
    eprintln!(
        "{}: {} exact operations, {} mapped, {} divergent{}, {} blocked",
        unit.contract.name.if_supports_color(Stderr, |t| t.bold()),
        report.exact_ops,
        report.count(Tier::Mapped),
        divergent,
        if acked > 0 { format!(" ({acked} acknowledged)") } else { String::new() },
        blocked
    );
    let open_div = divergent - acked;
    if blocked > 0 {
        eprintln!("{} {blocked} construct(s) cannot be preserved; change the source", "error:".if_supports_color(Stderr, |t| t.red().bold().to_string()));
    }
    if open_div > 0 {
        eprintln!("{} {open_div} divergence(s) need a decision", "error:".if_supports_color(Stderr, |t| t.red().bold().to_string()));
        let file = unit.config_path.as_ref().map(|p| ui::tilde(p)).unwrap_or_else(|| "hyperdrive.toml".into());
        ui::hint(&format!("accept with `[acknowledge] HD0xxx = \"why\"` in {file}"));
    }
    if blocked == 0 && open_div == 0 {
        ui::ok("ready to build");
    }
}

fn to_json(unit: &Unit, report: &Report) -> serde_json::Value {
    serde_json::json!({
        "contract": unit.contract.name,
        "exact_ops": report.exact_ops,
        "clean": report.is_clean(),
        "findings": report.findings.iter().map(|f| serde_json::json!({
            "code": f.code.code,
            "tier": f.code.tier,
            "title": f.code.title,
            "help": f.code.help,
            "location": location(unit, f),
            "acknowledged": f.acknowledged,
            "detail": f.detail,
            "literal": f.literal.map(|v| format!("{v:#x}")),
            "link": f.link,
        })).collect::<Vec<_>>(),
    })
}

/// `hyperdrive explain CODE`
pub fn explain(code: Option<&str>) -> Result<()> {
    let Some(code) = code else {
        for c in hd_check::codes::ALL {
            eprintln!("  {}  {:<9}  {}", c.code.if_supports_color(Stderr, |t| t.cyan()), c.tier.as_str(), c.title);
        }
        return Ok(());
    };
    let c = hd_check::codes::lookup(code).ok_or_else(|| anyhow::anyhow!("unknown code `{code}`; run `hyperdrive explain` for the list"))?;
    println!("{} ({}): {}\n", c.code.if_supports_color(Stdout, |t| t.bold()), c.tier.as_str(), c.title);
    println!("{}\n", textwrap(c.explain, 80));
    if !c.help.is_empty() {
        println!("{} {}", "what to do:".if_supports_color(Stdout, |t| t.bold()), c.help);
    }
    Ok(())
}

/// Every diagnostic code as a Markdown reference (the README's diagnostics section).
pub fn explain_markdown() -> Result<()> {
    println!("| Code | Tier | Meaning | What to do |");
    println!("|---|---|---|---|");
    for c in hd_check::codes::ALL {
        let cell = |s: &str| s.replace('|', "\\|");
        println!("| {} | {} | {} | {} |", c.code, c.tier.as_str(), cell(c.title), cell(c.help));
    }
    Ok(())
}

/// Wrap at `width` columns; a blank line (`\n\n`) separates paragraphs.
fn textwrap(s: &str, width: usize) -> String {
    s.split("\n\n").map(|p| wrap_paragraph(p, width)).collect::<Vec<_>>().join("\n\n")
}

fn wrap_paragraph(s: &str, width: usize) -> String {
    let mut out = String::new();
    let mut line = 0;
    for w in s.split_whitespace() {
        if line + w.len() + 1 > width && line > 0 {
            out.push('\n');
            line = 0;
        } else if line > 0 {
            out.push(' ');
            line += 1;
        }
        out.push_str(w);
        line += w.len();
    }
    out
}
