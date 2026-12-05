//! Consistent terminal styling for every hyperdrive command.

use std::sync::atomic::{AtomicBool, Ordering};

use owo_colors::{OwoColorize, Stream::Stderr};

static QUIET: AtomicBool = AtomicBool::new(false);

/// Suppress progress lines (`step`), e.g. while `hyperdrive test` runs many builds.
pub fn set_quiet(q: bool) {
    QUIET.store(q, Ordering::Relaxed);
}

pub fn is_quiet() -> bool {
    QUIET.load(Ordering::Relaxed)
}

pub fn header(title: &str) {
    eprintln!("{}", title.if_supports_color(Stderr, |t| t.bold()));
}

/// `  label  value  detail` rows with an aligned label column.
pub fn row(label: &str, value: &str, detail: &str) {
    if QUIET.load(Ordering::Relaxed) {
        return;
    }
    eprintln!(
        "  {:<10} {:<10} {}",
        label.if_supports_color(Stderr, |t| t.cyan()),
        value,
        detail.if_supports_color(Stderr, |t| t.dimmed())
    );
}

pub fn ok(msg: &str) {
    eprintln!("{} {msg}", "ok".if_supports_color(Stderr, |t| t.green()));
}

pub fn step(verb: &str, msg: &str) {
    if QUIET.load(Ordering::Relaxed) {
        return;
    }
    eprintln!("{:>12} {msg}", verb.if_supports_color(Stderr, |t| t.green().bold().to_string()));
}

pub fn error(msg: &str) {
    eprintln!("{} {msg}", "error:".if_supports_color(Stderr, |t| t.red().bold().to_string()));
}

pub fn hint(msg: &str) {
    if QUIET.load(Ordering::Relaxed) {
        return;
    }
    eprintln!("  {} {msg}", "hint:".if_supports_color(Stderr, |t| t.blue().bold().to_string()));
}

pub fn tilde(path: &std::path::Path) -> String {
    let s = path.display().to_string();
    match dirs_home() {
        Some(home) if s.starts_with(&home) => format!("~{}", &s[home.len()..]),
        _ => s,
    }
}

fn dirs_home() -> Option<String> {
    std::env::var("HOME").ok()
}

/// A blank line on stderr, unless quiet.
pub fn blank() {
    if !QUIET.load(Ordering::Relaxed) {
        eprintln!();
    }
}
