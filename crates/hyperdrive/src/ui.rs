//! Consistent terminal styling for every hyperdrive command.

use owo_colors::{OwoColorize, Stream::Stderr};

pub fn header(title: &str) {
    eprintln!("{}", title.if_supports_color(Stderr, |t| t.bold()));
}

/// `  label  value  detail` rows with an aligned label column.
pub fn row(label: &str, value: &str, detail: &str) {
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
    eprintln!("{:>12} {msg}", verb.if_supports_color(Stderr, |t| t.green().bold().to_string()));
}

pub fn warn(msg: &str) {
    eprintln!("{} {msg}", "warning:".if_supports_color(Stderr, |t| t.yellow().bold().to_string()));
}

pub fn hint(msg: &str) {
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
