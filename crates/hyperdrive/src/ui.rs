//! Consistent terminal styling for every hyperdrive command.

use std::sync::atomic::{AtomicBool, Ordering};

use owo_colors::{OwoColorize, Stream::Stderr};

static QUIET: AtomicBool = AtomicBool::new(false);

thread_local! {
    /// Lines `out` collects instead of printing (see `capture`).
    static CAPTURE: std::cell::RefCell<Option<String>> = const { std::cell::RefCell::new(None) };
}

/// A result line on stdout, or into this thread's capture buffer while
/// `capture` runs (parallel `hyperdrive test` prints each scenario whole).
pub fn out(line: &str) {
    let captured = CAPTURE.with(|c| match c.borrow_mut().as_mut() {
        Some(buf) => {
            buf.push_str(line);
            buf.push('\n');
            true
        }
        None => false,
    });
    if !captured {
        println!("{line}");
    }
}

/// Run `f`, collecting what it prints through `out` on this thread.
pub fn capture<T>(f: impl FnOnce() -> T) -> (T, String) {
    CAPTURE.with(|c| *c.borrow_mut() = Some(String::new()));
    let r = f();
    let text = CAPTURE.with(|c| c.borrow_mut().take()).unwrap_or_default();
    (r, text)
}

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

/// A spinner line for a long phase (`    Building Cairo ... 12s`), shown on a
/// terminal only and cleared when dropped; the caller prints the result
/// line with `step` afterwards.
pub struct Spinner(Option<indicatif::ProgressBar>);

pub fn spinner(verb: &str, msg: &str) -> Spinner {
    use std::io::IsTerminal;
    if QUIET.load(Ordering::Relaxed) || !std::io::stderr().is_terminal() {
        return Spinner(None);
    }
    let verb = format!("{verb:>12}");
    let verb = verb.if_supports_color(Stderr, |t| t.cyan().bold().to_string()).to_string();
    let style = indicatif::ProgressStyle::with_template(&format!("{verb} {{msg}} {{spinner}} {{elapsed}}"))
        .unwrap_or_else(|_| indicatif::ProgressStyle::default_spinner())
        .tick_chars("-\\|/ ");
    let b = indicatif::ProgressBar::new_spinner().with_style(style).with_message(msg.to_string());
    b.enable_steady_tick(std::time::Duration::from_millis(120));
    Spinner(Some(b))
}

impl Drop for Spinner {
    fn drop(&mut self) {
        if let Some(b) = self.0.take() {
            b.finish_and_clear();
        }
    }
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

/// Will styled text on stdout show colors? (A terminal, no NO_COLOR, no `--color never`.)
pub fn stdout_colors() -> bool {
    "x".if_supports_color(owo_colors::Stream::Stdout, |t| t.red()).to_string() != "x"
}

/// Will styled text on stderr show colors?
pub fn stderr_colors() -> bool {
    "x".if_supports_color(Stderr, |t| t.red()).to_string() != "x"
}

/// A blank line on stderr, unless quiet.
pub fn blank() {
    if !QUIET.load(Ordering::Relaxed) {
        eprintln!();
    }
}
