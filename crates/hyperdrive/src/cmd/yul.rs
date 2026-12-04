//! `hyperdrive yul`: show the Yul that hyperdrive compiles from.

use std::io::IsTerminal;
use std::path::Path;

use anyhow::Result;
use owo_colors::OwoColorize;

use crate::project::{self, Options};

pub fn run(path: &Path, opts: &Options, raw: bool) -> Result<()> {
    let unit = project::load(path, opts)?;
    let text = if raw { unit.yul_text.clone() } else { hd_yul::print_object(&unit.yul) };
    if std::io::stdout().is_terminal() {
        print!("{}", highlight(&text));
    } else {
        print!("{text}");
    }
    Ok(())
}

const KEYWORDS: &[&str] =
    &["object", "code", "data", "function", "let", "if", "switch", "case", "default", "for", "break", "continue", "leave"];

/// Minimal token-level highlighting: keywords, builtins, literals, comments.
fn highlight(text: &str) -> String {
    let mut out = String::with_capacity(text.len() * 2);
    for line in text.lines() {
        if let Some(pos) = line.find("///").or_else(|| line.find("/**")) {
            out.push_str(&highlight_code(&line[..pos]));
            out.push_str(&(&line[pos..]).dimmed().to_string());
        } else {
            out.push_str(&highlight_code(line));
        }
        out.push('\n');
    }
    out
}

fn highlight_code(line: &str) -> String {
    let mut out = String::new();
    let mut word = String::new();
    let flush = |word: &mut String, out: &mut String, next: Option<char>| {
        if word.is_empty() {
            return;
        }
        let w = std::mem::take(word);
        let styled = if KEYWORDS.contains(&w.as_str()) {
            w.magenta().bold().to_string()
        } else if w.starts_with(|c: char| c.is_ascii_digit()) || w == "true" || w == "false" {
            w.yellow().to_string()
        } else if next == Some('(') && hd_yul::builtins::is_builtin(&w) {
            w.cyan().to_string()
        } else {
            w
        };
        out.push_str(&styled);
    };
    let mut chars = line.chars().peekable();
    let mut in_str = false;
    while let Some(c) = chars.next() {
        if in_str {
            word.push(c);
            if c == '"' {
                out.push_str(&std::mem::take(&mut word).green().to_string());
                in_str = false;
            }
        } else if c == '"' {
            flush(&mut word, &mut out, None);
            in_str = true;
            word.push(c);
        } else if c.is_ascii_alphanumeric() || c == '_' || c == '.' || c == '$' {
            word.push(c);
        } else {
            flush(&mut word, &mut out, Some(c));
            out.push(c);
        }
    }
    flush(&mut word, &mut out, chars.peek().copied());
    out
}
