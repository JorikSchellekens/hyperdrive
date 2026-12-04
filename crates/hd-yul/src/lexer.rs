//! Yul lexer. Also interprets solc's `@src` / `@use-src` debug comments.

use crate::ast::SrcRange;
use crate::error::{Error, Result};

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Tok {
    Ident(String),
    Number(String),
    /// String literal contents with escapes resolved.
    Str(Vec<u8>),
    /// `hex"..."` contents decoded.
    Hex(Vec<u8>),
    LBrace,
    RBrace,
    LParen,
    RParen,
    Comma,
    Assign,
    Arrow,
    Colon,
    Eof,
}

#[derive(Debug, Clone)]
pub struct Token {
    pub tok: Tok,
    pub start: u32,
    pub end: u32,
    /// Source text of the token (for literals, as written).
    pub text: String,
    /// Active `@src` range when this token was read.
    pub src: Option<SrcRange>,
}

pub struct Lexed {
    pub tokens: Vec<Token>,
    pub use_src: Vec<(u32, String)>,
}

pub fn lex(input: &str) -> Result<Lexed> {
    let bytes = input.as_bytes();
    let mut i = 0usize;
    let mut tokens = Vec::new();
    let mut src: Option<SrcRange> = None;
    let mut use_src = Vec::new();

    while i < bytes.len() {
        let c = bytes[i];
        if c.is_ascii_whitespace() {
            i += 1;
            continue;
        }
        // Comments, which may carry debug info.
        if c == b'/' && bytes.get(i + 1) == Some(&b'/') {
            let end = input[i..].find('\n').map_or(bytes.len(), |n| i + n);
            read_debug(&input[i..end], &mut src, &mut use_src);
            i = end;
            continue;
        }
        if c == b'/' && bytes.get(i + 1) == Some(&b'*') {
            let end = input[i + 2..]
                .find("*/")
                .map(|n| i + 2 + n + 2)
                .ok_or_else(|| Error::at(i, "unterminated block comment"))?;
            read_debug(&input[i..end], &mut src, &mut use_src);
            i = end;
            continue;
        }

        let start = i;
        let tok = match c {
            b'{' => {
                i += 1;
                Tok::LBrace
            }
            b'}' => {
                i += 1;
                Tok::RBrace
            }
            b'(' => {
                i += 1;
                Tok::LParen
            }
            b')' => {
                i += 1;
                Tok::RParen
            }
            b',' => {
                i += 1;
                Tok::Comma
            }
            b':' if bytes.get(i + 1) == Some(&b'=') => {
                i += 2;
                Tok::Assign
            }
            b':' => {
                i += 1;
                Tok::Colon
            }
            b'-' if bytes.get(i + 1) == Some(&b'>') => {
                i += 2;
                Tok::Arrow
            }
            b'"' | b'\'' => {
                let (s, n) = string_lit(input, i)?;
                i = n;
                Tok::Str(s)
            }
            b'0'..=b'9' => {
                while i < bytes.len() && (bytes[i].is_ascii_alphanumeric()) {
                    i += 1;
                }
                Tok::Number(input[start..i].to_string())
            }
            c if is_ident_start(c) => {
                while i < bytes.len() && is_ident_part(bytes[i]) {
                    i += 1;
                }
                let word = &input[start..i];
                if word == "hex" && matches!(bytes.get(i), Some(b'"') | Some(b'\'')) {
                    let (s, n) = string_lit(input, i)?;
                    i = n;
                    let digits: String = String::from_utf8_lossy(&s).chars().filter(|c| *c != '_').collect();
                    let decoded = decode_hex(&digits).ok_or_else(|| Error::at(start, "invalid hex literal"))?;
                    Tok::Hex(decoded)
                } else {
                    Tok::Ident(word.to_string())
                }
            }
            _ => return Err(Error::at(i, format!("unexpected character `{}`", c as char))),
        };
        tokens.push(Token { tok, start: start as u32, end: i as u32, text: input[start..i].to_string(), src });
    }
    let n = bytes.len() as u32;
    tokens.push(Token { tok: Tok::Eof, start: n, end: n, text: String::new(), src });
    Ok(Lexed { tokens, use_src })
}

fn is_ident_start(c: u8) -> bool {
    c.is_ascii_alphabetic() || c == b'_' || c == b'$'
}

fn is_ident_part(c: u8) -> bool {
    is_ident_start(c) || c.is_ascii_digit() || c == b'.'
}

/// Parse a quoted string starting at `i` (the quote). Returns contents and
/// the index after the closing quote.
fn string_lit(input: &str, i: usize) -> Result<(Vec<u8>, usize)> {
    let bytes = input.as_bytes();
    let quote = bytes[i];
    let mut out = Vec::new();
    let mut j = i + 1;
    loop {
        let Some(&c) = bytes.get(j) else {
            return Err(Error::at(i, "unterminated string literal"));
        };
        j += 1;
        if c == quote {
            return Ok((out, j));
        }
        if c != b'\\' {
            out.push(c);
            continue;
        }
        let Some(&e) = bytes.get(j) else {
            return Err(Error::at(i, "unterminated escape"));
        };
        j += 1;
        match e {
            b'n' => out.push(b'\n'),
            b'r' => out.push(b'\r'),
            b't' => out.push(b'\t'),
            b'\\' | b'"' | b'\'' => out.push(e),
            b'\n' => {}
            b'x' => {
                let h = input.get(j..j + 2).and_then(decode_hex).ok_or_else(|| Error::at(j, "bad \\x escape"))?;
                out.extend(h);
                j += 2;
            }
            b'u' => {
                let cp = input
                    .get(j..j + 4)
                    .and_then(|h| u32::from_str_radix(h, 16).ok())
                    .and_then(char::from_u32)
                    .ok_or_else(|| Error::at(j, "bad \\u escape"))?;
                let mut buf = [0u8; 4];
                out.extend(cp.encode_utf8(&mut buf).as_bytes());
                j += 4;
            }
            _ => return Err(Error::at(j - 1, format!("unknown escape `\\{}`", e as char))),
        }
    }
}

pub(crate) fn decode_hex(s: &str) -> Option<Vec<u8>> {
    if s.len() % 2 != 0 {
        return None;
    }
    (0..s.len()).step_by(2).map(|k| u8::from_str_radix(s.get(k..k + 2)?, 16).ok()).collect()
}

/// Pick up `@src id:start:end` and `@use-src id:"file", ...` from a comment.
fn read_debug(comment: &str, src: &mut Option<SrcRange>, use_src: &mut Vec<(u32, String)>) {
    if let Some(pos) = comment.find("@use-src") {
        let mut rest = &comment[pos + "@use-src".len()..];
        loop {
            rest = rest.trim_start_matches([' ', ',']);
            let Some(colon) = rest.find(':') else { break };
            let Ok(id) = rest[..colon].trim().parse::<u32>() else { break };
            let after = &rest[colon + 1..];
            let Some(open) = after.strip_prefix('"') else { break };
            let Some(close) = open.find('"') else { break };
            let entry = (id, open[..close].to_string());
            if !use_src.contains(&entry) {
                use_src.push(entry);
            }
            rest = &open[close + 1..];
        }
        return;
    }
    // A comment may contain several tags; the last @src wins.
    let mut rest = comment;
    while let Some(pos) = rest.find("@src ") {
        rest = &rest[pos + 5..];
        let spec: String = rest.chars().take_while(|c| !c.is_whitespace() && *c != '*').collect();
        let parts: Vec<&str> = spec.split(':').collect();
        if let [id, start, end] = parts.as_slice() {
            match (id.parse::<i64>(), start.parse::<i64>(), end.parse::<i64>()) {
                (Ok(id), Ok(s), Ok(e)) if id >= 0 && s >= 0 && e >= 0 => {
                    *src = Some(SrcRange { source: id as u32, start: s as u32, end: e as u32 });
                }
                (Ok(_), Ok(_), Ok(_)) => *src = None,
                _ => {}
            }
        }
    }
}
