//! Recursive-descent parser for Yul code blocks and Yul objects.

use alloy_primitives::U256;

use crate::ast::*;
use crate::error::{Error, Result};
use crate::lexer::{Tok, Token, lex};

struct Parser {
    toks: Vec<Token>,
    pos: usize,
}

/// Parse a Yul object (`object "C" { code { ... } ... }`) as emitted by solc.
pub fn parse_object(input: &str) -> Result<Object> {
    let lexed = lex(input)?;
    let mut p = Parser { toks: lexed.tokens, pos: 0 };
    let mut obj = p.object()?;
    p.expect(Tok::Eof, "end of input")?;
    obj.use_src = lexed.use_src;
    Ok(obj)
}

/// Parse a bare Yul block (`{ ... }`), handy for tests and hand-written Yul.
pub fn parse_block(input: &str) -> Result<Block> {
    let lexed = lex(input)?;
    let mut p = Parser { toks: lexed.tokens, pos: 0 };
    let b = p.block()?;
    p.expect(Tok::Eof, "end of input")?;
    Ok(b)
}

impl Parser {
    fn peek(&self) -> &Tok {
        &self.toks[self.pos].tok
    }

    fn peek_at(&self, n: usize) -> &Tok {
        &self.toks[(self.pos + n).min(self.toks.len() - 1)].tok
    }

    fn next(&mut self) -> Token {
        let t = self.toks[self.pos].clone();
        if self.pos < self.toks.len() - 1 {
            self.pos += 1;
        }
        t
    }

    fn here(&self) -> usize {
        self.toks[self.pos].start as usize
    }

    fn err<T>(&self, msg: impl Into<String>) -> Result<T> {
        Err(Error::at(self.here(), msg))
    }

    fn expect(&mut self, tok: Tok, what: &str) -> Result<Token> {
        if *self.peek() == tok {
            Ok(self.next())
        } else {
            self.err(format!("expected {what}, found {}", describe(self.peek())))
        }
    }

    fn is_word(&self, w: &str) -> bool {
        matches!(self.peek(), Tok::Ident(s) if s == w)
    }

    fn eat_word(&mut self, w: &str) -> Result<Token> {
        if self.is_word(w) { Ok(self.next()) } else { self.err(format!("expected `{w}`, found {}", describe(self.peek()))) }
    }

    /// Location spanning from token `start` to the previously consumed token.
    fn loc_from(&self, start: usize) -> Loc {
        let first = &self.toks[start];
        let last = &self.toks[self.pos.saturating_sub(1).max(start)];
        Loc { yul: (first.start, last.end), src: first.src }
    }

    fn object(&mut self) -> Result<Object> {
        self.eat_word("object")?;
        let name = self.string_value("object name")?;
        self.expect(Tok::LBrace, "`{`")?;
        self.eat_word("code")?;
        let code = self.block()?;
        let mut objects = Vec::new();
        let mut data = Vec::new();
        loop {
            if self.is_word("object") {
                objects.push(self.object()?);
            } else if self.is_word("data") {
                self.next();
                let name = self.string_value("data name")?;
                let bytes = match self.next().tok {
                    Tok::Hex(b) | Tok::Str(b) => b,
                    other => return self.err(format!("expected data literal, found {}", describe(&other))),
                };
                data.push(Data { name, bytes });
            } else {
                break;
            }
        }
        self.expect(Tok::RBrace, "`}` closing object")?;
        Ok(Object { name, code, objects, data, use_src: Vec::new() })
    }

    fn string_value(&mut self, what: &str) -> Result<String> {
        match self.next().tok {
            Tok::Str(s) => Ok(String::from_utf8_lossy(&s).into_owned()),
            other => self.err(format!("expected {what} string, found {}", describe(&other))),
        }
    }

    fn block(&mut self) -> Result<Block> {
        let start = self.pos;
        self.expect(Tok::LBrace, "`{`")?;
        let mut stmts = Vec::new();
        while *self.peek() != Tok::RBrace {
            if *self.peek() == Tok::Eof {
                return self.err("unclosed block: expected `}`");
            }
            stmts.push(self.stmt()?);
        }
        self.next();
        Ok(Block { stmts, loc: self.loc_from(start) })
    }

    fn stmt(&mut self) -> Result<Stmt> {
        let start = self.pos;
        let word = match self.peek() {
            Tok::LBrace => return Ok(Stmt::Block(self.block()?)),
            Tok::Ident(w) => w.clone(),
            _ => return Ok(Stmt::Expr(self.expr()?)),
        };
        match word.as_str() {
            "function" => Ok(Stmt::Function(self.function()?)),
            "let" => {
                self.next();
                let vars = self.ident_list()?;
                let value = if *self.peek() == Tok::Assign {
                    self.next();
                    Some(self.expr()?)
                } else {
                    None
                };
                Ok(Stmt::Let { vars, value, loc: self.loc_from(start) })
            }
            "if" => {
                self.next();
                let cond = self.expr()?;
                let body = self.block()?;
                Ok(Stmt::If { cond, body, loc: self.loc_from(start) })
            }
            "switch" => {
                self.next();
                let expr = self.expr()?;
                let mut cases = Vec::new();
                while self.is_word("case") {
                    self.next();
                    let value = match self.expr()? {
                        Expr::Lit(l) => l,
                        _ => return self.err("`case` needs a literal"),
                    };
                    cases.push(Case { value, body: self.block()? });
                }
                let default = if self.is_word("default") {
                    self.next();
                    Some(self.block()?)
                } else {
                    None
                };
                if cases.is_empty() && default.is_none() {
                    return self.err("`switch` needs at least one `case` or `default`");
                }
                Ok(Stmt::Switch { expr, cases, default, loc: self.loc_from(start) })
            }
            "for" => {
                self.next();
                let init = self.block()?;
                let cond = self.expr()?;
                let post = self.block()?;
                let body = self.block()?;
                Ok(Stmt::For { init, cond, post, body, loc: self.loc_from(start) })
            }
            "break" => {
                self.next();
                Ok(Stmt::Break(self.loc_from(start)))
            }
            "continue" => {
                self.next();
                Ok(Stmt::Continue(self.loc_from(start)))
            }
            "leave" => {
                self.next();
                Ok(Stmt::Leave(self.loc_from(start)))
            }
            _ => {
                // Assignment `a, b := e` or expression statement.
                if matches!(self.peek_at(1), Tok::Assign | Tok::Comma) {
                    let vars = self.ident_list()?;
                    self.expect(Tok::Assign, "`:=`")?;
                    let value = self.expr()?;
                    Ok(Stmt::Assign { vars, value, loc: self.loc_from(start) })
                } else {
                    Ok(Stmt::Expr(self.expr()?))
                }
            }
        }
    }

    fn function(&mut self) -> Result<FunctionDef> {
        let start = self.pos;
        self.eat_word("function")?;
        let name = self.ident()?;
        self.expect(Tok::LParen, "`(`")?;
        let params = if *self.peek() == Tok::RParen { Vec::new() } else { self.ident_list()? };
        self.expect(Tok::RParen, "`)`")?;
        let returns = if *self.peek() == Tok::Arrow {
            self.next();
            self.ident_list()?
        } else {
            Vec::new()
        };
        let body = self.block()?;
        Ok(FunctionDef { name, params, returns, body, loc: self.loc_from(start) })
    }

    fn ident(&mut self) -> Result<Ident> {
        let t = self.next();
        match t.tok {
            Tok::Ident(name) => {
                // Optional type annotation `x:u256` (typed Yul dialects).
                if *self.peek() == Tok::Colon {
                    self.next();
                    self.ident()?;
                }
                Ok(Ident { name, loc: Loc { yul: (t.start, t.end), src: t.src } })
            }
            other => self.err(format!("expected identifier, found {}", describe(&other))),
        }
    }

    fn ident_list(&mut self) -> Result<Vec<Ident>> {
        let mut v = vec![self.ident()?];
        while *self.peek() == Tok::Comma {
            self.next();
            v.push(self.ident()?);
        }
        Ok(v)
    }

    fn expr(&mut self) -> Result<Expr> {
        let start = self.pos;
        let t = self.next();
        let loc = Loc { yul: (t.start, t.end), src: t.src };
        match t.tok {
            Tok::Ident(name) if name == "true" || name == "false" => Ok(Expr::Lit(Literal {
                value: U256::from((name == "true") as u8),
                kind: LitKind::Bool,
                text: name,
                loc,
            })),
            Tok::Ident(name) => {
                let ident = Ident { name, loc };
                if *self.peek() != Tok::LParen {
                    return Ok(Expr::Ident(ident));
                }
                self.next();
                let mut args = Vec::new();
                if *self.peek() != Tok::RParen {
                    args.push(self.expr()?);
                    while *self.peek() == Tok::Comma {
                        self.next();
                        args.push(self.expr()?);
                    }
                }
                self.expect(Tok::RParen, "`)` closing call")?;
                Ok(Expr::Call { name: ident, args, loc: self.loc_from(start) })
            }
            Tok::Number(text) => {
                let value = parse_number(&text).ok_or_else(|| Error::at(t.start as usize, format!("invalid number `{text}`")))?;
                Ok(Expr::Lit(Literal { value, kind: LitKind::Number, text, loc }))
            }
            Tok::Str(bytes) => Ok(Expr::Lit(Literal {
                value: left_aligned(&bytes).ok_or_else(|| Error::at(t.start as usize, "string literal longer than 32 bytes"))?,
                kind: LitKind::String,
                text: t.text,
                loc,
            })),
            Tok::Hex(bytes) => Ok(Expr::Lit(Literal {
                value: left_aligned(&bytes).ok_or_else(|| Error::at(t.start as usize, "hex literal longer than 32 bytes"))?,
                kind: LitKind::Hex,
                text: t.text,
                loc,
            })),
            other => Err(Error::at(t.start as usize, format!("expected expression, found {}", describe(&other)))),
        }
    }
}

fn parse_number(text: &str) -> Option<U256> {
    if let Some(hex) = text.strip_prefix("0x") {
        U256::from_str_radix(hex, 16).ok()
    } else if text.bytes().all(|b| b.is_ascii_digit()) {
        U256::from_str_radix(text, 10).ok()
    } else {
        None
    }
}

/// Yul string and hex literals are left-aligned in a 32-byte word.
fn left_aligned(bytes: &[u8]) -> Option<U256> {
    if bytes.len() > 32 {
        return None;
    }
    let mut word = [0u8; 32];
    word[..bytes.len()].copy_from_slice(bytes);
    Some(U256::from_be_bytes(word))
}

fn describe(t: &Tok) -> String {
    match t {
        Tok::Ident(s) => format!("`{s}`"),
        Tok::Number(s) => format!("number `{s}`"),
        Tok::Str(_) => "string literal".into(),
        Tok::Hex(_) => "hex literal".into(),
        Tok::LBrace => "`{`".into(),
        Tok::RBrace => "`}`".into(),
        Tok::LParen => "`(`".into(),
        Tok::RParen => "`)`".into(),
        Tok::Comma => "`,`".into(),
        Tok::Assign => "`:=`".into(),
        Tok::Arrow => "`->`".into(),
        Tok::Colon => "`:`".into(),
        Tok::Eof => "end of input".into(),
    }
}
