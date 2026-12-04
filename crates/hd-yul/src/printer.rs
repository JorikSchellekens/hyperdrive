//! Canonical Yul printer (debug comments stripped).

use std::fmt::Write;

use crate::ast::*;

pub fn print_object(o: &Object) -> String {
    let mut p = Printer::default();
    p.object(o);
    p.out
}

pub fn print_block(b: &Block) -> String {
    let mut p = Printer::default();
    p.block(b);
    p.out.push('\n');
    p.out
}

pub fn print_expr(e: &Expr) -> String {
    let mut s = String::new();
    expr(&mut s, e);
    s
}

#[derive(Default)]
struct Printer {
    out: String,
    indent: usize,
}

impl Printer {
    fn line(&mut self, s: &str) {
        for _ in 0..self.indent {
            self.out.push_str("    ");
        }
        self.out.push_str(s);
        self.out.push('\n');
    }

    fn object(&mut self, o: &Object) {
        self.line(&format!("object \"{}\" {{", o.name));
        self.indent += 1;
        self.out.extend(std::iter::repeat_n("    ", self.indent));
        self.out.push_str("code ");
        self.block(&o.code);
        self.out.push('\n');
        for sub in &o.objects {
            self.object(sub);
        }
        for d in &o.data {
            let hex: String = d.bytes.iter().map(|b| format!("{b:02x}")).collect();
            self.line(&format!("data \"{}\" hex\"{hex}\"", d.name));
        }
        self.indent -= 1;
        self.line("}");
    }

    /// Prints `{ ... }` starting at the current cursor (no leading indent).
    fn block(&mut self, b: &Block) {
        if b.stmts.is_empty() {
            self.out.push_str("{ }");
            return;
        }
        self.out.push_str("{\n");
        self.indent += 1;
        for s in &b.stmts {
            self.stmt(s);
        }
        self.indent -= 1;
        self.out.extend(std::iter::repeat_n("    ", self.indent));
        self.out.push('}');
    }

    fn start(&mut self) {
        self.out.extend(std::iter::repeat_n("    ", self.indent));
    }

    fn stmt(&mut self, s: &Stmt) {
        self.start();
        match s {
            Stmt::Block(b) => self.block(b),
            Stmt::Function(f) => {
                let params = names(&f.params);
                let _ = write!(self.out, "function {}({params})", f.name.name);
                if !f.returns.is_empty() {
                    let _ = write!(self.out, " -> {}", names(&f.returns));
                }
                self.out.push(' ');
                self.block(&f.body);
            }
            Stmt::Let { vars, value, .. } => {
                let _ = write!(self.out, "let {}", names(vars));
                if let Some(v) = value {
                    self.out.push_str(" := ");
                    expr(&mut self.out, v);
                }
            }
            Stmt::Assign { vars, value, .. } => {
                let _ = write!(self.out, "{} := ", names(vars));
                expr(&mut self.out, value);
            }
            Stmt::If { cond, body, .. } => {
                self.out.push_str("if ");
                expr(&mut self.out, cond);
                self.out.push(' ');
                self.block(body);
            }
            Stmt::Switch { expr: e, cases, default, .. } => {
                self.out.push_str("switch ");
                expr(&mut self.out, e);
                self.out.push('\n');
                for c in cases {
                    self.start();
                    let _ = write!(self.out, "case {} ", c.value.text);
                    self.block(&c.body);
                    self.out.push('\n');
                }
                if let Some(d) = default {
                    self.start();
                    self.out.push_str("default ");
                    self.block(d);
                    self.out.push('\n');
                }
                // Drop the trailing newline; the common path adds one.
                self.out.pop();
            }
            Stmt::For { init, cond, post, body, .. } => {
                self.out.push_str("for ");
                self.block(init);
                self.out.push(' ');
                expr(&mut self.out, cond);
                self.out.push(' ');
                self.block(post);
                self.out.push(' ');
                self.block(body);
            }
            Stmt::Break(_) => self.out.push_str("break"),
            Stmt::Continue(_) => self.out.push_str("continue"),
            Stmt::Leave(_) => self.out.push_str("leave"),
            Stmt::Expr(e) => expr(&mut self.out, e),
        }
        self.out.push('\n');
    }
}

fn names(v: &[Ident]) -> String {
    v.iter().map(|i| i.name.as_str()).collect::<Vec<_>>().join(", ")
}

fn expr(out: &mut String, e: &Expr) {
    match e {
        Expr::Ident(i) => out.push_str(&i.name),
        Expr::Lit(l) => out.push_str(&l.text),
        Expr::Call { name, args, .. } => {
            out.push_str(&name.name);
            out.push('(');
            for (k, a) in args.iter().enumerate() {
                if k > 0 {
                    out.push_str(", ");
                }
                expr(out, a);
            }
            out.push(')');
        }
    }
}
