//! Yul abstract syntax.
//!
//! Every node carries a [`Loc`]: its byte span in the Yul text plus the
//! Solidity source range from the closest preceding `@src` comment. Diagnostics
//! use the Solidity range so they point at code the developer wrote.

use alloy_primitives::U256;

/// Location of a node.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Default)]
pub struct Loc {
    /// Byte range in the Yul text.
    pub yul: (u32, u32),
    /// Solidity range `(source id, start, end)` from `@src`, if known.
    pub src: Option<SrcRange>,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct SrcRange {
    pub source: u32,
    pub start: u32,
    pub end: u32,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Ident {
    pub name: String,
    pub loc: Loc,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum LitKind {
    Number,
    String,
    Hex,
    Bool,
    /// A string longer than 32 bytes: only valid as a name (`linkersymbol`,
    /// object names), never as a value. `value` is 0.
    LongString,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Literal {
    pub value: U256,
    pub kind: LitKind,
    /// The literal exactly as written, for printing.
    pub text: String,
    pub loc: Loc,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Expr {
    Call { name: Ident, args: Vec<Expr>, loc: Loc },
    Ident(Ident),
    Lit(Literal),
}

impl Expr {
    pub fn loc(&self) -> Loc {
        match self {
            Expr::Call { loc, .. } => *loc,
            Expr::Ident(i) => i.loc,
            Expr::Lit(l) => l.loc,
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct Block {
    pub stmts: Vec<Stmt>,
    pub loc: Loc,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct FunctionDef {
    pub name: Ident,
    pub params: Vec<Ident>,
    pub returns: Vec<Ident>,
    pub body: Block,
    pub loc: Loc,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Case {
    pub value: Literal,
    pub body: Block,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Stmt {
    Block(Block),
    Function(FunctionDef),
    Let { vars: Vec<Ident>, value: Option<Expr>, loc: Loc },
    Assign { vars: Vec<Ident>, value: Expr, loc: Loc },
    If { cond: Expr, body: Block, loc: Loc },
    Switch { expr: Expr, cases: Vec<Case>, default: Option<Block>, loc: Loc },
    For { init: Block, cond: Expr, post: Block, body: Block, loc: Loc },
    Break(Loc),
    Continue(Loc),
    Leave(Loc),
    Expr(Expr),
}

impl Stmt {
    pub fn loc(&self) -> Loc {
        match self {
            Stmt::Block(b) => b.loc,
            Stmt::Function(f) => f.loc,
            Stmt::Let { loc, .. }
            | Stmt::Assign { loc, .. }
            | Stmt::If { loc, .. }
            | Stmt::Switch { loc, .. }
            | Stmt::For { loc, .. }
            | Stmt::Break(loc)
            | Stmt::Continue(loc)
            | Stmt::Leave(loc) => *loc,
            Stmt::Expr(e) => e.loc(),
        }
    }
}

/// `data "name" hex"..."` inside an object.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Data {
    pub name: String,
    pub bytes: Vec<u8>,
}

/// A Yul object: code plus nested objects (solc emits `C` with a nested
/// `C_deployed` runtime object) and data sections.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Object {
    pub name: String,
    pub code: Block,
    pub objects: Vec<Object>,
    pub data: Vec<Data>,
    /// `@use-src` table: source id -> file name.
    pub use_src: Vec<(u32, String)>,
}

impl Object {
    /// Find a nested object by name, searching depth-first.
    pub fn find(&self, name: &str) -> Option<&Object> {
        if self.name == name {
            return Some(self);
        }
        self.objects.iter().find_map(|o| o.find(name))
    }

    /// The runtime (deployed) object solc nests inside the creation object.
    pub fn runtime(&self) -> Option<&Object> {
        self.objects.iter().find(|o| o.name.ends_with("_deployed"))
    }
}
