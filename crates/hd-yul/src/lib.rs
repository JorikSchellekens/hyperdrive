//! Yul frontend: lexer, parser, AST and printer for the EVM dialect,
//! including solc's `@src` debug annotations.

pub mod ast;
pub mod builtins;
mod error;
mod lexer;
mod parser;
mod printer;

pub use ast::*;
pub use error::{Error, Result};
pub use parser::{parse_block, parse_object};
pub use printer::{print_block, print_expr, print_object};

#[cfg(test)]
mod tests;
