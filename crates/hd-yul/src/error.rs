use std::fmt;

/// A parse error at a byte offset in the Yul text.
#[derive(Debug, Clone, PartialEq, Eq, thiserror::Error)]
pub struct Error {
    pub offset: usize,
    pub message: String,
}

impl Error {
    pub fn at(offset: usize, message: impl Into<String>) -> Self {
        Error { offset, message: message.into() }
    }

    /// 1-based `(line, column)` of the error in `input`.
    pub fn line_col(&self, input: &str) -> (usize, usize) {
        let before = &input[..self.offset.min(input.len())];
        let line = before.matches('\n').count() + 1;
        let col = before.len() - before.rfind('\n').map_or(0, |n| n + 1) + 1;
        (line, col)
    }
}

impl fmt::Display for Error {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{} (at byte {})", self.message, self.offset)
    }
}

pub type Result<T> = std::result::Result<T, Error>;
