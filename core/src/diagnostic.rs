// SPDX-License-Identifier: Apache-2.0
use std::{error::Error, fmt, sync::Arc};
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub struct Span {
    pub start: usize,
    pub end: usize,
    pub line: usize,
    pub column: usize,
}
impl Span {
    pub(crate) fn join(self, other: Self) -> Self {
        Self {
            end: other.end,
            ..self
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Diagnostic {
    pub span: Span,
    pub code: std::borrow::Cow<'static, str>,
    pub operation: Box<str>,
    pub message: Box<str>,
    pub(crate) source_id: Option<Arc<str>>,
    pub cause: Box<str>,
}
impl Diagnostic {
    pub(crate) fn new(span: Span, code: &'static str, message: impl Into<String>) -> Self {
        Self {
            span,
            code: code.into(),
            operation: "".into(),
            cause: "".into(),
            message: message.into().into_boxed_str(),
            source_id: None,
        }
    }
    pub fn source_id(&self) -> &str {
        self.source_id.as_deref().unwrap_or("")
    }

    pub(crate) fn at_source(mut self, label: &Option<Arc<str>>) -> Self {
        self.source_id = label.clone();
        self
    }

    pub(crate) fn with_cause(mut self, cause: &'static str) -> Self {
        self.cause = cause.into();
        self
    }
    pub(crate) fn at_operation(mut self, operation: &str) -> Self {
        self.operation = operation.into();
        self
    }
}
impl fmt::Display for Diagnostic {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        if !self.source_id().is_empty() {
            write!(f, "{}:", self.source_id())?;
        }
        write!(
            f,
            "{}:{}: {}: {}",
            self.span.line, self.span.column, self.code, self.message
        )
    }
}
impl Error for Diagnostic {}
