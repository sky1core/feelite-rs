// SPDX-License-Identifier: Apache-2.0
use super::names::Builtin;
use crate::{Number, Span, logic_truth::LogicalOp};
use std::sync::Arc;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(crate) enum Op {
    Plus,
    Minus,
    Multiply,
    Divide,
    Power,
    Eq,
    Ne,
    Lt,
    Le,
    Gt,
    Ge,
}

impl Op {
    pub(super) fn precedence(self) -> u8 {
        match self {
            Self::Eq | Self::Ne | Self::Lt | Self::Le | Self::Gt | Self::Ge => 3,
            Self::Plus | Self::Minus => 4,
            Self::Multiply | Self::Divide => 5,
            Self::Power => 6,
        }
    }

    pub(crate) fn text(self) -> &'static str {
        match self {
            Self::Plus => "+",
            Self::Minus => "-",
            Self::Multiply => "*",
            Self::Divide => "/",
            Self::Power => "**",
            Self::Eq => "=",
            Self::Ne => "!=",
            Self::Lt => "<",
            Self::Le => "<=",
            Self::Gt => ">",
            Self::Ge => ">=",
        }
    }
}

pub(crate) struct ContextEntry {
    pub(crate) key: Arc<str>,
    pub(crate) span: Span,
    pub(crate) value: Expr,
    pub(crate) duplicate: bool,
}

#[derive(Clone, Copy)]
pub(crate) enum Conversion {
    String,
    Scalar(ScalarConversion),
}

impl Conversion {
    pub(crate) fn text(self) -> &'static str {
        match self {
            Self::String => "string",
            Self::Scalar(conversion) => conversion.text(),
        }
    }
}

#[derive(Clone, Copy)]
pub(crate) enum ScalarConversion {
    Number,
    Not,
}

impl ScalarConversion {
    pub(crate) fn text(self) -> &'static str {
        match self {
            Self::Number => "number",
            Self::Not => "not",
        }
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum SourceType {
    Number,
    String,
    Boolean,
    Any,
    Null,
}

impl SourceType {
    pub(crate) const NAMES: [(&'static str, Self); 5] = [
        ("number", Self::Number),
        ("string", Self::String),
        ("boolean", Self::Boolean),
        ("Any", Self::Any),
        ("Null", Self::Null),
    ];
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum IterationKind {
    For,
    Some,
    Every,
}

pub(crate) struct IterationBinding {
    pub(crate) source: Box<Expr>,
    pub(crate) end: Option<Box<Expr>>,
}

#[derive(Clone, Copy)]
pub(crate) enum CalleeKind {
    Function(usize),
    Host(usize),
}

#[derive(Clone, Copy)]
pub(crate) struct Callee {
    pub(crate) span: Span,
    pub(crate) kind: CalleeKind,
}

/// Call arguments in written order.
pub(crate) struct Arguments {
    pub(crate) exprs: Box<[Expr]>,
    pub(crate) named: Option<Box<NamedArguments>>,
}

/// Where a named call places its arguments.
#[derive(Clone)]
pub(crate) struct NamedArguments {
    /// The parameter position of each written argument.
    pub(crate) positions: Box<[usize]>,
    /// The number of parameters; one not written is bound to null.
    pub(crate) parameters: usize,
    /// The selected form of a builtin. A function has one form.
    pub(crate) form: usize,
}

#[derive(Clone, Copy)]
pub(crate) enum FilterMode {
    Index,
    Predicate,
}

pub(crate) type BracketId = usize;

pub(crate) struct Bracket {
    pub(crate) parent: Option<BracketId>,
    pub(crate) depth: usize,
    pub(crate) mode: FilterMode,
    pub(crate) item: Option<Span>,
    pub(crate) reads_row: bool,
}

pub(crate) struct RowName {
    pub(crate) name: Arc<str>,
    pub(crate) bracket: BracketId,
    pub(crate) definition_depth: usize,
    pub(crate) fallback: NameFallback,
}

impl RowName {
    pub(crate) fn next_row<'a>(
        &self,
        brackets: &'a [Bracket],
        mut from: Option<BracketId>,
    ) -> Option<&'a Bracket> {
        while let Some(id) = from {
            let bracket = &brackets[id];
            if bracket.depth <= self.definition_depth {
                break;
            }
            if matches!(bracket.mode, FilterMode::Predicate) {
                return Some(bracket);
            }
            from = bracket.parent;
        }
        None
    }

    pub(crate) fn definition(&self) -> Option<&Expr> {
        match &self.fallback {
            NameFallback::Definition(expr) => Some(expr),
            NameFallback::Function | NameFallback::Missing => None,
        }
    }
}

pub(crate) enum NameFallback {
    Definition(Box<Expr>),
    Function,
    Missing,
}

pub(crate) struct ParsedTree {
    pub(crate) root: Expr,
    pub(crate) brackets: Vec<Bracket>,
}

pub(crate) enum ExprKind {
    Conversion(Conversion, Arguments),
    Builtin(Builtin, Arguments),
    Number(Number),
    Null,
    Text(Arc<str>),
    Boolean(bool),
    Local(usize, usize),
    Host(usize, Arc<str>),
    RowName(RowName),
    If(Box<Expr>, Box<Expr>, Box<Expr>),
    Iteration(IterationKind, IterationBinding, Box<Expr>),
    Function(usize, Box<Expr>),
    Call(CalleeKind, Arguments, Arc<str>),
    List(Vec<Expr>),
    Context(Vec<ContextEntry>),
    Member(Box<Expr>, Arc<str>),
    Filter(Box<Expr>, Box<Expr>, BracketId),
    Negate(Box<Expr>),
    Binary(Op, Box<Expr>, Box<Expr>),
    Logical(LogicalOp, Box<Expr>, Box<Expr>),
    Membership(Box<Expr>, Box<Expr>),
    Instance(Box<Expr>, SourceType),
}

pub(crate) struct Expr {
    pub(crate) span: Span,
    pub(crate) kind: ExprKind,
    pub(super) height: u32,
}
