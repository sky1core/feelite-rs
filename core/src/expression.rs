// SPDX-License-Identifier: Apache-2.0
use crate::{
    Number, Span,
    host_callbacks::ValidHostFunction,
    logic_truth::LogicalOp,
    syntax::{
        Arguments, Builtin, CalleeKind, ContextEntry, Conversion, Expr, ExprKind, FilterMode,
        IterationKind as SyntaxIterationKind, NamedForms, Op, SourceType,
    },
};

#[derive(Clone, Copy)]
pub struct Expression<'a> {
    node: &'a Expr,
    callbacks: &'a [ValidHostFunction],
}

#[non_exhaustive]
pub enum ExpressionKind<'a> {
    Null,
    Boolean(bool),
    Number(&'a Number),
    String(&'a str),
    Input(&'a str),
    Local,
    Member {
        target: Expression<'a>,
        name: &'a str,
    },
    Index {
        target: Expression<'a>,
        index: Expression<'a>,
    },
    Filter {
        target: Expression<'a>,
        condition: Expression<'a>,
    },
    Binary {
        operator: BinaryOperator,
        left: Expression<'a>,
        right: Expression<'a>,
    },
    Negate(Expression<'a>),
    InstanceOf {
        value: Expression<'a>,
        type_name: &'static str,
    },
    If {
        condition: Expression<'a>,
        then_branch: Expression<'a>,
        else_branch: Expression<'a>,
    },
    Iteration {
        kind: IterationKind,
        source: Expression<'a>,
        range_end: Option<Expression<'a>>,
        body: Expression<'a>,
    },
    List(ListLiteral<'a>),
    Context(ContextLiteral<'a>),
    Function {
        body: Expression<'a>,
    },
    Call(Call<'a>),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum BinaryOperator {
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
    And,
    Or,
    In,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum IterationKind {
    For,
    Some,
    Every,
}

#[derive(Clone, Copy)]
pub struct ListLiteral<'a> {
    items: &'a [Expr],
    callbacks: &'a [ValidHostFunction],
}

#[derive(Clone, Copy)]
pub struct ContextLiteral<'a> {
    entries: &'a [ContextEntry],
    callbacks: &'a [ValidHostFunction],
}

pub struct ContextLiteralEntry<'a> {
    pub name: &'a str,
    pub value: Expression<'a>,
}

#[derive(Clone, Copy)]
pub struct Call<'a> {
    callee: CallTarget<'a>,
    arguments: &'a Arguments,
    callbacks: &'a [ValidHostFunction],
}

#[derive(Clone, Copy)]
enum CallTarget<'a> {
    Builtin(Builtin),
    Conversion(Conversion),
    Host(&'a ValidHostFunction),
    Defined(&'a str),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CalledFunction<'a> {
    Builtin(&'a str),
    Host(&'a str),
    Defined(&'a str),
}

pub struct Argument<'a> {
    pub name: Option<&'a str>,
    pub position: usize,
    pub value: Expression<'a>,
}

impl<'a> Expression<'a> {
    pub(crate) fn new(node: &'a Expr, callbacks: &'a [ValidHostFunction]) -> Self {
        Self { node, callbacks }
    }

    pub fn span(self) -> Span {
        self.node.span
    }

    pub fn kind(self) -> ExpressionKind<'a> {
        let child = |node| Self::new(node, self.callbacks);
        let call = |callee, arguments| {
            ExpressionKind::Call(Call {
                callee,
                arguments,
                callbacks: self.callbacks,
            })
        };
        match &self.node.kind {
            ExprKind::Null => ExpressionKind::Null,
            ExprKind::Boolean(value) => ExpressionKind::Boolean(*value),
            ExprKind::Number(value) => ExpressionKind::Number(value),
            ExprKind::Text(value) => ExpressionKind::String(value),
            ExprKind::Host(_, name) => ExpressionKind::Input(name),
            ExprKind::Local(..) => ExpressionKind::Local,
            ExprKind::Member(target, name) => ExpressionKind::Member {
                target: child(target),
                name,
            },
            ExprKind::Filter(target, index, FilterMode::Index) => ExpressionKind::Index {
                target: child(target),
                index: child(index),
            },
            ExprKind::Filter(target, condition, FilterMode::Predicate) => ExpressionKind::Filter {
                target: child(target),
                condition: child(condition),
            },
            ExprKind::Negate(operand) => ExpressionKind::Negate(child(operand)),
            ExprKind::Binary(operator, left, right) => ExpressionKind::Binary {
                operator: BinaryOperator::from_arithmetic_or_comparison(*operator),
                left: child(left),
                right: child(right),
            },
            ExprKind::Logical(operator, left, right) => ExpressionKind::Binary {
                operator: match operator {
                    LogicalOp::And => BinaryOperator::And,
                    LogicalOp::Or => BinaryOperator::Or,
                },
                left: child(left),
                right: child(right),
            },
            ExprKind::Membership(left, right) => ExpressionKind::Binary {
                operator: BinaryOperator::In,
                left: child(left),
                right: child(right),
            },
            ExprKind::Instance(value, source_type) => ExpressionKind::InstanceOf {
                value: child(value),
                type_name: SourceType::NAMES
                    .iter()
                    .find(|(_, kind)| kind == source_type)
                    .expect("each source type has a name")
                    .0,
            },
            ExprKind::If(condition, then_branch, else_branch) => ExpressionKind::If {
                condition: child(condition),
                then_branch: child(then_branch),
                else_branch: child(else_branch),
            },
            ExprKind::Iteration(kind, binding, body) => ExpressionKind::Iteration {
                kind: match kind {
                    SyntaxIterationKind::For => IterationKind::For,
                    SyntaxIterationKind::Some => IterationKind::Some,
                    SyntaxIterationKind::Every => IterationKind::Every,
                },
                source: child(&binding.source),
                range_end: binding.end.as_deref().map(child),
                body: child(body),
            },
            ExprKind::List(items) => ExpressionKind::List(ListLiteral {
                items,
                callbacks: self.callbacks,
            }),
            ExprKind::Context(entries) => ExpressionKind::Context(ContextLiteral {
                entries,
                callbacks: self.callbacks,
            }),
            ExprKind::Function(_, body) => ExpressionKind::Function { body: child(body) },
            ExprKind::Builtin(builtin, arguments) => call(CallTarget::Builtin(*builtin), arguments),
            ExprKind::Conversion(conversion, arguments) => {
                call(CallTarget::Conversion(*conversion), arguments)
            }
            ExprKind::Call(CalleeKind::Host(slot), arguments, _) => {
                call(CallTarget::Host(&self.callbacks[*slot]), arguments)
            }
            ExprKind::Call(CalleeKind::Function(_), arguments, name) => {
                call(CallTarget::Defined(name), arguments)
            }
        }
    }
}

impl BinaryOperator {
    fn from_arithmetic_or_comparison(operator: Op) -> Self {
        match operator {
            Op::Plus => Self::Plus,
            Op::Minus => Self::Minus,
            Op::Multiply => Self::Multiply,
            Op::Divide => Self::Divide,
            Op::Power => Self::Power,
            Op::Eq => Self::Eq,
            Op::Ne => Self::Ne,
            Op::Lt => Self::Lt,
            Op::Le => Self::Le,
            Op::Gt => Self::Gt,
            Op::Ge => Self::Ge,
        }
    }
}

impl<'a> ListLiteral<'a> {
    pub fn items(self) -> impl Iterator<Item = Expression<'a>> + 'a {
        self.items
            .iter()
            .map(move |item| Expression::new(item, self.callbacks))
    }
}

impl<'a> ContextLiteral<'a> {
    pub fn entries(self) -> impl Iterator<Item = ContextLiteralEntry<'a>> + 'a {
        self.entries.iter().map(move |entry| ContextLiteralEntry {
            name: &entry.key,
            value: Expression::new(&entry.value, self.callbacks),
        })
    }
}

impl<'a> Call<'a> {
    pub fn function(self) -> CalledFunction<'a> {
        match self.callee {
            CallTarget::Builtin(builtin) => CalledFunction::Builtin(builtin.text()),
            CallTarget::Conversion(conversion) => CalledFunction::Builtin(conversion.text()),
            CallTarget::Host(host) => CalledFunction::Host(&host.name),
            CallTarget::Defined(name) => CalledFunction::Defined(name),
        }
    }

    pub fn arguments(self) -> impl Iterator<Item = Argument<'a>> + 'a {
        self.arguments
            .exprs
            .iter()
            .enumerate()
            .map(move |(written_index, node)| {
                let named = self.arguments.named.as_deref();
                let position = match named {
                    Some(named) => named.positions[written_index],
                    None => written_index,
                };
                let name = match (self.callee, named) {
                    (CallTarget::Defined(_), _) | (_, None) => None,
                    (CallTarget::Builtin(builtin), Some(named)) => {
                        Some(NamedForms::of_builtin(builtin).names(named.form)[position])
                    }
                    (CallTarget::Conversion(conversion), Some(named)) => {
                        Some(NamedForms::of_conversion(conversion).names(named.form)[position])
                    }
                    (CallTarget::Host(host), Some(_)) => Some(
                        host.parameters
                            .iter()
                            .find(|(_, parameter_position)| *parameter_position == position)
                            .expect("a resolved argument has a declared host parameter")
                            .0
                            .as_ref(),
                    ),
                };
                Argument {
                    name,
                    position,
                    value: Expression::new(node, self.callbacks),
                }
            })
    }
}
