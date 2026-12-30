// SPDX-License-Identifier: Apache-2.0
use crate::{
    Number, Span,
    host_callbacks::ValidHostFunction,
    logic_truth::LogicalOp,
    syntax::{
        Arguments, Builtin, CalleeKind, Conversion, Expr, ExprKind, FilterMode, NamedForms, Op,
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
    Member {
        target: Expression<'a>,
        name: &'a str,
    },
    Index {
        target: Expression<'a>,
        index: Expression<'a>,
    },
    Binary {
        operator: BinaryOperator,
        left: Expression<'a>,
        right: Expression<'a>,
    },
    Negate(Expression<'a>),
    Call(Call<'a>),
    Other,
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
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CalledFunction<'a> {
    Builtin(&'a str),
    Host(&'a str),
}

pub struct Argument<'a> {
    pub name: Option<&'a str>,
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
            ExprKind::Member(target, name) => ExpressionKind::Member {
                target: child(target),
                name,
            },
            ExprKind::Filter(target, index, FilterMode::Index) => ExpressionKind::Index {
                target: child(target),
                index: child(index),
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
            ExprKind::Builtin(builtin, arguments) => call(CallTarget::Builtin(*builtin), arguments),
            ExprKind::Conversion(conversion, arguments) => {
                call(CallTarget::Conversion(*conversion), arguments)
            }
            ExprKind::Call(CalleeKind::Host(slot), arguments, _) => {
                call(CallTarget::Host(&self.callbacks[*slot]), arguments)
            }
            ExprKind::Filter(_, _, FilterMode::Predicate)
            | ExprKind::If(..)
            | ExprKind::Iteration(..)
            | ExprKind::List(_)
            | ExprKind::Context(_)
            | ExprKind::Function(..)
            | ExprKind::Call(CalleeKind::Function(_), ..)
            | ExprKind::Instance(..)
            | ExprKind::Local(..) => ExpressionKind::Other,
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

impl<'a> Call<'a> {
    pub fn function(self) -> CalledFunction<'a> {
        match self.callee {
            CallTarget::Builtin(builtin) => CalledFunction::Builtin(builtin.text()),
            CallTarget::Conversion(conversion) => CalledFunction::Builtin(conversion.text()),
            CallTarget::Host(host) => CalledFunction::Host(&host.name),
        }
    }

    pub fn arguments(self) -> impl Iterator<Item = Argument<'a>> + 'a {
        self.arguments
            .exprs
            .iter()
            .enumerate()
            .map(move |(i, node)| {
                let name = self.arguments.named.as_ref().map(|named| {
                    let position = named.positions[i];
                    match self.callee {
                        CallTarget::Builtin(builtin) => {
                            NamedForms::of_builtin(builtin).names(named.form)[position]
                        }
                        CallTarget::Conversion(conversion) => {
                            NamedForms::of_conversion(conversion).names(named.form)[position]
                        }
                        CallTarget::Host(host) => host
                            .parameters
                            .iter()
                            .find(|(_, declared_position)| *declared_position == position)
                            .expect("a resolved argument has a declared host parameter")
                            .0
                            .as_ref(),
                    }
                });
                Argument {
                    name,
                    value: Expression::new(node, self.callbacks),
                }
            })
    }
}
