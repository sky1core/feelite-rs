// SPDX-License-Identifier: Apache-2.0
use crate::{
    Number, Span,
    host_callbacks::ValidHostFunction,
    logic_truth::LogicalOp,
    syntax::{
        Arguments, Bracket, Builtin, CalleeKind, ContextEntry, Conversion, Expr, ExprKind,
        FilterMode, IterationKind as SyntaxIterationKind, NamedForms, Op, ParsedTree, SourceType,
    },
};

#[derive(Clone, Copy)]
pub struct Expression<'a> {
    node: &'a Expr,
    view: View<'a>,
}

#[derive(Clone, Copy)]
struct View<'a> {
    brackets: &'a [Bracket],
    callbacks: &'a [ValidHostFunction],
}

impl<'a> View<'a> {
    fn expression(self, node: &'a Expr) -> Expression<'a> {
        Expression { node, view: self }
    }
}

#[non_exhaustive]
pub enum ExpressionKind<'a> {
    Null,
    Boolean(bool),
    Number(&'a Number),
    String(&'a str),
    Input(&'a str),
    Local,
    RowName {
        name: &'a str,
        outer: Option<Expression<'a>>,
    },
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
    view: View<'a>,
}

#[derive(Clone, Copy)]
pub struct ContextLiteral<'a> {
    entries: &'a [ContextEntry],
    view: View<'a>,
}

pub struct ContextLiteralEntry<'a> {
    pub name: &'a str,
    pub value: Expression<'a>,
}

#[derive(Clone, Copy)]
pub struct Call<'a> {
    callee: CallTarget<'a>,
    arguments: &'a Arguments,
    view: View<'a>,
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
    pub(crate) fn new(tree: &'a ParsedTree, callbacks: &'a [ValidHostFunction]) -> Self {
        View {
            brackets: &tree.brackets,
            callbacks,
        }
        .expression(&tree.root)
    }

    pub fn span(self) -> Span {
        self.node.span
    }

    pub fn kind(self) -> ExpressionKind<'a> {
        let child = |node| self.view.expression(node);
        let call = |callee, arguments| {
            ExpressionKind::Call(Call {
                callee,
                arguments,
                view: self.view,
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
            ExprKind::RowName(name) => {
                let outer = name.definition().map(child);
                if name
                    .next_row(self.view.brackets, Some(name.bracket))
                    .is_some()
                {
                    ExpressionKind::RowName {
                        name: &name.name,
                        outer,
                    }
                } else {
                    outer.expect("an index name has a value definition").kind()
                }
            }
            ExprKind::Filter(target, selector, id) => match self.view.brackets[*id].mode {
                FilterMode::Index => ExpressionKind::Index {
                    target: child(target),
                    index: child(selector),
                },
                FilterMode::Predicate => ExpressionKind::Filter {
                    target: child(target),
                    condition: child(selector),
                },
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
                view: self.view,
            }),
            ExprKind::Context(entries) => ExpressionKind::Context(ContextLiteral {
                entries,
                view: self.view,
            }),
            ExprKind::Function(_, body) => ExpressionKind::Function { body: child(body) },
            ExprKind::Builtin(builtin, arguments) => call(CallTarget::Builtin(*builtin), arguments),
            ExprKind::Conversion(conversion, arguments) => {
                call(CallTarget::Conversion(*conversion), arguments)
            }
            ExprKind::Call(CalleeKind::Host(slot), arguments, _) => {
                call(CallTarget::Host(&self.view.callbacks[*slot]), arguments)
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
            .map(move |item| self.view.expression(item))
    }
}

impl<'a> ContextLiteral<'a> {
    pub fn entries(self) -> impl Iterator<Item = ContextLiteralEntry<'a>> + 'a {
        self.entries.iter().map(move |entry| ContextLiteralEntry {
            name: &entry.key,
            value: self.view.expression(&entry.value),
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
                    value: self.view.expression(node),
                }
            })
    }
}
