// SPDX-License-Identifier: Apache-2.0

use super::{Arguments, Builtin, Callee, CalleeKind, Conversion, Infix, NamedForms, TailAction};
use super::{
    ContextEntry, Expr, ExprKind, ExpressionStop, FilterItems, FunctionRestriction,
    IterationHeader, IterationKind, Label, LocalBinding, LocalScope, Op, Parser, ReferenceAction,
    TokenKind, keyword, primary_exclusion,
};
use crate::{Diagnostic, Span};
use std::sync::Arc;

enum Head<'a> {
    Ready(Expr),
    Function(Span),
    Conditional(Span),
    Context(Span),
    List(Span),
    Iteration(Span, IterationKind, &'a str),
    Group(Span, ExpressionStop),
    Negate(Span),
    Call(Span, CallHead),
}

struct ContextEntryFrame<'a> {
    raw: &'a str,
    key: Span,
    previous_direct: Option<usize>,
}

struct ContextFrame<'a> {
    open: Span,
    entries: Vec<ContextEntry>,
    height: u32,
    key: ContextEntryFrame<'a>,
}

enum TailProgress {
    Finished(Expr),
    Filter(Expr),
    Infix {
        left: Expr,
        infix: Infix,
        token: Span,
        binding: u8,
    },
}

enum ConditionalPhase {
    Condition,
    True(Box<Expr>),
    False(Box<Expr>, Box<Expr>),
}

enum CallHead {
    Builtin(Builtin, Arc<str>),
    Conversion(Conversion),
    Invocation {
        callee: Callee,
        operation: Arc<str>,
        token: Span,
        function: Option<usize>,
    },
}

enum IterationPhase<'a> {
    Source(&'a str),
    End(&'a str, Box<Expr>),
    Body(IterationHeader),
}

enum PendingHead<'a> {
    Function {
        start: Span,
        arity: usize,
    },
    Filter(Box<Expr>, Span, FilterItems),
    Conditional(Span, ConditionalPhase),
    Infix {
        left: Box<Expr>,
        infix: Infix,
        token: Span,
        previous: Option<(usize, Span)>,
    },
    Context(ContextFrame<'a>),
    List {
        open: Span,
        items: Vec<Expr>,
        height: u32,
    },
    Iteration(Span, IterationKind, IterationPhase<'a>),
    Arguments {
        span: Span,
        head: CallHead,
        args: Vec<Expr>,
        labels: Vec<Label>,
        height: u32,
    },
    Group(Span, ExpressionStop),
    Negate(Span),
}

enum Resume<'a> {
    Complete(Expr),
    ParseChild {
        head: PendingHead<'a>,
        stop: Option<ExpressionStop>,
    },
}

struct ExpressionFrame<'a> {
    head: PendingHead<'a>,
    precedence: u8,
    previous_stop: Option<(usize, ExpressionStop)>,
}

impl<'a> Parser<'a> {
    pub(super) fn expression(&mut self) -> Result<Expr, Diagnostic> {
        let mut pending = Vec::new();
        let mut precedence = 1;
        'next: loop {
            let head = self.expression_head()?;
            let left = match head {
                Head::Ready(left) => left,
                Head::Call(callee, head) => {
                    self.bump();
                    if self.call_args_at_close() {
                        let close = self.close_call_args()?;
                        self.finish_call_head(callee, head, Vec::new(), &[], close, 1)?
                    } else {
                        let labels = self.argument_label().into_iter().collect();
                        let previous_stop = self
                            .expression_stop
                            .replace((pending.len() + 1, ExpressionStop::Nested));
                        pending.push(ExpressionFrame {
                            head: PendingHead::Arguments {
                                span: callee,
                                head,
                                args: Vec::new(),
                                labels,
                                height: 1,
                            },
                            precedence,
                            previous_stop,
                        });
                        precedence = 1;
                        continue 'next;
                    }
                }
                Head::Function(start) => {
                    if self.direct_function != Some(start.start) {
                        return Err(FunctionRestriction::OutermostContext.diagnostic(start));
                    }
                    self.first_top_function.get_or_insert(start);
                    if !matches!(self.current().kind, TokenKind::Open) {
                        return Err(self.unexpected_token(self.current()));
                    }
                    self.bump();

                    let bindings = self.function_formals()?;
                    let arity = bindings.len();
                    self.push_scope(bindings);
                    pending.push(ExpressionFrame {
                        head: PendingHead::Function { start, arity },
                        precedence,
                        previous_stop: self.expression_stop,
                    });
                    precedence = 1;
                    continue 'next;
                }
                Head::Conditional(start) => {
                    let previous_stop = self
                        .expression_stop
                        .replace((pending.len() + 1, ExpressionStop::Nested));
                    pending.push(ExpressionFrame {
                        head: PendingHead::Conditional(start, ConditionalPhase::Condition),
                        precedence,
                        previous_stop,
                    });
                    precedence = 1;
                    continue 'next;
                }
                Head::Context(open) => {
                    self.push_scope(LocalScope::default());
                    if matches!(self.current().kind, TokenKind::CloseContext) {
                        self.finish_context_frame(open, Vec::new(), 1)?
                    } else {
                        let key = self.begin_context_frame_entry(open)?;
                        let previous_stop = self
                            .expression_stop
                            .replace((pending.len() + 1, ExpressionStop::Nested));
                        pending.push(ExpressionFrame {
                            head: PendingHead::Context(ContextFrame {
                                open,
                                entries: Vec::new(),
                                height: 1,
                                key,
                            }),
                            precedence,
                            previous_stop,
                        });
                        precedence = 1;
                        continue 'next;
                    }
                }
                Head::List(open) => {
                    if matches!(self.current().kind, TokenKind::CloseList) {
                        let close = self.bump();
                        self.finish_node(
                            open.join(close.span),
                            open,
                            ExprKind::List(Vec::new()),
                            1,
                        )?
                    } else {
                        let previous_stop = self
                            .expression_stop
                            .replace((pending.len() + 1, ExpressionStop::Range(open)));
                        pending.push(ExpressionFrame {
                            head: PendingHead::List {
                                open,
                                items: Vec::new(),
                                height: 1,
                            },
                            precedence,
                            previous_stop,
                        });
                        precedence = 1;
                        continue 'next;
                    }
                }
                Head::Iteration(start, kind, name) => {
                    let previous_stop = self
                        .expression_stop
                        .replace((pending.len() + 1, ExpressionStop::Iterator));
                    pending.push(ExpressionFrame {
                        head: PendingHead::Iteration(start, kind, IterationPhase::Source(name)),
                        precedence,
                        previous_stop,
                    });
                    precedence = 1;
                    continue 'next;
                }
                Head::Group(span, role) => {
                    let previous_stop = self.expression_stop.replace((pending.len() + 1, role));
                    pending.push(ExpressionFrame {
                        head: PendingHead::Group(span, role),
                        precedence,
                        previous_stop,
                    });
                    precedence = 1;
                    continue 'next;
                }
                Head::Negate(span) => {
                    pending.push(ExpressionFrame {
                        head: PendingHead::Negate(span),
                        precedence,
                        previous_stop: self.expression_stop,
                    });
                    precedence = 7;
                    continue 'next;
                }
            };
            let mut lhs = left;
            loop {
                let complete = match self.tail_until_invocation(lhs, precedence)? {
                    TailProgress::Finished(complete) => complete,
                    TailProgress::Infix {
                        left,
                        infix,
                        token,
                        binding,
                    } => {
                        let begin = self.current();
                        let previous = self.membership_group;
                        if matches!(infix, Infix::Membership)
                            && matches!(begin.kind, TokenKind::Open)
                        {
                            self.membership_group = Some((begin.span.start, token));
                        }

                        pending.push(ExpressionFrame {
                            head: PendingHead::Infix {
                                left: Box::new(left),
                                infix,
                                token,
                                previous,
                            },
                            precedence,
                            previous_stop: self.expression_stop,
                        });
                        precedence = binding + 1;
                        continue 'next;
                    }
                    TailProgress::Filter(receiver) => {
                        let open = self.bump().span;
                        self.push_scope(LocalScope::default());
                        let previous_items = self.filter_items.enter(self.scopes.len());
                        let previous_stop = self
                            .expression_stop
                            .replace((pending.len() + 1, ExpressionStop::Nested));

                        pending.push(ExpressionFrame {
                            head: PendingHead::Filter(Box::new(receiver), open, previous_items),
                            precedence,
                            previous_stop,
                        });
                        precedence = 1;
                        continue 'next;
                    }
                };
                let Some(frame) = pending.pop() else {
                    return Ok(complete);
                };
                self.expression_stop = frame.previous_stop;
                match self.resume_expression(frame.head, complete)? {
                    Resume::Complete(expr) => {
                        lhs = expr;
                        precedence = frame.precedence;
                    }
                    Resume::ParseChild { head, stop } => {
                        // The parent frame just freed this stack slot. Only
                        // the child changes; the parent's context is retained.
                        pending.push(ExpressionFrame {
                            head,
                            precedence: frame.precedence,
                            previous_stop: frame.previous_stop,
                        });
                        precedence = 1;
                        if let Some(stop) = stop {
                            self.expression_stop = Some((pending.len(), stop));
                        }
                        continue 'next;
                    }
                }
            }
        }
    }

    fn resume_expression(
        &mut self,
        head: PendingHead<'a>,
        mut complete: Expr,
    ) -> Result<Resume<'a>, Diagnostic> {
        use Resume::{Complete, ParseChild};

        let step = match head {
            PendingHead::Iteration(start, kind, IterationPhase::Source(name)) => {
                if matches!(self.current().kind, TokenKind::DotDot) {
                    if kind != IterationKind::For {
                        return Err(super::syntax(
                            self.current().span,
                            "a quantified iteration source must be an expression",
                        ));
                    }
                    self.bump();
                    ParseChild {
                        head: PendingHead::Iteration(
                            start,
                            kind,
                            IterationPhase::End(name, Box::new(complete)),
                        ),
                        stop: Some(ExpressionStop::Iterator),
                    }
                } else {
                    let header =
                        self.finish_iteration_header(kind, name, Box::new(complete), None)?;
                    ParseChild {
                        head: PendingHead::Iteration(start, kind, IterationPhase::Body(header)),
                        stop: None,
                    }
                }
            }
            PendingHead::Iteration(start, kind, IterationPhase::End(name, source)) => {
                let header =
                    self.finish_iteration_header(kind, name, source, Some(Box::new(complete)))?;
                ParseChild {
                    head: PendingHead::Iteration(start, kind, IterationPhase::Body(header)),
                    stop: None,
                }
            }
            PendingHead::Iteration(start, kind, IterationPhase::Body(header)) => {
                self.scopes.pop();
                Complete(self.finish_iteration(start, kind, header.source, header.end, complete)?)
            }
            PendingHead::Conditional(start, ConditionalPhase::Condition) => {
                self.expect_word("then")?;
                ParseChild {
                    head: PendingHead::Conditional(
                        start,
                        ConditionalPhase::True(Box::new(complete)),
                    ),
                    stop: Some(ExpressionStop::Nested),
                }
            }
            PendingHead::Conditional(start, ConditionalPhase::True(condition)) => {
                self.expect_word("else")?;
                ParseChild {
                    head: PendingHead::Conditional(
                        start,
                        ConditionalPhase::False(condition, Box::new(complete)),
                    ),
                    stop: None,
                }
            }
            PendingHead::Conditional(start, ConditionalPhase::False(condition, when_true)) => {
                Complete(self.finish_conditional(start, condition, when_true, complete)?)
            }
            PendingHead::Context(mut context) => {
                self.direct_function = context.key.previous_direct;
                self.store_context_frame_entry(&mut context, complete);
                let comma = matches!(self.current().kind, TokenKind::Comma);
                if comma {
                    self.bump();
                }
                if comma && !matches!(self.current().kind, TokenKind::CloseContext) {
                    context.key = self.begin_context_frame_entry(context.open)?;
                    ParseChild {
                        head: PendingHead::Context(context),
                        stop: Some(ExpressionStop::Nested),
                    }
                } else {
                    Complete(self.finish_context_frame(
                        context.open,
                        context.entries,
                        context.height,
                    )?)
                }
            }
            PendingHead::List {
                open,
                mut items,
                mut height,
            } => {
                if self.list_item(open, complete, &mut items, &mut height)? {
                    ParseChild {
                        head: PendingHead::List {
                            open,
                            items,
                            height,
                        },
                        stop: Some(ExpressionStop::Nested),
                    }
                } else {
                    let close = self.bump();
                    if !matches!(close.kind, TokenKind::CloseList) {
                        return Err(self.unexpected_token(close));
                    }
                    Complete(self.finish_node(
                        open.join(close.span),
                        open,
                        ExprKind::List(items),
                        height,
                    )?)
                }
            }
            PendingHead::Arguments {
                span,
                head,
                mut args,
                mut labels,
                height,
            } => {
                let height = height.max(1 + complete.height);

                args.push(complete);
                if self.advance_call_args() {
                    const MIXED: &str = "a call cannot mix positional and named arguments";
                    match self.argument_label() {
                        Some(label) if labels.is_empty() => {
                            return Err(super::syntax(self.label_colon(&label), MIXED));
                        }
                        Some(label) => labels.push(label),
                        None if labels.is_empty() => {}
                        None => return Err(super::syntax(self.current().span, MIXED)),
                    }
                    ParseChild {
                        head: PendingHead::Arguments {
                            span,
                            head,
                            args,
                            labels,
                            height,
                        },
                        stop: Some(ExpressionStop::Nested),
                    }
                } else {
                    let close = self.close_call_args()?;
                    Complete(self.finish_call_head(span, head, args, &labels, close, height)?)
                }
            }
            PendingHead::Group(span, role) => {
                let token = self.current();
                if let Some(error) = self.owner_stop(role, token) {
                    return Err(error);
                }
                if !matches!(token.kind, TokenKind::Close) {
                    return Err(self.unexpected_token(self.current()));
                }
                let close = self.bump();
                complete.span = span.join(close.span);
                Complete(complete)
            }
            PendingHead::Negate(start) => {
                let span = start.join(complete.span);
                let height = complete.height + 1;
                Complete(self.finish_node(
                    span,
                    start,
                    ExprKind::Negate(Box::new(complete)),
                    height,
                )?)
            }
            PendingHead::Function { start, arity } => {
                Complete(self.finish_function_scope(start, arity, complete)?)
            }
            PendingHead::Filter(receiver, open, previous_items) => {
                self.scopes.pop();
                let uses_item = std::mem::replace(&mut self.filter_items, previous_items).used();
                Complete(self.finish_filter(receiver, complete, uses_item, open)?)
            }
            PendingHead::Infix {
                left,
                infix,
                token,
                previous,
            } => {
                self.membership_group = previous;
                Complete(self.infix_tail(left, infix, token, complete)?)
            }
        };
        Ok(step)
    }

    fn tail_until_invocation(
        &mut self,
        mut left: Expr,
        precedence: u8,
    ) -> Result<TailProgress, Diagnostic> {
        let mut shape = match &left.kind {
            ExprKind::Host(slot, _) => self.shapes.get(*slot),
            _ => None,
        };
        loop {
            let action = self.tail_action(precedence)?;
            // A leading context is allowed alone or beneath one member
            // selection. Only an actual suffix can invalidate that position.
            if let Some(span) = self.first_top_function {
                let is_top = |node: &Expr| {
                    Some(node.token_start as usize) == self.top_context
                        && matches!(node.kind, ExprKind::Context(..))
                };
                let top_member = matches!(&left.kind, ExprKind::Member(base, _) if is_top(base));
                if !matches!(action, TailAction::Stop)
                    && (top_member || is_top(&left) && !matches!(action, TailAction::Member))
                {
                    return Err(FunctionRestriction::OutermostContext.diagnostic(span));
                }
            }
            match action {
                TailAction::Stop => return Ok(TailProgress::Finished(left)),
                TailAction::Call => {
                    return Err(super::unsupported(
                        left.span,
                        "callees must be bare builtin, host or prior-entry function names",
                    ));
                }
                TailAction::Filter => return Ok(TailProgress::Filter(left)),
                TailAction::Member => (left, shape) = self.member_tail(left, shape)?,
                TailAction::Between => {
                    let token = self.bump().span;
                    return Err(super::excluded_between(token));
                }
                TailAction::Instance => {
                    shape = None;
                    let token = self.bump().span;
                    left = self.instance_tail(left, token)?;
                }
                TailAction::Infix(infix, binding) => {
                    let token = self.bump().span;
                    return Ok(TailProgress::Infix {
                        left,
                        infix,
                        token,
                        binding,
                    });
                }
            }
        }
    }

    fn expression_head(&mut self) -> Result<Head<'a>, Diagnostic> {
        let token = self.current();
        if let Some(error) = primary_exclusion(token) {
            return Err(error);
        }
        if matches!(token.kind, TokenKind::Word("if")) {
            let start = self.bump().span;
            Ok(Head::Conditional(start))
        } else if matches!(token.kind, TokenKind::Word("function")) {
            Ok(Head::Function(self.bump().span))
        } else if matches!(token.kind, TokenKind::OpenContext) {
            Ok(Head::Context(self.bump().span))
        } else if matches!(token.kind, TokenKind::OpenList) {
            Ok(Head::List(self.bump().span))
        } else if let Some(kind) = match token.kind {
            TokenKind::Word("for") => Some(IterationKind::For),
            TokenKind::Word("some") => Some(IterationKind::Some),
            TokenKind::Word("every") => Some(IterationKind::Every),
            _ => None,
        } {
            let start = self.bump().span;
            let name = self.iteration_binder()?;
            Ok(Head::Iteration(start, kind, name))
        } else if matches!(token.kind, TokenKind::Open) {
            let span = self.bump().span;
            let membership = self
                .membership_group
                .filter(|(open, _)| *open == span.start)
                .map(|(_, op)| op);
            Ok(Head::Group(
                span,
                ExpressionStop::Group {
                    open: span,
                    membership,
                },
            ))
        } else if matches!(token.kind, TokenKind::Operator(Op::Minus)) {
            Ok(Head::Negate(self.bump().span))
        } else if let TokenKind::Word(name) = token.kind
            && !keyword(name)
        {
            self.bump();
            match self.prepare_reference(name, token.span)? {
                ReferenceAction::Finished(expr) => Ok(Head::Ready(expr)),
                ReferenceAction::Invocation(callee, function) => {
                    let span = callee.span;
                    let operation = Arc::from(&self.source[span.start..span.end]);
                    let token = self.current().span;
                    Ok(Head::Call(
                        span,
                        CallHead::Invocation {
                            callee,
                            operation,
                            token,
                            function,
                        },
                    ))
                }
                ReferenceAction::Conversion { span, conversion } => {
                    Ok(Head::Call(span, CallHead::Conversion(conversion)))
                }
                ReferenceAction::Builtin { name, full } => {
                    let operation = self.start_builtin_call(full);
                    Ok(Head::Call(full, CallHead::Builtin(name, operation)))
                }
            }
        } else {
            self.atom().map(Head::Ready)
        }
    }

    fn finish_call_head(
        &mut self,
        span: Span,
        head: CallHead,
        args: Vec<Expr>,
        labels: &[Label],
        close: Span,
        height: u32,
    ) -> Result<Expr, Diagnostic> {
        let named = if labels.is_empty() {
            None
        } else {
            Some(Box::new(match &head {
                CallHead::Builtin(name, _) => {
                    self.builtin_arguments(labels, NamedForms::of_builtin(*name))?
                }
                CallHead::Conversion(conversion) => {
                    self.builtin_arguments(labels, NamedForms::of_conversion(*conversion))?
                }
                CallHead::Invocation {
                    function: Some(function),
                    ..
                } => {
                    let formals = &self.functions[*function];
                    self.function_arguments(labels, formals.len(), |name| {
                        formals.get(name).map(|formal| formal.slot)
                    })?
                }
                CallHead::Invocation { callee, .. } => {
                    let CalleeKind::Host(slot) = callee.kind else {
                        unreachable!("a source function call has its formals")
                    };
                    let host = &self.callbacks[slot];
                    self.function_arguments(labels, host.parameters.len(), |name| {
                        host.parameter(name)
                    })?
                }
            }))
        };
        let args = Arguments {
            exprs: args.into_boxed_slice(),
            named,
        };
        match head {
            CallHead::Invocation {
                callee,
                operation,
                token,
                ..
            } => self.finish_invocation(callee, args, operation, token, close, height.max(2)),
            CallHead::Builtin(name, operation) => {
                self.finish_builtin_call(name, span, operation, args, close, height)
            }
            CallHead::Conversion(conversion) => self.finish_node(
                span.join(close),
                span,
                ExprKind::Conversion(conversion, args),
                height,
            ),
        }
    }

    fn begin_context_frame_entry(
        &mut self,
        open: Span,
    ) -> Result<ContextEntryFrame<'a>, Diagnostic> {
        let (raw, key) = self.context_key()?;
        let direct = Some(open.start) == self.top_context
            && matches!(self.current().kind, TokenKind::Word("function"));
        let previous_direct = self.direct_function;
        self.direct_function = direct.then_some(self.current().span.start);
        Ok(ContextEntryFrame {
            raw,
            key,
            previous_direct,
        })
    }

    fn store_context_frame_entry(&mut self, ctx: &mut ContextFrame<'a>, value: Expr) {
        let key = &ctx.key;
        // A function is accepted only as the direct value of an entry, so
        // the formals recorded last belong to this value.
        let function =
            matches!(value.kind, ExprKind::Function(..)).then(|| self.functions.len() - 1);
        ctx.height = ctx.height.max(1 + value.height);
        let scope = self.scopes.last_mut().expect("context scope");

        let duplicate = scope
            .insert(
                key.raw,
                LocalBinding {
                    slot: ctx.entries.len(),
                    function,
                },
            )
            .is_some();

        ctx.entries.push(ContextEntry {
            key: Arc::from(key.raw),
            span: key.key,
            value,
            duplicate,
        });
    }

    fn finish_context_frame(
        &mut self,
        open: Span,
        entries: Vec<ContextEntry>,
        height: u32,
    ) -> Result<Expr, Diagnostic> {
        let close = self.bump();
        if !matches!(close.kind, TokenKind::CloseContext) {
            return Err(self.unexpected_token(close));
        }
        let result = self.finish_node(
            open.join(close.span),
            open,
            ExprKind::Context(entries),
            height,
        );
        self.scopes.pop();
        result
    }
}
