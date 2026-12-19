// SPDX-License-Identifier: Apache-2.0
mod entry;

use super::{ast::*, forms::NamedForms, names::*, token::*};
use crate::{
    Diagnostic, Span,
    logic_truth::LogicalOp,
    number::literal::{self, TextStyle},
};
use std::sync::Arc;

const MAX_AST_DEPTH: u32 = 128;
const AST_LIMIT_MESSAGE: &str = "syntax tree exceeds the depth bound";
const UNKNOWN_PARAMETER: &str = "the function has no parameter with this name";

impl ReferenceName {
    fn reference(self, span: Span, called: bool) -> Result<ReferenceAction, Diagnostic> {
        match self {
            Self::Builtin(name) if called => Ok(ReferenceAction::Builtin { name, full: span }),
            Self::Conversion(conversion) if called => {
                Ok(ReferenceAction::Conversion { span, conversion })
            }
            Self::Builtin(_) | Self::Conversion(_) => {
                Err(BareReferenceRestriction::RequiresCall.diagnostic(span))
            }
            Self::Excluded(rule) => Err(rule.diagnostic(span)),
            Self::ExcludedMultiword(rule) => Err(if called {
                unsupported(span, "excluded multiword builtin call")
            } else if let Some(rule) = rule {
                rule.diagnostic(span)
            } else {
                unsupported(span, "excluded multiword builtin name")
            }),
        }
    }
}

#[derive(Clone, Copy)]
struct LocalBinding {
    slot: usize,
    /// The index of a source function's formals in `Parser::functions`.
    function: Option<usize>,
}

/// The name tokens that an argument writes before its colon.
struct Label {
    start: usize,
    parts: usize,
}

// Slots remain source ordered; only this small name index is key ordered.
#[derive(Default)]
struct LocalScope<'a>(Vec<(&'a str, LocalBinding)>);

impl<'a> LocalScope<'a> {
    fn len(&self) -> usize {
        self.0.len()
    }

    fn find(&self, name: &str) -> Result<usize, usize> {
        find_ordered_name(self.0.len(), |mid| self.0[mid].0.cmp(name))
    }

    fn get(&self, name: &str) -> Option<&LocalBinding> {
        self.find(name).ok().map(|index| &self.0[index].1)
    }

    fn insert(&mut self, name: &'a str, value: LocalBinding) -> Option<LocalBinding> {
        match self.find(name) {
            Ok(index) => Some(std::mem::replace(&mut self.0[index].1, value)),
            Err(index) => {
                self.insert_at(index, name, value);
                None
            }
        }
    }

    fn insert_at(&mut self, index: usize, name: &'a str, value: LocalBinding) {
        self.0.insert(index, (name, value));
    }
}

// The same halving search serves all parser name indexes.
fn find_ordered_name(
    count: usize,
    compare: impl Fn(usize) -> std::cmp::Ordering,
) -> Result<usize, usize> {
    let mut left = 0;
    let mut right = count;
    while left < right {
        let mid = left + (right - left) / 2;
        match compare(mid) {
            std::cmp::Ordering::Less => left = mid + 1,
            std::cmp::Ordering::Greater => right = mid,
            std::cmp::Ordering::Equal => return Ok(mid),
        }
    }
    Err(left)
}

fn excluded_descendant(span: Span) -> Diagnostic {
    unsupported(span, "descendant is outside the FEEL subset")
}

fn excluded_between(span: Span) -> Diagnostic {
    unsupported(span, "this subset does not support between")
}

fn is_identifier_token(token: TokenKind<'_>) -> bool {
    matches!(token, TokenKind::Word(name) if !keyword(name))
}

fn primary_exclusion(token: Token<'_>) -> Option<Diagnostic> {
    match token.kind {
        TokenKind::CloseList => Some(excluded_range(token.span)),
        TokenKind::Operator(Op::Eq | Op::Ne | Op::Lt | Op::Le | Op::Gt | Op::Ge) => {
            Some(unsupported(
                token.span,
                "comparison unary tests are outside the FEEL subset",
            ))
        }
        _ => None,
    }
}

#[derive(Clone, Copy)]
enum ExpressionStop {
    Range(Span),
    Group {
        open: Span,
        membership: Option<Span>,
    },
    Iterator,
    Nested,
}

#[derive(Clone, Copy)]
enum Infix {
    Logical(LogicalOp),
    Membership,
    Operator(Op),
}

enum TailAction {
    Stop,
    Filter,
    Call,
    Member,
    Between,
    Instance,
    Infix(Infix, u8),
}

enum ReferenceAction {
    Finished(Expr),
    Conversion { span: Span, conversion: Conversion },
    Builtin { name: Builtin, full: Span },
    Invocation(Callee, Option<usize>),
}

enum FunctionRestriction {
    OutermostContext,
    ReturnedDeclaration,
}

impl FunctionRestriction {
    fn diagnostic(self, span: Span) -> Diagnostic {
        let message = match self {
            Self::OutermostContext => "a source function must be declared in the outermost context",
            Self::ReturnedDeclaration => {
                "a source function declaration cannot be the returned value"
            }
        };
        unsupported(span, message)
    }
}

struct IterationHeader {
    source: Box<Expr>,
    end: Option<Box<Expr>>,
}

struct Parser<'a> {
    source: &'a str,
    tokens: CompileTokens<'a>,
    cursor: usize,
    scopes: Vec<LocalScope<'a>>,
    functions: Vec<LocalScope<'a>>,
    top_context: Option<usize>,
    leading_groups: bool,
    expression_stop: Option<(usize, ExpressionStop)>,
    membership_group: Option<(usize, Span)>,
    direct_function: Option<usize>,
    first_top_function: Option<Span>,
    declarations: &'a [Arc<str>],
    shapes: &'a [crate::Shape],
    callbacks: &'a [crate::host_callbacks::ValidHostFunction],
    filter_items: FilterItems,
}

#[derive(Clone, Copy)]
enum FilterItems {
    Outside,
    Single { used: bool, depth: usize },
    Nested,
}

impl FilterItems {
    fn enter(&mut self, depth: usize) -> Self {
        let previous = *self;
        *self = match previous {
            Self::Outside => Self::Single { used: false, depth },
            Self::Single { .. } | Self::Nested => Self::Nested,
        };
        previous
    }

    fn used(self) -> bool {
        matches!(self, Self::Single { used: true, .. })
    }
}

impl<'a> Parser<'a> {
    fn peek(&self, offset: usize) -> Token<'a> {
        self.tokens.read(self.cursor + offset)
    }

    fn current(&self) -> Token<'a> {
        self.peek(0)
    }

    fn bump(&mut self) -> Token<'a> {
        let token = self.current();
        if self.leading_groups && !matches!(token.kind, TokenKind::Open) {
            self.leading_groups = false;
            if matches!(token.kind, TokenKind::OpenContext) {
                self.top_context = Some(token.span.start);
            }
        }
        if !matches!(token.kind, TokenKind::Eof) {
            self.cursor += 1;
        }
        token
    }

    fn owner_stop(&self, owner: ExpressionStop, token: Token<'_>) -> Option<Diagnostic> {
        match (owner, token.kind) {
            (
                ExpressionStop::Range(open) | ExpressionStop::Group { open, .. },
                TokenKind::DotDot,
            ) => Some(excluded_range(open)),
            (
                ExpressionStop::Group {
                    membership: Some(op),
                    ..
                },
                TokenKind::Comma,
            ) => Some(unsupported(
                op,
                "this subset does not support comma alternatives in membership",
            )),
            (ExpressionStop::Iterator, TokenKind::Comma) => Some(unsupported(
                token.span,
                "multiple iterator bindings are outside the FEEL subset",
            )),
            _ => None,
        }
    }

    fn push_scope(&mut self, scope: LocalScope<'a>) {
        self.scopes.push(scope);
    }

    fn finish_conditional(
        &mut self,
        start: Span,
        condition: Box<Expr>,
        when_true: Box<Expr>,
        otherwise: Expr,
    ) -> Result<Expr, Diagnostic> {
        let span = start.join(otherwise.span);
        let height = 1 + condition.height.max(when_true.height).max(otherwise.height);

        self.finish_node(
            span,
            start,
            ExprKind::If(condition, when_true, Box::new(otherwise)),
            height,
        )
    }

    fn finish_iteration_header(
        &mut self,
        kind: IterationKind,
        name: &'a str,
        source: Box<Expr>,
        end: Option<Box<Expr>>,
    ) -> Result<IterationHeader, Diagnostic> {
        if matches!(self.current().kind, TokenKind::Comma) {
            return Err(Diagnostic::new(
                self.current().span,
                "SUBSET_UNSUPPORTED",
                "multiple iterator bindings are outside the FEEL subset",
            ));
        }

        self.expect_word(if kind == IterationKind::For {
            "return"
        } else {
            "satisfies"
        })?;
        self.push_scope(LocalScope(vec![(
            name,
            LocalBinding {
                slot: 0,
                function: None,
            },
        )]));
        Ok(IterationHeader { source, end })
    }

    fn iteration_binder(&mut self) -> Result<&'a str, Diagnostic> {
        let binder = self.bump();
        let (name, span, _) =
            self.definition_name(binder, |kind| matches!(kind, TokenKind::Word("in")))?;
        if span != binder.span || !matches!(binder.kind, TokenKind::Word(_)) {
            return Err(unsupported(span, "iterator binder must be an identifier"));
        }
        let reserved = || unsupported(binder.span, "a reserved identifier cannot be declared");
        self.expect_word("in")?;
        if reserved_definition(name) {
            return Err(reserved());
        }
        if matches!(self.current().kind, TokenKind::Word("return" | "satisfies")) {
            return Err(self.unexpected_token(self.current()));
        }
        Ok(name)
    }

    fn finish_iteration(
        &mut self,
        start: Span,
        kind: IterationKind,
        source: Box<Expr>,
        end: Option<Box<Expr>>,
        body: Expr,
    ) -> Result<Expr, Diagnostic> {
        let body = Box::new(body);
        let height = 1 + source
            .height
            .max(end.as_ref().map_or(0, |value| value.height))
            .max(body.height);
        self.finish_node(
            start.join(body.span),
            start,
            ExprKind::Iteration(kind, IterationBinding { source, end }, body),
            height,
        )
    }

    fn expect_word(&mut self, keyword: &str) -> Result<(), Diagnostic> {
        if !matches!(self.current().kind, TokenKind::Word(word) if word == keyword) {
            return Err(self.unexpected_token(self.current()));
        }
        self.bump();
        Ok(())
    }

    fn leaf(span: Span, kind: ExprKind) -> Expr {
        Self::expression_node(span, span, kind, 1)
    }

    fn finish_node(
        &self,
        span: Span,
        token: Span,
        kind: ExprKind,
        height: u32,
    ) -> Result<Expr, Diagnostic> {
        if height > MAX_AST_DEPTH {
            return Err(limit(span, AST_LIMIT_MESSAGE));
        }
        Ok(Self::expression_node(span, token, kind, height))
    }

    fn expression_node(span: Span, token: Span, kind: ExprKind, height: u32) -> Expr {
        Expr {
            span,
            kind,
            height,
            token_start: u32::try_from(token.start).expect("source is bounded"),
            token_end: u32::try_from(token.end).expect("source is bounded"),
        }
    }

    fn finish_function_scope(
        &mut self,
        start: Span,
        arity: usize,
        body: Expr,
    ) -> Result<Expr, Diagnostic> {
        let formals = self.scopes.pop().expect("function scope");
        self.functions.push(formals);

        let span = start.join(body.span);
        let height = body.height + 1;
        self.finish_node(
            span,
            start,
            ExprKind::Function(arity, Box::new(body)),
            height,
        )
    }

    fn function_formals(&mut self) -> Result<LocalScope<'a>, Diagnostic> {
        let mut formals = LocalScope::default();
        if !matches!(self.current().kind, TokenKind::Close) {
            loop {
                let formal = self.bump();
                let (name, span, stop) = self.definition_name(formal, |kind| {
                    matches!(kind, TokenKind::Comma | TokenKind::Close | TokenKind::Colon)
                })?;
                if matches!(stop.kind, TokenKind::Colon) {
                    return Err(unsupported(
                        stop.span,
                        "this subset does not support parameter type annotations",
                    ));
                }
                if span != formal.span || !matches!(formal.kind, TokenKind::Word(_)) {
                    return Err(unsupported(
                        span,
                        "formal parameter names must be identifiers",
                    ));
                }
                if reserved_definition(name) {
                    return Err(Diagnostic::new(
                        span,
                        "SUBSET_UNSUPPORTED",
                        "a reserved identifier cannot be declared",
                    ));
                }

                let position = match formals.find(name) {
                    Ok(_) => {
                        return Err(syntax(span, "a parameter name was declared more than once"));
                    }
                    Err(position) => position,
                };
                formals.insert_at(
                    position,
                    name,
                    LocalBinding {
                        slot: formals.len(),
                        function: None,
                    },
                );
                if !matches!(self.current().kind, TokenKind::Comma) {
                    break;
                }
                self.bump();
                if matches!(self.current().kind, TokenKind::Close) {
                    break;
                }
            }
        }
        if !matches!(self.current().kind, TokenKind::Close) {
            return Err(self.unexpected_token(self.current()));
        }
        self.bump();
        if matches!(self.current().kind, TokenKind::Word("external")) {
            return Err(Diagnostic::new(
                self.current().span,
                "SUBSET_UNSUPPORTED",
                "this subset does not support external function definitions",
            ));
        }
        Ok(formals)
    }

    fn finish_invocation(
        &mut self,
        callee: Callee,
        args: Arguments,
        operation: Arc<str>,
        token: Span,
        close: Span,
        height: u32,
    ) -> Result<Expr, Diagnostic> {
        self.finish_node(
            callee.span.join(close),
            token,
            ExprKind::Call(callee, args, operation),
            height,
        )
    }

    fn call_args_at_close(&self) -> bool {
        matches!(self.current().kind, TokenKind::Close)
    }

    fn advance_call_args(&mut self) -> bool {
        if !matches!(self.current().kind, TokenKind::Comma) {
            return false;
        }
        self.bump();
        !self.call_args_at_close()
    }

    fn close_call_args(&mut self) -> Result<Span, Diagnostic> {
        if !matches!(self.current().kind, TokenKind::Close) {
            return Err(self.unexpected_token(self.current()));
        }
        Ok(self.bump().span)
    }

    /// An argument that starts with a name followed by a colon is named.
    fn argument_label(&mut self) -> Option<Label> {
        if !is_identifier_token(self.current().kind) {
            return None;
        }
        let mut parts = 1;
        loop {
            match self.peek(parts).kind {
                TokenKind::Word(word) if !keyword(word) => parts += 1,
                TokenKind::Number(_) => parts += 1,
                TokenKind::Colon => break,
                _ => return None,
            }
        }
        let label = Label {
            start: self.cursor,
            parts,
        };
        self.cursor += parts + 1;
        Some(label)
    }

    fn label_span(&self, label: &Label) -> Span {
        self.tokens.read(label.start).span
    }

    fn label_colon(&self, label: &Label) -> Span {
        self.tokens.read(label.start + label.parts).span
    }

    fn label_spells(&self, label: &Label, name: &str) -> bool {
        let mut words = name.split(' ');
        (0..label.parts).all(|part| match self.tokens.read(label.start + part).kind {
            TokenKind::Word(word) => words.next() == Some(word),
            _ => false,
        }) && words.next().is_none()
    }

    fn reject_repeated_label<K: Ord>(
        &self,
        written: &mut [(K, usize)],
        labels: &[Label],
    ) -> Result<(), Diagnostic> {
        written.sort_unstable();
        let repeated = written
            .windows(2)
            .filter(|pair| pair[0].0 == pair[1].0)
            .map(|pair| pair[1].1)
            .min();
        match repeated {
            Some(index) => Err(unsupported(
                self.label_span(&labels[index]),
                "a parameter name was written more than once",
            )),
            None => Ok(()),
        }
    }

    fn function_arguments(
        &self,
        labels: &[Label],
        parameters: usize,
        position: impl Fn(&str) -> Option<usize>,
    ) -> Result<NamedArguments, Diagnostic> {
        let mut written = Vec::with_capacity(labels.len());
        for (index, label) in labels.iter().enumerate() {
            let word = match self.tokens.read(label.start).kind {
                TokenKind::Word(word) if label.parts == 1 => Some(word),
                _ => None,
            };
            let position = word
                .and_then(&position)
                .ok_or_else(|| unsupported(self.label_span(label), UNKNOWN_PARAMETER))?;
            written.push((position, index));
        }
        self.reject_repeated_label(&mut written, labels)?;
        let mut positions = vec![0; labels.len()].into_boxed_slice();
        for (position, index) in written {
            positions[index] = position;
        }
        Ok(NamedArguments {
            positions,
            parameters,
            form: 0,
        })
    }

    fn builtin_arguments(
        &self,
        labels: &[Label],
        forms: NamedForms,
    ) -> Result<NamedArguments, Diagnostic> {
        let first = self.label_span(&labels[0]);
        if forms.count() == 0 {
            return Err(unsupported(first, "this function has no named parameters"));
        }
        let mut written = Vec::with_capacity(labels.len());
        for (index, label) in labels.iter().enumerate() {
            let name = (0..forms.count())
                .flat_map(|form| forms.names(form))
                .copied()
                .find(|name| self.label_spells(label, name))
                .ok_or_else(|| unsupported(self.label_span(label), UNKNOWN_PARAMETER))?;
            written.push((name, index));
        }
        self.reject_repeated_label(&mut written, labels)?;

        // The form whose parameters are exactly the written names, or else
        // the only form that has all of them.
        let mut selected = None;
        let mut containing = 0;
        for form in 0..forms.count() {
            let names = forms.names(form);
            if !written.iter().all(|(name, _)| names.contains(name)) {
                continue;
            }
            if names.len() == written.len() {
                (selected, containing) = (Some(form), 1);
                break;
            }
            selected = Some(form);
            containing += 1;
        }
        let Some(form) = selected.filter(|_| containing == 1) else {
            return Err(unsupported(
                first,
                "these parameter names do not select one form of this function",
            ));
        };
        let names = forms.names(form);
        let mut positions = vec![0; labels.len()].into_boxed_slice();
        for (name, index) in written {
            positions[index] = names
                .iter()
                .position(|candidate| *candidate == name)
                .expect("the selected form has every written name");
        }
        Ok(NamedArguments {
            positions,
            parameters: names.len(),
            form,
        })
    }

    fn start_builtin_call(&self, callee: Span) -> Arc<str> {
        Arc::from(&self.source[callee.start..callee.end])
    }

    fn finish_builtin_call(
        &mut self,
        name: Builtin,
        callee: Span,
        operation: Arc<str>,
        args: Arguments,
        close: Span,
        height: u32,
    ) -> Result<Expr, Diagnostic> {
        self.finish_node(
            callee.join(close),
            callee,
            ExprKind::Builtin(name, operation, args),
            height,
        )
    }

    fn bare_name_call_suffix(&self) -> Option<Span> {
        let mut last = None;
        for token in self.tokens.tail(self.cursor) {
            match token.kind {
                TokenKind::Word(word)
                    if !keyword(word) || matches!(word, "null" | "true" | "false") => {}
                TokenKind::Number(_) | TokenKind::NameFragment => {}
                TokenKind::Open => return last,
                _ => return None,
            }
            last = Some(token.span);
        }
        None
    }

    fn prepare_reference(
        &mut self,
        name: &'a str,
        span: Span,
    ) -> Result<ReferenceAction, Diagnostic> {
        let entry = reference_name(name);
        if let Some(ReferenceName::Excluded(rule @ BareReferenceRestriction::HiddenSpecial)) = entry
        {
            return Err(rule.diagnostic(span));
        }
        let boundary = self.current();
        let owner = self.expression_stop.map(|(_, owner)| owner);
        if let Some(error) = owner.and_then(|owner| self.owner_stop(owner, boundary)) {
            return Err(error);
        }

        if matches!(
            entry,
            Some(ReferenceName::Builtin(_) | ReferenceName::Conversion(_))
        ) {
            self.reject_reference_suffix(boundary)?;
        }
        if matches!(
            entry,
            Some(ReferenceName::Excluded(
                BareReferenceRestriction::RequiresDefinition
            ))
        ) && let Some(item) = self.filter_item_reference(span)?
        {
            return Ok(ReferenceAction::Finished(item));
        }
        if matches!(boundary.kind, TokenKind::Word(_))
            && let Some(MultiwordName {
                span: full,
                entry,
                words,
            }) = multiword_name(self.tokens.tail(self.cursor - 1))
        {
            let suffix = self.peek(words - 1);
            if let Some(error) = owner.and_then(|owner| self.owner_stop(owner, suffix)) {
                return Err(error);
            }
            self.reject_reference_suffix(suffix)?;
            self.cursor += words - 1;
            return entry.reference(full, matches!(suffix.kind, TokenKind::Open));
        }

        let called = matches!(boundary.kind, TokenKind::Open);
        if let Some(entry) = entry {
            return entry.reference(span, called);
        }
        self.resolve_plain_reference(name, span, called)
    }

    fn reject_reference_suffix(&self, token: Token<'_>) -> Result<(), Diagnostic> {
        match token.kind {
            TokenKind::DotDotDot => Err(excluded_descendant(token.span)),
            TokenKind::Word("between") => Err(excluded_between(token.span)),
            _ => Ok(()),
        }
    }

    fn filter_item_reference(&mut self, span: Span) -> Result<Option<Expr>, Diagnostic> {
        match &mut self.filter_items {
            FilterItems::Outside => Ok(None),
            FilterItems::Single { used, depth } => {
                *used = true;
                Ok(Some(Self::leaf(
                    span,
                    ExprKind::Local(self.scopes.len() - *depth, 0),
                )))
            }
            FilterItems::Nested => Err(Diagnostic::new(
                span,
                "SUBSET_UNSUPPORTED",
                "implicit item is ambiguous inside nested filters",
            )),
        }
    }

    fn resolve_plain_reference(
        &mut self,
        name: &'a str,
        span: Span,
        called: bool,
    ) -> Result<ReferenceAction, Diagnostic> {
        const MULTIWORD_PRIMARY: &str = "a multiword primary expression must call a builtin";
        let mut local = None;
        for up in 0..self.scopes.len() {
            let scope = &self.scopes[self.scopes.len() - 1 - up];
            if let Some(&binding) = scope.get(name) {
                local = Some((up, binding));
                break;
            }
        }
        if let Some((up, binding)) = local {
            if binding.function.is_some() && !called {
                return Err(BareReferenceRestriction::RequiresCall.diagnostic(span));
            }
            if binding.function.is_none() && called {
                return Err(unsupported(
                    span,
                    "callees must be bare builtin, host or prior-entry function names",
                ));
            }

            return Ok(if binding.function.is_some() {
                ReferenceAction::Invocation(
                    Callee {
                        span,
                        kind: CalleeKind::Local {
                            up,
                            slot: binding.slot,
                        },
                    },
                    binding.function,
                )
            } else {
                ReferenceAction::Finished(Self::leaf(span, ExprKind::Local(up, binding.slot)))
            });
        }
        if let Ok(slot) = find_ordered_name(self.declarations.len(), |index| {
            self.declarations[index].as_ref().cmp(name)
        }) {
            if called {
                return Err(unsupported(
                    span,
                    "callees must be bare builtin, host or prior-entry function names",
                ));
            }

            return Ok(ReferenceAction::Finished(Self::leaf(
                span,
                ExprKind::Host(slot, Arc::clone(&self.declarations[slot])),
            )));
        }
        if let Ok(slot) = find_ordered_name(self.callbacks.len(), |index| {
            self.callbacks[index].name.as_ref().cmp(name)
        }) {
            if !called {
                return Err(BareReferenceRestriction::RequiresCall.diagnostic(span));
            }
            return Ok(ReferenceAction::Invocation(
                Callee {
                    span,
                    kind: CalleeKind::Host(slot),
                },
                None,
            ));
        }
        let (rejected, message) = self
            .bare_name_call_suffix()
            .map_or((span, "bare names require a visible definition"), |last| {
                (span.join(last), MULTIWORD_PRIMARY)
            });
        Err(Diagnostic::new(rejected, "SUBSET_UNSUPPORTED", message))
    }

    fn atom(&mut self) -> Result<Expr, Diagnostic> {
        let token = self.bump();
        match token.kind {
            TokenKind::Number(raw) => {
                let digits = literal::digits(raw, TextStyle::Bare)
                    .map_err(|failure| failure.diagnostic(token.span, raw))?;
                Ok(Self::leaf(
                    token.span,
                    ExprKind::Number(digits.into_number()),
                ))
            }
            TokenKind::Text(index) => {
                let text = self.tokens.take_decoded_text(index);
                Ok(Self::leaf(token.span, ExprKind::Text(text.into())))
            }
            TokenKind::Word("null") => Ok(Self::leaf(token.span, ExprKind::Null)),
            TokenKind::Word("true") => Ok(Self::leaf(token.span, ExprKind::Boolean(true))),
            TokenKind::Word("false") => Ok(Self::leaf(token.span, ExprKind::Boolean(false))),
            TokenKind::Word(name) => Err(syntax(
                token.span,
                format!("the parser cannot accept token {name}"),
            )),
            TokenKind::At => self.temporal_atom(token.span),
            TokenKind::Operator(Op::Plus) => Err(syntax(
                token.span,
                "this subset does not define a unary plus operator",
            )),
            _ => Err(self.unexpected_token(token)),
        }
    }

    fn temporal_atom(&mut self, span: Span) -> Result<Expr, Diagnostic> {
        let literal = self.bump();
        if !matches!(literal.kind, TokenKind::Text(_)) {
            return Err(self.unexpected_token(literal));
        }
        Err(Diagnostic::new(
            span.join(literal.span),
            "SUBSET_UNSUPPORTED",
            "temporal literals are outside the FEEL subset",
        ))
    }

    fn tail_action(&mut self, precedence: u8) -> Result<TailAction, Diagnostic> {
        let token = self.current();
        let infix = |operator, binding| {
            if binding < precedence {
                TailAction::Stop
            } else {
                TailAction::Infix(operator, binding)
            }
        };
        Ok(match token.kind {
            TokenKind::DotDotDot => return Err(excluded_descendant(token.span)),
            TokenKind::OpenList => TailAction::Filter,
            TokenKind::Open => TailAction::Call,
            TokenKind::Dot => TailAction::Member,
            TokenKind::Word("or") => infix(Infix::Logical(LogicalOp::Or), 1),
            TokenKind::Word("and") => infix(Infix::Logical(LogicalOp::And), 2),
            TokenKind::Word("in") => infix(Infix::Membership, 3),
            TokenKind::Word("instance") if precedence <= 3 => TailAction::Instance,
            TokenKind::Word("between") if precedence <= 3 => TailAction::Between,
            TokenKind::Operator(op) => infix(Infix::Operator(op), op.precedence()),
            TokenKind::Word("then" | "else" | "return" | "satisfies" | "instance" | "between") => {
                TailAction::Stop
            }
            TokenKind::Word(s) if keyword(s) => return Err(self.unexpected_token(token)),
            _ => TailAction::Stop,
        })
    }

    fn instance_tail(&mut self, left: Expr, token: Span) -> Result<Expr, Diagnostic> {
        self.expect_word("of")?;
        let (source_type, type_span) = self.source_type()?;

        let span = left.span.join(type_span);
        let height = left.height + 1;

        self.finish_node(
            span,
            token,
            ExprKind::Instance(Box::new(left), source_type),
            height,
        )
    }

    fn infix_tail(
        &mut self,
        left: Box<Expr>,
        infix: Infix,
        token: Span,
        right: Expr,
    ) -> Result<Expr, Diagnostic> {
        let span = left.span.join(right.span);
        let height = left.height.max(right.height) + 1;

        let (left_child, right_child) = (left, Box::new(right));
        let kind = match infix {
            Infix::Logical(op) => ExprKind::Logical(op, left_child, right_child),
            Infix::Membership => ExprKind::Membership(left_child, right_child),
            Infix::Operator(op) => ExprKind::Binary(op, left_child, right_child),
        };
        self.finish_node(span, token, kind, height)
    }

    fn member_tail<'shape>(
        &mut self,
        left: Expr,
        mut shape: Option<&'shape crate::Shape>,
    ) -> Result<(Expr, Option<&'shape crate::Shape>), Diagnostic> {
        let token = self.bump().span;
        let name = self.bump();
        let TokenKind::Word(key) = name.kind else {
            return Err(self.unexpected_token(name));
        };
        if keyword(key) {
            return Err(self.unexpected_token(name));
        }
        if let Some(current) = shape {
            use crate::host_shapes::ShapeMemberError;
            shape = current.member(key).map_err(|error| match error {
                ShapeMemberError::Scalar => Diagnostic::new(
                    name.span,
                    "TYPE_MISMATCH",
                    "the declared scalar shape does not expose members",
                ),
                ShapeMemberError::Absent => Diagnostic::new(
                    name.span,
                    "MISSING_FIELD",
                    "the declared context shape has no field with this name",
                ),
            })?;
        }
        if Some(left.token_start as usize) == self.top_context
            && let ExprKind::Context(entries) = &left.kind
            && entries.iter().any(|entry| {
                entry.key.as_ref() == key
                    && matches!(entry.value.kind, ExprKind::Function(..))
                    && entry.value.span.start == entry.value.token_start as usize
            })
        {
            return Err(FunctionRestriction::ReturnedDeclaration.diagnostic(name.span));
        }
        if matches!(self.current().kind, TokenKind::Word(word) if !keyword(word) || matches!(word, "true" | "false" | "null"))
            || matches!(self.current().kind, TokenKind::Number(_))
        {
            let token = self.current();
            return Err(self.unexpected_token(token));
        }

        let span = left.span.join(name.span);
        let height = left.height + 1;

        let node = self.finish_node(
            span,
            token,
            ExprKind::Member(Box::new(left), Arc::from(key)),
            height,
        )?;
        Ok((node, shape))
    }

    fn source_type(&mut self) -> Result<(SourceType, Span), Diagnostic> {
        let token = self.current();
        let span = token.span;
        let excluded = |at| {
            unsupported(
                at,
                "source types are limited to number, string, boolean, Any and Null",
            )
        };
        let TokenKind::Word(name) = token.kind else {
            return Err(self.unexpected_token(token));
        };
        if name == "function" {
            return Err(excluded(span));
        }
        if keyword(name) && !matches!(name, "range" | "list" | "context") {
            return Err(self.unexpected_token(token));
        }
        let source_type = SourceType::NAMES
            .iter()
            .find_map(|&(candidate, kind)| (name == candidate).then_some(kind));

        let suffix = self.peek(1);
        if matches!(suffix.kind, TokenKind::Dot) {
            self.bump();
            let mut full = span;
            loop {
                self.bump();
                let part = self.current();
                if !is_identifier_token(part.kind) {
                    return Err(self.unexpected_token(part));
                }

                full = full.join(self.bump().span);
                let end = self.current();
                if !matches!(end.kind, TokenKind::Dot) {
                    return Err(excluded(full));
                }
            }
        }
        let source_type = source_type.ok_or_else(|| excluded(span))?;

        if matches!(suffix.kind, TokenKind::Number(_))
            || matches!(suffix.kind, TokenKind::Word(word) if !keyword(word) || matches!(word,"true" | "false" | "null"))
        {
            return Err(excluded(span));
        }
        Ok((source_type, self.bump().span))
    }

    fn boolean_form(mut expression: &Expr) -> bool {
        let mut pending = Vec::new();
        let mut boolean = true;
        loop {
            let leaf = match &expression.kind {
                ExprKind::Boolean(_)
                | ExprKind::Conversion(Conversion::Scalar(ScalarConversion::Not), _)
                | ExprKind::Membership(..)
                | ExprKind::Instance(..)
                | ExprKind::Iteration(IterationKind::Some | IterationKind::Every, _, _)
                | ExprKind::Binary(Op::Eq | Op::Ne | Op::Lt | Op::Le | Op::Gt | Op::Ge, _, _) => {
                    true
                }
                ExprKind::Builtin(operation, _, _) => matches!(
                    operation,
                    Builtin::Regular(RegularBuiltin::Collection(
                        CollectionBuiltin::CollectionRelation(
                            CollectionRelation::Contains | CollectionRelation::Is
                        ) | CollectionBuiltin::String(
                            StringBuiltin::Contains
                                | StringBuiltin::StartsWith
                                | StringBuiltin::EndsWith
                        ) | CollectionBuiltin::Regex(RegexBuiltin::Matches)
                            | CollectionBuiltin::Relation(_)
                    )) | Builtin::Regular(RegularBuiltin::Scalar(
                        ScalarBuiltin::Odd | ScalarBuiltin::Even
                    )) | Builtin::BooleanList(_)
                ),
                ExprKind::Logical(_, left, right) => {
                    pending.push(right.as_ref());
                    expression = left;
                    continue;
                }
                _ => false,
            };
            boolean &= leaf;
            let Some(next) = pending.pop() else {
                return boolean;
            };
            expression = next;
        }
    }

    fn finish_filter(
        &mut self,
        receiver: Box<Expr>,
        selector: Expr,
        uses_item: bool,
        open: Span,
    ) -> Result<Expr, Diagnostic> {
        if !matches!(self.current().kind, TokenKind::CloseList) {
            return Err(self.unexpected_token(self.current()));
        }
        let span = receiver.span.join(self.bump().span);

        if !uses_item && Self::boolean_form(&selector) {
            return Err(unsupported(
                selector.span,
                "a filter condition must use item",
            ));
        }
        let height = receiver.height.max(selector.height) + 1;
        let node = self.finish_node(
            span,
            open,
            ExprKind::Filter(receiver, Box::new(selector), uses_item),
            height,
        )?;
        Ok(node)
    }

    fn list_item(
        &mut self,
        open: Span,
        value: Expr,
        items: &mut Vec<Expr>,
        height: &mut u32,
    ) -> Result<bool, Diagnostic> {
        if items.is_empty() && matches!(self.current().kind, TokenKind::DotDot) {
            return Err(excluded_range(open));
        }
        *height = (*height).max(1 + value.height);

        items.push(value);
        if !matches!(self.current().kind, TokenKind::Comma) {
            return Ok(false);
        }
        self.bump();
        Ok(!matches!(self.current().kind, TokenKind::CloseList))
    }

    fn context_key(&mut self) -> Result<(&'a str, Span), Diagnostic> {
        let key = self.bump();
        if matches!(key.kind, TokenKind::Text(_)) {
            return Err(Diagnostic::new(
                key.span,
                "SUBSET_UNSUPPORTED",
                "this subset requires identifier context keys",
            ));
        }

        let (raw, name_span, _) =
            self.definition_name(key, |kind| matches!(kind, TokenKind::Colon))?;
        self.bump();
        if name_span != key.span || !matches!(key.kind, TokenKind::Word(_)) {
            return Err(Diagnostic::new(
                name_span,
                "SUBSET_UNSUPPORTED",
                "context entry names must be identifiers",
            ));
        }
        if reserved_definition(raw) {
            return Err(Diagnostic::new(
                key.span,
                "SUBSET_UNSUPPORTED",
                "a reserved identifier cannot be declared",
            ));
        }
        Ok((raw, key.span))
    }

    fn definition_name(
        &mut self,
        first: Token<'a>,
        ends: impl Fn(TokenKind<'_>) -> bool,
    ) -> Result<(&'a str, Span, Token<'a>), Diagnostic> {
        let raw = match first.kind {
            TokenKind::Word(raw) => raw,
            TokenKind::Number(_) | TokenKind::NameFragment => {
                &self.source[first.span.start..first.span.end]
            }
            _ => return Err(self.unexpected_token(first)),
        };
        let mut span = first.span;
        let mut next = self.current();
        if matches!(first.kind, TokenKind::Word(raw) if keyword(raw)) && ends(next.kind) {
            return Err(unsupported(
                first.span,
                "a reserved identifier cannot be declared",
            ));
        }

        while !ends(next.kind) && definition_name_part(next.kind) {
            self.bump();
            span = span.join(next.span);
            next = self.current();
        }
        if !ends(next.kind) {
            if is_identifier_token(first.kind) {
                return Err(self.unexpected_token(next));
            }
            return Err(self.unexpected_token(first));
        }
        Ok((raw, span, next))
    }

    fn unexpected_token(&self, token: Token<'_>) -> Diagnostic {
        syntax(
            token.span,
            format!(
                "the parser cannot accept token {}",
                &self.source[token.span.start..token.span.end]
            ),
        )
    }
}

pub(crate) fn parse_declared<'a>(
    source: &'a str,
    tokens: CompileTokens<'a>,
    declarations: &'a [Arc<str>],
    shapes: &'a [crate::Shape],
    callbacks: &'a [crate::host_callbacks::ValidHostFunction],
) -> Result<Expr, Diagnostic> {
    let mut parser = Parser {
        source,
        tokens,
        cursor: 0,
        scopes: Vec::new(),
        functions: Vec::new(),
        top_context: None,
        leading_groups: true,
        expression_stop: None,
        membership_group: None,
        direct_function: None,
        first_top_function: None,
        declarations,
        shapes,
        callbacks,
        filter_items: FilterItems::Outside,
    };
    let root = parser.expression()?;
    let stop = parser.current();
    if !matches!(stop.kind, TokenKind::Eof) {
        return Err(parser.unexpected_token(stop));
    }
    Ok(root)
}

#[cfg(all(kani, extended_numeric_checks))]
mod comparison_bindings_kani {
    use super::*;

    fn location(start: usize, end: usize) -> Span {
        Span {
            start,
            end,
            line: 1,
            column: start + 1,
        }
    }

    fn unexpected_suffix(_: &[Token<'_>]) -> Option<MultiwordName> {
        panic!("each name is a single word")
    }

    impl Parser<'_> {
        fn unresolved_name(&self) -> Option<Span> {
            panic!("both names have declarations")
        }
    }

    fn registry_contract(name: &str) -> Option<ReferenceName> {
        let bytes = name.as_bytes();
        assert!(bytes.len() == 1, "registry contract length");
        assert!(matches!(bytes, [b'x'] | [b'y']), "registry contract name");
        None
    }

    fn expected(token: Token<'_>, kind: TokenKind<'_>, start: usize, end: usize) {
        assert_eq!(
            token.span,
            Span {
                start,
                end,
                line: 1,
                column: start + 1
            }
        );
        match (token.kind, kind) {
            (TokenKind::Word(actual), TokenKind::Word(text)) => {
                assert_eq!(actual.len(), 1);
                assert_eq!(actual.as_bytes()[0], text.as_bytes()[0]);
            }
            (TokenKind::Operator(actual), TokenKind::Operator(op)) => assert_eq!(actual, op),
            (TokenKind::Eof, TokenKind::Eof) => {}
            _ => panic!("unexpected source token kind"),
        }
    }

    fn comparison_parser<'a>(
        source: &'static str,
        op: Op,
        end: usize,
        declarations: &'a [Arc<str>],
        shapes: &'a [crate::Shape],
    ) -> Parser<'a> {
        let Ok(tokens) = CompileTokens::scan(source) else {
            panic!("valid comparison must tokenize");
        };
        let all = tokens.tail(0);
        assert_eq!(all.len(), 4);
        expected(all[0], TokenKind::Word("x"), 0, 1);
        expected(all[1], TokenKind::Operator(op), 2, end);
        expected(all[2], TokenKind::Word("y"), end + 1, end + 2);
        expected(all[3], TokenKind::Eof, end + 2, end + 2);
        Parser {
            source,
            tokens,
            cursor: 0,
            scopes: Vec::new(),
            functions: Vec::new(),
            top_context: None,
            leading_groups: true,
            expression_stop: None,
            membership_group: None,
            direct_function: None,
            first_top_function: None,
            declarations,
            shapes,
            callbacks: &[],
            filter_items: FilterItems::Outside,
        }
    }

    fn operand(parser: &mut Parser<'_>) -> Expr {
        let token = parser.bump();
        let TokenKind::Word(name) = token.kind else {
            panic!("expected an identifier")
        };
        let Ok(ReferenceAction::Finished(expr)) = parser.prepare_reference(name, token.span) else {
            panic!("expected a host variable");
        };
        expr
    }

    fn check(source: &'static str, op: Op, end: usize) {
        let left_span = location(0, 1);
        let right_span = location(end + 1, end + 2);
        let operator = location(2, end);
        let declarations = [Arc::from("x"), Arc::from("y")];
        let shapes = [crate::Shape::any(), crate::Shape::any()];
        let mut parser = comparison_parser(source, op, end, &declarations, &shapes);
        let x = operand(&mut parser);
        assert_eq!(parser.cursor, 1);
        let Ok(TailAction::Infix(infix @ Infix::Operator(actual), 3)) = parser.tail_action(1)
        else {
            panic!("expected a comparison");
        };
        assert!(actual == op);
        let token = parser.bump();
        assert!(token.span == operator);
        let y = operand(&mut parser);
        assert_eq!(parser.cursor, 3);
        assert!(matches!(parser.current().kind, TokenKind::Eof));
        assert!(matches!(parser.tail_action(4), Ok(TailAction::Stop)));
        let result = parser.infix_tail(Box::new(x), infix, token.span, y);
        assert!(result.is_ok());
        if let Ok(root) = result {
            assert!(matches!(parser.tail_action(1), Ok(TailAction::Stop)));
            assert_eq!(parser.cursor, 3);
            assert_eq!(root.span, location(0, end + 2));
            assert_eq!(root.token_start, 2);
            assert_eq!(root.token_end, end as u32);
            assert_eq!(root.height, 2);
            assert!(matches!(&root.kind, ExprKind::Binary(actual, _, _) if *actual == op));
            if let ExprKind::Binary(_, left, right) = &root.kind {
                assert!(
                    matches!(&left.kind, ExprKind::Host(0, name) if name.len() == 1 && name.as_bytes()[0] == b'x'),
                    "left child must be x"
                );
                assert!(
                    matches!(&right.kind, ExprKind::Host(1, name) if name.len() == 1 && name.as_bytes()[0] == b'y'),
                    "right child must be y"
                );
                assert_eq!(left.span, left_span);
                assert_eq!(right.span, right_span);
                assert_eq!(left.token_start, 0);
                assert_eq!(left.token_end, 1);
                assert_eq!(right.token_start, (end + 1) as u32);
                assert_eq!(right.token_end, (end + 2) as u32);
                kani::cover!(
                    matches!(&left.kind, ExprKind::Host(0, _))
                        && matches!(&right.kind, ExprKind::Host(1, _))
                        && matches!(&root.kind, ExprKind::Binary(actual, _, _) if *actual == op)
                );
            }
            core::mem::forget(root);
        }
        core::mem::forget(parser);
        core::mem::forget(declarations);
        core::mem::forget(shapes);
    }

    macro_rules! comparison {
        ($name:ident, $source:literal, $op:ident, $end:literal) => {
            #[kani::proof]
            #[kani::unwind(1)]
            #[kani::stub(super::reference_name, registry_contract)]
            #[kani::stub(super::multiword_name, unexpected_suffix)]
            #[kani::stub(Parser::bare_name_call_suffix, Parser::unresolved_name)]
            fn $name() {
                check($source, Op::$op, $end);
            }
        };
    }

    comparison!(source_host_lt, "x < y", Lt, 3);
    comparison!(source_host_le, "x <= y", Le, 4);
    comparison!(source_host_gt, "x > y", Gt, 3);
    comparison!(source_host_ge, "x >= y", Ge, 4);
    comparison!(source_host_eq, "x = y", Eq, 3);
    comparison!(source_host_ne, "x != y", Ne, 4);
}

#[cfg(all(kani, extended_numeric_checks))]
impl Expr {
    pub(crate) fn comparison_root(op: Op, end: usize) -> Self {
        let span = |start, end| Span {
            start,
            end,
            line: 1,
            column: start + 1,
        };
        let x = Parser::leaf(span(0, 1), ExprKind::Host(0, Arc::from("x")));
        let y = Parser::leaf(span(end + 1, end + 2), ExprKind::Host(1, Arc::from("y")));
        Parser::expression_node(
            span(0, end + 2),
            span(2, end),
            ExprKind::Binary(op, Box::new(x), Box::new(y)),
            2,
        )
    }
}
