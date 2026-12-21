// SPDX-License-Identifier: Apache-2.0
use super::builtin_collection::ListBuilder;
use super::state::{ContextFrame, ContextSlot, IteratorSlot};
use super::*;
use crate::syntax::{Arguments, Callee, CalleeKind, NamedArguments};

enum Next<'expr> {
    Evaluate(&'expr Expr),
    Value(Value),
}

/// The parameter values of one call. A named call starts with a null for
/// every parameter and writes each argument at its parameter position.
struct Bound<'expr> {
    values: Vec<Value>,
    named: Option<&'expr NamedArguments>,
}

impl<'expr> Bound<'expr> {
    fn new(
        state: &mut Evaluation<'_, 'expr>,
        span: Span,
        operation: &str,
        arguments: &'expr Arguments,
    ) -> Result<Self, RuntimeFailure> {
        let named = arguments.named.as_deref();
        let values = match named {
            Some(named) => {
                account_data(state, span, operation, data_units(named.parameters, 0))?;
                vec![Value::Null; named.parameters]
            }
            None => Vec::with_capacity(arguments.exprs.len()),
        };
        Ok(Self { values, named })
    }

    fn place(&mut self, index: usize, value: Value) {
        match self.named {
            Some(named) => self.values[named.positions[index]] = value,
            None => self.values.push(value),
        }
    }

    fn kinds(&self, arguments: &Arguments) -> crate::value::Kinds {
        use crate::value::Kinds;
        if self.values.len() > arguments.exprs.len() {
            Kinds::of(crate::ValueKind::Null)
        } else {
            Kinds::EMPTY
        }
    }
}

enum Sequence<'expr> {
    List(ListBuilder),
    Builtin {
        builtin: Builtin,
        name: &'expr Arc<str>,
        args: Bound<'expr>,
        kinds: crate::value::Kinds,
    },
    Conversion(Conversion, Bound<'expr>),
}

impl Sequence<'_> {
    fn push(&mut self, span: Span, index: usize, value: Value) -> EvaluationResult<()> {
        match self {
            Self::List(output) => output.push(span, "[", value)?,
            Self::Builtin { args, kinds, .. } => {
                *kinds = kinds.union(crate::value::Kinds::of(value.kind()));
                args.place(index, value);
            }
            Self::Conversion(_, args) => args.place(index, value),
        }
        Ok(())
    }
}

enum Unary<'expr> {
    Negate,
    Instance(SourceType),
    Member(&'expr str),
}

#[derive(Clone, Copy)]
enum Binary {
    Operator(Op),
    Membership,
}

#[derive(Clone, Copy)]
struct Filter<'expr> {
    selector: &'expr Expr,
    selector_op: &'expr str,
}

#[derive(Clone, Copy)]
struct IterationSite<'expr> {
    span: Span,
    kind: IterationKind,
    source: &'expr Expr,
    source_op: &'expr str,
    body: &'expr Expr,
}

struct FilterRows {
    source: Collection<Value>,
    kept: Vec<Value>,
    layout: crate::value::ValueLayout,
}

impl FilterRows {
    fn new(source: Collection<Value>) -> Self {
        Self {
            source,
            kept: Vec::new(),
            layout: crate::value::ValueLayout::empty(),
        }
    }

    fn get(&self, index: usize) -> Option<&Value> {
        self.source.as_slice().get(index)
    }

    fn retain(&mut self, index: usize) {
        let item = &self.source.as_slice()[index];
        self.layout.push(item.layout(), item.kind(), None);
        self.kept.push(item.clone());
    }

    fn finish(self) -> Value {
        Value::List(Collection::with_layout(self.kept, self.layout))
    }
}

fn check_duplicate_key(entry: &crate::syntax::ContextEntry) -> EvaluationResult<()> {
    if entry.duplicate {
        return Err(semantic_stop(
            Diagnostic::new(
                entry.span,
                "DUPLICATE_KEY",
                "a context key was defined more than once",
            )
            .at_operation(&entry.key),
        ));
    }
    Ok(())
}

enum Pending<'expr> {
    If(&'expr Expr, &'expr Expr),
    Unary(Span, Unary<'expr>),
    BinaryLeft(Span, Binary, &'expr Expr),
    BinaryRight(Span, Binary, Value),
    LogicalLeft(LogicalOp, &'expr Expr),
    LogicalRight(LogicalOp, Truth),
    Values {
        span: Span,
        children: &'expr [Expr],
        index: usize,
        values: Sequence<'expr>,
    },
    Context {
        span: Span,
        entries: &'expr [SyntaxEntry],
        slot: ContextSlot,
        index: usize,
        size: iteration_output::Size,
    },
    Argument {
        call: Call<'expr>,
        index: usize,
    },
    FunctionBody,
    FilterReceiver(Filter<'expr>, &'expr Expr, &'expr str, bool),
    FilterIndex(Filter<'expr>, Collection<Value>),
    FilterItem {
        filter: Filter<'expr>,
        items: FilterRows,
        index: usize,
    },
    IterationSource(IterationSite<'expr>, Option<(&'expr Expr, &'expr str)>),
    IterationEnd(IterationSite<'expr>, &'expr Expr, &'expr str, Value),
    IterationBody(Iteration<'expr>),
}

enum CallTarget<'expr> {
    Source(SourceFunction<'expr>),
    Host(usize),
}

struct Call<'expr> {
    span: Span,
    operation: &'expr Arc<str>,
    target: CallTarget<'expr>,
    args: &'expr [Expr],
    bound: Bound<'expr>,
}

pub(super) struct Iteration<'expr> {
    site: IterationSite<'expr>,
    cursor: Cursor,
    result: IterationResult,
    binding_slot: Option<IteratorSlot>,
}

enum IterationResult {
    List(ListBuilder),
    Predicate((Quantifier, Truth)),
}

pub(super) fn evaluate<'expr>(
    state: &mut Evaluation<'_, 'expr>,
    root: &'expr Expr,
    source: &'expr str,
) -> EvaluationResult<Value> {
    let mut stack = Vec::new();
    let mut next = Next::Evaluate(root);
    loop {
        next = match next {
            Next::Evaluate(expr) => enter(state, expr, source, &mut stack)?,
            Next::Value(value) => {
                let Some(pending) = stack.pop() else {
                    return Ok(value);
                };
                resume(state, pending, value, &mut stack)?
            }
        };
    }
}

fn enter<'expr>(
    state: &mut Evaluation<'_, 'expr>,
    expr: &'expr Expr,
    source: &'expr str,
    stack: &mut Vec<Pending<'expr>>,
) -> EvaluationResult<Next<'expr>> {
    enter_node(state, expr)?;
    let (child, pending) = match &expr.kind {
        ExprKind::If(condition, yes, no) => (condition.as_ref(), Pending::If(yes, no)),
        ExprKind::Binary(op, left, right) => (
            left.as_ref(),
            Pending::BinaryLeft(expr.span, Binary::Operator(*op), right),
        ),
        ExprKind::Membership(left, right) => (
            left.as_ref(),
            Pending::BinaryLeft(expr.span, Binary::Membership, right),
        ),
        ExprKind::Negate(inner) => (inner.as_ref(), Pending::Unary(expr.span, Unary::Negate)),
        ExprKind::Instance(inner, ty) => (
            inner.as_ref(),
            Pending::Unary(expr.span, Unary::Instance(*ty)),
        ),
        ExprKind::Member(inner, key) => (
            inner.as_ref(),
            Pending::Unary(expr.span, Unary::Member(key)),
        ),
        ExprKind::Logical(op, left, right) => (left.as_ref(), Pending::LogicalLeft(*op, right)),
        ExprKind::List(children) => {
            let values = Sequence::List(ListBuilder::with_capacity(children.len()));
            return enter_values(state, expr.span, children, values, stack);
        }
        ExprKind::Conversion(conversion, arguments) => {
            let args = Bound::new(state, expr.span, conversion.text(), arguments)?;
            return enter_values(
                state,
                expr.span,
                &arguments.exprs,
                Sequence::Conversion(*conversion, args),
                stack,
            );
        }
        ExprKind::Builtin(builtin, operation, arguments) => {
            let args = Bound::new(state, expr.span, operation, arguments)?;
            let kinds = args.kinds(arguments);
            return enter_values(
                state,
                expr.span,
                &arguments.exprs,
                Sequence::Builtin {
                    builtin: *builtin,
                    name: operation,
                    args,
                    kinds,
                },
                stack,
            );
        }
        ExprKind::Context(entries) => {
            let size = iteration_output::Size::new();
            let first = entries.first();
            if let Some(entry) = first {
                check_duplicate_key(entry)?;
            }
            // The parser already validated every source identifier.
            // Every known row is inspected and written once. Function
            // slots are reserved in one pass if reached, and holes
            // between live slots are initialized once, not on every call.
            let resolved = Vec::with_capacity(entries.len());
            let slot = state.push_context(resolved);
            let Some(first) = first else {
                return Ok(finish_context(
                    state,
                    slot,
                    crate::value::ValueLayout::empty(),
                ));
            };
            (
                &first.value,
                Pending::Context {
                    span: expr.span,
                    entries,
                    slot,
                    index: 0,
                    size,
                },
            )
        }
        ExprKind::Call(callee, args, operation) => {
            return begin_call(state, *callee, args, operation, expr.span, stack);
        }
        ExprKind::Filter(receiver, selector, predicate) => (
            receiver.as_ref(),
            Pending::FilterReceiver(
                Filter {
                    selector,
                    selector_op: selector.operation_text(source),
                },
                receiver,
                receiver.operation_text(source),
                *predicate,
            ),
        ),
        ExprKind::Iteration(kind, binding, body) => (
            binding.source.as_ref(),
            Pending::IterationSource(
                IterationSite {
                    span: expr.span,
                    kind: *kind,
                    source: &binding.source,
                    source_op: binding.source.operation_text(source),
                    body,
                },
                binding
                    .end
                    .as_deref()
                    .map(|end| (end, end.operation_text(source))),
            ),
        ),
        ExprKind::Number(number) => {
            return Ok(Next::Value(Value::Number(number.clone())));
        }
        ExprKind::Null => return Ok(Next::Value(Value::Null)),
        ExprKind::Text(text) => return Ok(Next::Value(Value::String(Arc::clone(text)))),
        ExprKind::Boolean(value) => return Ok(Next::Value(Value::Boolean(*value))),
        ExprKind::Function(..) => return Ok(Next::Value(Value::source_function())),
        ExprKind::Local(up, index) => {
            return eval_local(state, expr.span, *up, *index).map(Next::Value);
        }
        ExprKind::Host(slot, name) => {
            return eval_host(state, expr.span, *slot, name).map(Next::Value);
        }
    };
    stack.push(pending);
    Ok(Next::Evaluate(child))
}

fn resume<'expr>(
    state: &mut Evaluation<'_, 'expr>,
    pending: Pending<'expr>,
    value: Value,
    stack: &mut Vec<Pending<'expr>>,
) -> EvaluationResult<Next<'expr>> {
    match pending {
        Pending::If(yes, no) => Ok(Next::Evaluate(if matches!(value, Value::Boolean(true)) {
            yes
        } else {
            no
        })),
        Pending::Unary(span, op) => match op {
            Unary::Negate => finish_negate(span, value),
            Unary::Instance(ty) => Ok(finish_instance(value, ty)),
            Unary::Member(key) => project_member(state, span, &value, key),
        }
        .map(Next::Value),
        Pending::BinaryLeft(span, op, rhs) => {
            stack.push(Pending::BinaryRight(span, op, value));
            Ok(Next::Evaluate(rhs))
        }
        Pending::BinaryRight(span, op, left) => match op {
            Binary::Operator(op) => operate_binary(state, span, op, left, value),
            Binary::Membership => finish_membership(state, span, left, value),
        }
        .map(Next::Value),
        Pending::LogicalLeft(op, rhs) => {
            let left = truth(&value);
            if let Some(value) = op.short_circuit(left) {
                return Ok(Next::Value(truth_value(value)));
            }
            stack.push(Pending::LogicalRight(op, left));
            Ok(Next::Evaluate(rhs))
        }
        Pending::LogicalRight(op, left) => {
            Ok(Next::Value(truth_value(op.combine(left, truth(&value)))))
        }
        Pending::Values {
            span,
            children,
            index,
            mut values,
        } => {
            values.push(span, index, value)?;
            let index = index + 1;
            let Some(next) = children.get(index) else {
                return finish_values(state, span, values);
            };
            stack.push(Pending::Values {
                span,
                children,
                index,
                values,
            });
            Ok(Next::Evaluate(next))
        }
        Pending::Context {
            span,
            entries,
            slot,
            index,
            mut size,
        } => {
            size.push_entry(&entries[index].key, &value)
                .map_err(|limit| collection_size_limit(limit, span, "{"))?;
            record_context_entry(state.context_mut(slot), entries, index, value);
            let index = index + 1;
            let Some(next) = entries.get(index) else {
                return Ok(finish_context(state, slot, size.collection_layout()));
            };

            check_duplicate_key(next)?;
            stack.push(Pending::Context {
                span,
                entries,
                slot,
                index,
                size,
            });
            Ok(Next::Evaluate(&next.value))
        }
        Pending::Argument { mut call, index } => {
            call.bound.place(index, value);
            let index = index + 1;
            let Some(next) = call.args.get(index) else {
                return enter_function(state, call, stack);
            };
            stack.push(Pending::Argument { call, index });
            Ok(Next::Evaluate(next))
        }
        Pending::FunctionBody => {
            state.pop_frame();
            Ok(Next::Value(value))
        }
        Pending::FilterReceiver(filter, receiver, receiver_op, predicate) => {
            let items = match value {
                Value::List(items) => items,
                Value::Null => return Ok(Next::Value(Value::Null)),
                _ => {
                    return Err(filter_reject(
                        receiver,
                        receiver_op,
                        "filtering requires a list receiver",
                    ));
                }
            };
            if predicate {
                Ok(next_filter(state, filter, FilterRows::new(items), 0, stack))
            } else {
                state.frames.push(Frame::FilterIndex);
                stack.push(Pending::FilterIndex(filter, items));
                Ok(Next::Evaluate(filter.selector))
            }
        }
        Pending::FilterIndex(filter, items) => {
            state.pop_frame();
            finish_filter_index(filter.selector, filter.selector_op, &items, value).map(Next::Value)
        }
        Pending::FilterItem {
            filter,
            mut items,
            index,
        } => {
            state.pop_frame();
            if filter_item_kept(value, filter.selector, filter.selector_op)? {
                items.retain(index);
            }
            Ok(next_filter(state, filter, items, index + 1, stack))
        }
        Pending::IterationSource(site, endpoint) => {
            if let Some((end, operation)) = endpoint {
                stack.push(Pending::IterationEnd(site, end, operation, value));
                Ok(Next::Evaluate(end))
            } else {
                let iteration = open_iteration(site, value, None)?;
                Ok(next_iteration(state, iteration, stack))
            }
        }
        Pending::IterationEnd(site, end, operation, source) => {
            let iteration = open_iteration(site, source, Some((end, operation, value)))?;
            Ok(next_iteration(state, iteration, stack))
        }
        Pending::IterationBody(mut iteration) => {
            if record_iteration(&mut iteration, value)? {
                return Ok(Next::Value(close_iteration(state, iteration)));
            }
            Ok(next_iteration(state, iteration, stack))
        }
    }
}

fn begin_call<'expr>(
    state: &mut Evaluation<'_, 'expr>,
    callee: Callee,
    arguments: &'expr Arguments,
    operation: &'expr Arc<str>,
    span: Span,
    stack: &mut Vec<Pending<'expr>>,
) -> EvaluationResult<Next<'expr>> {
    let target = match callee.kind {
        CalleeKind::Host(slot) => CallTarget::Host(slot),
        CalleeKind::Local { up, slot } => {
            let frame = lexical_frame(&state.frames, up).ok_or_else(|| {
                Diagnostic::new(
                    callee.span,
                    "INTERNAL_ERROR",
                    "missing resolved lexical entry",
                )
            })?;
            let Some(Frame::Context(context)) = state.frames.get(frame) else {
                return Err(resolved_call_invariant(
                    span,
                    operation,
                    "source function not in context",
                ));
            };
            let context = state.context(*context);
            let function = context
                .functions
                .get(slot)
                .and_then(Clone::clone)
                .ok_or_else(|| {
                    resolved_call_invariant(span, operation, "missing source function")
                })?;
            CallTarget::Source(function)
        }
    };
    let bound = Bound::new(state, span, operation, arguments)?;
    let args = &arguments.exprs;
    let call = Call {
        span,
        operation,
        target,
        args,
        bound,
    };
    let Some(first) = args.first() else {
        return enter_function(state, call, stack);
    };
    stack.push(Pending::Argument { call, index: 0 });
    Ok(Next::Evaluate(first))
}

fn resolved_call_invariant(
    span: Span,
    operation: &str,
    message: &'static str,
) -> EvaluationFailure {
    Diagnostic::new(span, "INTERNAL_ERROR", message)
        .at_operation(operation)
        .into()
}

fn enter_function<'expr>(
    state: &mut Evaluation<'_, 'expr>,
    call: Call<'expr>,
    stack: &mut Vec<Pending<'expr>>,
) -> EvaluationResult<Next<'expr>> {
    let arity = match &call.target {
        CallTarget::Source(function) => function.formals,
        CallTarget::Host(slot) => state
            .callbacks
            .get(*slot)
            .ok_or_else(|| {
                resolved_call_invariant(call.span, call.operation, "missing host function")
            })?
            .parameters
            .len(),
    };
    if arity != call.bound.values.len() {
        return Err(semantic_stop(
            Diagnostic::new(
                call.span,
                "INVALID_ARITY",
                "the call has an unsupported number of arguments",
            )
            .at_operation(call.operation),
        ));
    }
    let function = match call.target {
        CallTarget::Source(function) => function,
        CallTarget::Host(slot) => {
            return invoke_host(state, slot, &call.bound.values, call.span, call.operation)
                .map(Next::Value);
        }
    };
    state.push_formals(call.bound.values);
    stack.push(Pending::FunctionBody);
    Ok(Next::Evaluate(function.body))
}

fn invoke_host(
    state: &mut Evaluation<'_, '_>,
    slot: usize,
    args: &[Value],
    span: Span,
    operation: &Arc<str>,
) -> EvaluationResult<Value> {
    state.context.check().map_err(RuntimeFailure::Stopped)?;
    for value in args {
        publication::validate(value, span, operation)?;
    }
    let callback = &state.callbacks[slot].callback;
    let report = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
        callback(state.context, args)
    }))
    .map_err(|_| EvaluationFailure::Runtime(RuntimeFailure::HostPanic))?
    .map_err(|e| EvaluationFailure::Runtime(RuntimeFailure::HostError(e)))?;

    state.context.check().map_err(RuntimeFailure::Stopped)?;
    let (warnings, result) = match report {
        HostCallReport::Success { value, warnings } => {
            let layout = value.layout();
            layout.check_size().map_err(|_| {
                Diagnostic::new(span, "RESOURCE_LIMIT", "resulting value size")
                    .at_operation(operation)
            })?;
            if layout.contains_function {
                return Err(EvaluationFailure::Runtime(
                    RuntimeFailure::HostInvalidValue(crate::BindingError::InvalidValue),
                ));
            }
            (warnings, Ok(value))
        }
        HostCallReport::Failure { warnings, error } => (warnings, Err(error)),
    };
    let diagnostic = |HostIssue {
                          code,
                          message,
                          cause,
                      }| {
        if code.is_empty() {
            return Err(EvaluationFailure::Runtime(
                RuntimeFailure::InvalidHostReport("invalid diagnostic"),
            ));
        }
        Ok(Diagnostic {
            span,
            code: code.into(),
            operation: operation.as_ref().into(),
            message: message.into_boxed_str(),
            source_id: None,
            cause: cause.into(),
        })
    };
    let mut reads = RowReads::default();
    for warning in warnings {
        let bytes = operation
            .len()
            .saturating_add(warning.code.len())
            .saturating_add(warning.message.len())
            .saturating_add(warning.cause.len());
        reads.visit(state, span, operation, 1, bytes)?;
        if state.warnings.len() >= crate::limits::MAX_VALUE_ITEMS {
            return Err(
                Diagnostic::new(span, "RESOURCE_LIMIT", "retained warning count")
                    .at_operation(operation)
                    .into(),
            );
        }
        state.warnings.push(diagnostic(warning)?);
    }
    match result {
        Ok(value) => Ok(value),
        Err(error) => Err(semantic_stop(diagnostic(error)?)),
    }
}

fn enter_values<'expr>(
    state: &mut Evaluation<'_, 'expr>,
    span: Span,
    children: &'expr [Expr],
    values: Sequence<'expr>,
    stack: &mut Vec<Pending<'expr>>,
) -> EvaluationResult<Next<'expr>> {
    let Some(first) = children.first() else {
        return finish_values(state, span, values);
    };
    stack.push(Pending::Values {
        span,
        children,
        index: 0,
        values,
    });
    Ok(Next::Evaluate(first))
}

fn finish_values<'expr>(
    state: &mut Evaluation<'_, 'expr>,
    span: Span,
    contents: Sequence<'expr>,
) -> EvaluationResult<Next<'expr>> {
    match contents {
        Sequence::List(output) => Ok(output.finish()),
        Sequence::Builtin {
            builtin,
            name,
            args,
            kinds,
        } => eval_builtin_values(
            state,
            span,
            builtin,
            name,
            BuiltinArguments {
                values: args.values.as_slice(),
                kinds,
                form: args.named.map(|named| named.form),
            },
        ),
        Sequence::Conversion(conversion, arguments) => {
            finish_conversion(state, conversion, arguments.values.as_slice(), span)
        }
    }
    .map(Next::Value)
}

fn record_context_entry<'expr>(
    context: &mut ContextFrame<'expr>,
    entries: &'expr [SyntaxEntry],
    index: usize,
    value: Value,
) {
    let entry = &entries[index];
    if let ExprKind::Function(arity, body) = &entry.value.kind {
        if context.functions.is_empty() {
            context.functions = Vec::with_capacity(entries.len());
        }
        context.functions.resize_with(index, || None);
        context.functions.push(Some(SourceFunction {
            formals: *arity,
            body: body.as_ref(),
        }));
    }
    context.entries.push(Entry {
        name: Arc::clone(&entry.key),
        value,
    });
}

fn finish_context<'expr>(
    state: &mut Evaluation<'_, 'expr>,
    slot: ContextSlot,
    layout: crate::value::ValueLayout,
) -> Next<'expr> {
    let entries = std::mem::take(&mut state.context_mut(slot).entries);
    state.pop_frame();
    Next::Value(Value::Context(Collection::with_layout(entries, layout)))
}

pub(super) fn filter_reject(
    child: &Expr,
    operation: &str,
    reason: &'static str,
) -> EvaluationFailure {
    EvaluationFailure::SubsetStop(
        Diagnostic::new(child.span, "SUBSET_UNSUPPORTED", reason).at_operation(operation),
    )
}

pub(super) fn filter_item_kept(
    value: Value,
    selector: &Expr,
    operation: &str,
) -> EvaluationResult<bool> {
    match value {
        Value::Boolean(keep) => Ok(keep),
        Value::Null => Ok(false),
        _ => Err(filter_reject(
            selector,
            operation,
            "a condition accepts only boolean and null values",
        )),
    }
}

pub(super) fn finish_filter_index(
    selector: &Expr,
    operation: &str,
    items: &Collection<Value>,
    value: Value,
) -> EvaluationResult<Value> {
    let reject = || filter_reject(selector, operation, "a list index needs an exact integer");
    let Value::Number(index) = value else {
        return Err(reject());
    };
    use feelite_decnum::fixed_index::{FixedI64, fixed_i64};
    let offset = match fixed_i64(index.exact_operand()) {
        FixedI64::Integer(i) if i > 0 => usize::try_from(i - 1).ok(),
        FixedI64::Integer(i) if i < 0 => usize::try_from(i.unsigned_abs())
            .ok()
            .and_then(|distance| items.as_slice().len().checked_sub(distance)),
        FixedI64::Integer(_) | FixedI64::Range => None,
        FixedI64::Fractional => return Err(reject()),
    };
    Ok(offset
        .and_then(|i| items.as_slice().get(i))
        .map_or(Value::Null, Clone::clone))
}

fn next_filter<'expr>(
    state: &mut Evaluation<'_, 'expr>,
    filter: Filter<'expr>,
    items: FilterRows,
    index: usize,
    stack: &mut Vec<Pending<'expr>>,
) -> Next<'expr> {
    let Some(item) = items.get(index) else {
        return Next::Value(items.finish());
    };
    state.push_iterator(item.clone());
    stack.push(Pending::FilterItem {
        filter,
        items,
        index,
    });
    Next::Evaluate(filter.selector)
}

fn open_iteration<'expr>(
    site: IterationSite<'expr>,
    source: Value,
    end: Option<(&Expr, &str, Value)>,
) -> EvaluationResult<Iteration<'expr>> {
    let span = site.span;
    let operation = iteration_operation(site.kind);
    let cursor = if let Some((end_expr, end_operation, end)) = end {
        let (Value::Number(source), Value::Number(end)) = (source, end) else {
            return Err(type_error(
                span,
                operation,
                "iteration endpoints must share an integer or date domain",
            ));
        };
        let source = iteration_endpoint(site.source, site.source_op, source)?;
        let end = iteration_endpoint(end_expr, end_operation, end)?;
        if source > end {
            return Err(iteration_subset(
                end_expr,
                end_operation,
                "an iteration interval must be ascending",
            ));
        }
        Cursor::inclusive(source, end)
    } else {
        match source {
            Value::List(items) => Cursor::list(items),
            Value::Null => {
                return Err(type_error(
                    span,
                    operation,
                    "null is not an iteration source",
                ));
            }
            _ => {
                return Err(iteration_subset(
                    site.source,
                    site.source_op,
                    "iteration source must be a list",
                ));
            }
        }
    };
    let result = match site.kind {
        IterationKind::Some => {
            IterationResult::Predicate((Quantifier::Some, Quantifier::Some.identity()))
        }
        IterationKind::Every => {
            IterationResult::Predicate((Quantifier::Every, Quantifier::Every.identity()))
        }
        IterationKind::For => IterationResult::List(ListBuilder::new()),
    };
    Ok(Iteration {
        site,
        cursor,
        result,
        binding_slot: None,
    })
}

fn next_iteration<'expr>(
    state: &mut Evaluation<'_, 'expr>,
    mut iteration: Iteration<'expr>,
    stack: &mut Vec<Pending<'expr>>,
) -> Next<'expr> {
    let item = match &mut iteration.cursor {
        Cursor::List(cursor) => match cursor.next() {
            Some(value) => value.clone(),
            None => return Next::Value(close_iteration(state, iteration)),
        },
        Cursor::Inclusive { next, upper } => {
            if *next > *upper {
                return Next::Value(close_iteration(state, iteration));
            }
            let current = *next;
            *next = current + 1;
            Value::Number(Number::from_i64(current))
        }
    };
    if let Some(slot) = iteration.binding_slot {
        state.update_iterator(slot, item);
    } else {
        iteration.binding_slot = Some(state.push_iterator(item));
    }
    let body = iteration.site.body;
    stack.push(Pending::IterationBody(iteration));
    Next::Evaluate(body)
}

fn record_predicate((quantifier, previous): &mut (Quantifier, Truth), value: &Value) -> bool {
    let (combined, done) = quantifier.combine(*previous, truth(value));
    *previous = combined;
    done
}

fn record_iteration(iteration: &mut Iteration<'_>, value: Value) -> EvaluationResult<bool> {
    match &mut iteration.result {
        IterationResult::Predicate(predicate) => Ok(record_predicate(predicate, &value)),
        IterationResult::List(output) => {
            output.push(iteration.site.span, "for", value)?;
            Ok(false)
        }
    }
}

fn close_iteration<'expr>(state: &mut Evaluation<'_, 'expr>, iteration: Iteration<'expr>) -> Value {
    if iteration.binding_slot.is_some() {
        state.pop_frame();
    }
    match iteration.result {
        IterationResult::Predicate((_, value)) => truth_value(value),
        IterationResult::List(output) => output.finish(),
    }
}

#[cfg(test)]
mod filter_rows_tests {
    use crate::{EvaluationOutcome, Value, compile};

    #[test]
    fn retained_and_temporary_lists_follow_the_same_iteration_rules() {
        for (temporary, retained, expected) in [
            (
                "[0,4,0,2][item > 0]",
                "{xs:[0,4,0,2],r:xs[item > 0]}.r",
                b"[4,2]".as_slice(),
            ),
            (
                "for x in [0,4,0,2] return x+1",
                "{xs:[0,4,0,2],r:for x in xs return x+1}.r",
                b"[1,5,1,3]",
            ),
            (
                "some x in [0,4,0,2] satisfies x > 3",
                "{xs:[0,4,0,2],r:some x in xs satisfies x > 3}.r",
                b"true",
            ),
        ] {
            for source in [temporary, retained] {
                let value = compile(source).unwrap().evaluate_value().unwrap();
                assert_eq!(value.to_json().unwrap(), expected);
            }
        }
    }

    #[test]
    fn inclusive_ranges_preserve_values_with_padded_endpoints() {
        let env = crate::Environment::new(["lo", "hi"]).unwrap();
        let program = env.compile("for x in lo..hi return x").unwrap();
        for (upper, expected) in [(1, b"[1]".as_slice()), (2, b"[1,2]")] {
            let check = |padding: &str| {
                let number = |n| Value::new_number(&format!("{n}{padding}")).unwrap();
                let input = env
                    .prepare_input([("lo", number(1)), ("hi", number(upper))])
                    .unwrap();
                let outcome = program.evaluate_prepared(&input).unwrap();
                let EvaluationOutcome::Value(out) = outcome else {
                    panic!("{outcome:?}")
                };
                assert_eq!(out.to_json().unwrap(), expected);
            };
            check("");
            check(&format!(".{}", "0".repeat(37)));
        }
    }

    #[test]
    fn count_observes_the_completed_iteration() {
        let value = compile("count(for x in 1..17 return true)")
            .unwrap()
            .evaluate_value()
            .unwrap();
        assert_eq!(value.to_json().unwrap(), b"17");
    }
}

#[cfg(test)]
mod scalar_list_tests {
    use crate::{EvaluationOutcome, RuntimeFailure, Value, compile};

    fn run(source: &str) -> Result<EvaluationOutcome, RuntimeFailure> {
        compile(source).unwrap().evaluate()
    }

    // evaluate and validate the list-producing argument before
    // count consumes its result.
    #[test]
    fn count_uses_the_value_of_each_list_argument() {
        for (source, expected) in [
            ("count([])", &b"0"[..]),
            ("count([1])", &b"1"[..]),
            // A negative value counts as one list member.
            ("count([-15])", &b"1"[..]),
            ("count([null,true])", &b"2"[..]),
            ("count([1,2,3,4])", &b"4"[..]),
        ] {
            let Ok(EvaluationOutcome::Value(value @ Value::Number(_))) = run(source) else {
                panic!("{source}: expected numeric result");
            };
            assert_eq!(value.to_json().unwrap(), expected, "{source}");
        }
    }

    #[test]
    fn scalar_list_equality_uses_both_operand_values_and_preserves_errors() {
        for (source, expected) in [
            ("[1,2] = [1,2]", true),
            ("[1,2] != [1,3]", true),
            ("[1,2] = [2,1]", false),
            ("[1,2] = [1]", false),
            ("[null,true] = [null,true]", true),
            ("[1,2,3,4] = [1,2,3,5]", false),
        ] {
            assert!(
                matches!(run(source), Ok(EvaluationOutcome::Value(Value::Boolean(b))) if b == expected),
                "{source}"
            );
        }

        // Unequal immediate lengths do not justify skipping the right
        // operand. Its division fails before the lists can be compared.
        assert!(matches!(
            run("[1] = [2, 1 / 0]"),
            Ok(EvaluationOutcome::NullWithError(d)) if d.code == "DIVISION_BY_ZERO" && d.operation.as_ref() == "/"
        ));
    }
}

#[cfg(test)]
mod context_shape_tests {

    fn number(source: &str, expected: &[u8]) {
        let value = crate::compile(source).unwrap().evaluate_value().unwrap();
        assert_eq!(value.to_json().unwrap(), expected);
    }

    #[test]
    fn context_members_preserve_nested_and_lexical_values() {
        number("{a:-18,f:function(x) x+a,r:f(2)}.r", b"-16");
        number("{a:1,b:{x:4}.x,c:a+b}.c + {d:6}.d", b"11");
    }
}

#[cfg(all(kani, extended_numeric_checks))]
mod numeric_comparison_stack_kani {
    use super::*;
    use crate::eval::number_comparison_kani::{arbitrary_order, parts, signed_zero_with_exponent};
    use feelite_decnum::DecimalScale;

    macro_rules! unreachable_path {
        ($name:ident $(<$life:lifetime>)? ($($arg:ty),* $(,)?) -> $ret:ty) => {
            fn $name $(<$life>)? ($(_: $arg),*) -> $ret {
                panic!(concat!(stringify!($name), " reached during a numeric comparison"))
            }
        };
    }

    unreachable_path!(
        negate_unreachable(Span, Value) -> EvaluationResult<Value>
    );
    unreachable_path!(
        membership_unreachable(
            &mut Evaluation<'_, '_>,
            Span,
            Value,
            Value,
        ) -> EvaluationResult<Value>
    );
    unreachable_path!(
        member_unreachable(&mut Evaluation<'_, '_>, Span, &Value, &str) -> EvaluationResult<Value>
    );
    unreachable_path!(values_unreachable<'expr>(&mut Evaluation<'_, 'expr>, Span, Sequence<'expr>) -> EvaluationResult<Next<'expr>>);
    unreachable_path!(call_unreachable<'expr>(&mut Evaluation<'_, 'expr>, Call<'expr>, &mut Vec<Pending<'expr>>) -> EvaluationResult<Next<'expr>>);
    unreachable_path!(
        filter_index_unreachable(&Expr, &str, &Collection<Value>, Value) -> EvaluationResult<Value>
    );
    unreachable_path!(open_iteration_unreachable<'expr>(IterationSite<'expr>, Value, Option<(&Expr, &str, Value)>) -> EvaluationResult<Iteration<'expr>>);
    unreachable_path!(next_iteration_unreachable<'expr>(&mut Evaluation<'_, 'expr>, Iteration<'expr>, &mut Vec<Pending<'expr>>) -> Next<'expr>);
    unreachable_path!(arithmetic_unreachable(Span, Arithmetic, &Number, &Number) -> EvaluationResult<Number>);
    unreachable_path!(
        prepare_power_unreachable(
            Span,
            Option<&Number>,
            Option<&Number>,
            DecimalScale,
        ) -> EvaluationResult<numeric::PowerRequest>
    );
    unreachable_path!(integer_power_unreachable(Span, numeric::PowerOperands, PowerPrecision) -> EvaluationResult<numeric::PowerStage>);

    unreachable_path!(begin_unreachable<'expr>(&mut Evaluation<'_, 'expr>, Callee, &'expr Arguments, &'expr Arc<str>, Span, &mut Vec<Pending<'expr>>) -> EvaluationResult<Next<'expr>>);
    unreachable_path!(children_unreachable<'expr>(&mut Evaluation<'_, 'expr>, Span, &'expr [Expr], Sequence<'expr>, &mut Vec<Pending<'expr>>) -> EvaluationResult<Next<'expr>>);
    unreachable_path!(
        host_unreachable(&Evaluation<'_, '_>, Span, usize, &str) -> EvaluationResult<Value>
    );
    unreachable_path!(
        local_unreachable(&Evaluation<'_, '_>, Span, usize, usize) -> EvaluationResult<Value>
    );

    fn check_numeric_comparison_stack(op: Op) -> (bool, bool) {
        let left = Number::arbitrary();
        let right = Number::arbitrary();
        let order = arbitrary_order(parts(&left), parts(&right));
        let signed_zero = signed_zero_with_exponent(&left);
        let original = left.exact_operand();
        let domain = left.public_domain();
        let expected = match op {
            Op::Lt => order < 0,
            Op::Le => order <= 0,
            Op::Gt => order > 0,
            Op::Ge => order >= 0,
            Op::Eq => order == 0,
            Op::Ne => order != 0,
            _ => panic!("expected a comparison operator"),
        };

        let source = match op {
            Op::Lt => "x < y",
            Op::Le => "x <= y",
            Op::Gt => "x > y",
            Op::Ge => "x >= y",
            Op::Eq => "x = y",
            Op::Ne => "x != y",
            _ => panic!(),
        };
        let root = core::mem::ManuallyDrop::new(Expr::comparison_root(op, source.len() - 2));
        let ExprKind::Binary(_, lhs, rhs) = &root.kind else {
            panic!("missing input comparison");
        };
        let span = root.span;
        let rhs = rhs.as_ref();
        let context = EvaluationContext::new();
        let mut state = Evaluation::with_context(None, DecimalScale::DEFAULT, &context);
        let mut stack = core::mem::ManuallyDrop::new(Vec::new());

        let entered = enter(&mut state, &root, source, &mut stack);
        assert!(matches!(&entered, Ok(Next::Evaluate(expr)) if core::ptr::eq(*expr, lhs.as_ref())));
        core::mem::forget(entered);
        assert_eq!(stack.len(), 1);
        let saved_left = core::mem::ManuallyDrop::new(stack.pop());
        let Some(Pending::BinaryLeft(site, Binary::Operator(tag), child)) = &*saved_left else {
            panic!("missing left-hand continuation");
        };
        assert_eq!(*site, span);
        assert_eq!(*tag, op);
        assert!(core::ptr::eq(*child, rhs));
        let next = resume(
            &mut state,
            Pending::BinaryLeft(*site, Binary::Operator(op), *child),
            Value::Number(left),
            &mut stack,
        );
        assert!(
            matches!(&next, Ok(Next::Evaluate(expr)) if core::ptr::eq(*expr, rhs)),
            "requested the original right-hand expression"
        );
        core::mem::forget(next);
        assert!(stack.len() == 1, "saved exactly one continuation");
        let popped = core::mem::ManuallyDrop::new(stack.pop());
        let Some(Pending::BinaryRight(saved, Binary::Operator(actual), Value::Number(n))) =
            &*popped
        else {
            panic!("missing numeric right-hand continuation");
        };
        assert_eq!(*saved, span);
        assert_eq!(*actual, op);
        let stored = n.exact_operand();
        assert!(stored.exponent == original.exponent && stored.negative == original.negative);
        assert!(n.public_domain() == domain);
        let [a, b, c, d] = original.coefficient.0;
        let [x, y, z, w] = stored.coefficient.0;
        assert!(x == a && y == b && z == c && w == d);
        let pending = Pending::BinaryRight(*saved, Binary::Operator(op), Value::Number(n.clone()));
        let result = resume(&mut state, pending, Value::Number(right), &mut stack);
        assert!(
            matches!(&result, Ok(Next::Value(Value::Boolean(actual))) if *actual == expected),
            "returned the specified Boolean for the original operand order"
        );
        core::mem::forget(result);
        assert!(stack.is_empty(), "completed the comparison continuation");
        (expected, signed_zero)
    }

    kani::stub_set!(
        comparison_stubs,
        stub(
            feelite_decnum::fixed_compare::fixed_parts_order,
            arbitrary_order
        ),
        stub(
            builtin_collection_equal::match_context_keys,
            builtin_collection_equal::number_equality_kani::context_keys_unreachable
        ),
        stub(
            builtin_collection_equal::first_child,
            builtin_collection_equal::number_equality_kani::first_child_unreachable
        ),
        stub(begin_call, begin_unreachable),
        stub(enter_values, children_unreachable),
        stub(eval_host, host_unreachable),
        stub(eval_local, local_unreachable),
        stub(finish_negate, negate_unreachable),
        stub(finish_membership, membership_unreachable),
        stub(project_member, member_unreachable),
        stub(finish_values, values_unreachable),
        stub(enter_function, call_unreachable),
        stub(finish_filter_index, filter_index_unreachable),
        stub(open_iteration, open_iteration_unreachable),
        stub(next_iteration, next_iteration_unreachable),
        stub(arithmetic, arithmetic_unreachable),
        stub(numeric::prepare_power, prepare_power_unreachable),
        stub(numeric::finish_integer_power, integer_power_unreachable),
    );

    macro_rules! comparison_stack_harness {
        ($name:ident, $op:ident) => {
            #[kani::proof]
            #[kani::unwind(1)]
            #[kani::use_stub_set(comparison_stubs)]
            fn $name() {
                let (yes, signed_zero) = check_numeric_comparison_stack(Op::$op);
                kani::cover!(yes);
                kani::cover!(!yes);
                kani::cover!(signed_zero);
            }
        };
    }

    comparison_stack_harness!(numeric_stack_lt, Lt);
    comparison_stack_harness!(numeric_stack_le, Le);
    comparison_stack_harness!(numeric_stack_gt, Gt);
    comparison_stack_harness!(numeric_stack_ge, Ge);
    comparison_stack_harness!(numeric_stack_eq, Eq);
    comparison_stack_harness!(numeric_stack_ne, Ne);

    mod numeric_host {
        use super::*;
        use crate::eval::number_comparison_kani::{record, same};
        use core::sync::atomic::{AtomicUsize, Ordering::Relaxed};

        static EXPECTED: AtomicUsize = AtomicUsize::new(0);
        static OFFSET: AtomicUsize = AtomicUsize::new(0);
        static DOMAIN: AtomicUsize = AtomicUsize::new(0);

        fn domain(number: &Number) -> usize {
            use crate::number::DigitDomain::*;
            match number.public_domain() {
                Ok(()) => 0,
                Err(Overflow) => 1,
                Err(FractionalPrecision) => 2,
                Err(Precision) => 3,
            }
        }

        fn bound_number(
            _: &Evaluation<'_, '_>,
            span: Span,
            slot: usize,
            name: &str,
        ) -> EvaluationResult<Value> {
            assert_eq!(EXPECTED.swap(2, Relaxed), slot);
            assert!(slot < 2);
            let start = OFFSET.load(Relaxed);
            assert_eq!(
                span,
                Span {
                    start,
                    end: start + 1,
                    line: 1,
                    column: start + 1
                }
            );
            assert!(name.as_bytes() == if slot == 0 { b"x" } else { b"y" });
            let result = Number::arbitrary();
            record(slot, parts(&result));
            DOMAIN.store(domain(&result), Relaxed);
            Ok(Value::Number(result))
        }

        fn check_host_entry(right: bool) -> bool {
            let choice = kani::any::<u8>() % 6;
            let (source, op) = match choice {
                0 => ("x < y", Op::Lt),
                1 => ("x <= y", Op::Le),
                2 => ("x > y", Op::Gt),
                3 => ("x >= y", Op::Ge),
                4 => ("x = y", Op::Eq),
                _ => ("x != y", Op::Ne),
            };
            let slot = usize::from(right);
            EXPECTED.store(slot, Relaxed);
            OFFSET.store(if right { source.len() - 1 } else { 0 }, Relaxed);
            let root = core::mem::ManuallyDrop::new(Expr::comparison_root(op, source.len() - 2));
            let ExprKind::Binary(_, lhs, rhs) = &root.kind else {
                panic!("comparison")
            };
            let child = if right { rhs } else { lhs };
            let context = EvaluationContext::new();
            let mut state = Evaluation::with_context(None, DecimalScale::DEFAULT, &context);
            let mut stack = core::mem::ManuallyDrop::new(Vec::new());
            let held = Number::arbitrary();
            if right {
                record(0, parts(&held));
                stack.push(Pending::BinaryRight(
                    root.span,
                    Binary::Operator(op),
                    Value::Number(held.clone()),
                ));
            } else {
                stack.push(Pending::BinaryLeft(root.span, Binary::Operator(op), rhs));
            }
            let result = core::mem::ManuallyDrop::new(enter(&mut state, child, source, &mut stack));
            let Ok(Next::Value(Value::Number(n))) = &*result else {
                panic!("expected a number")
            };
            assert_eq!(EXPECTED.load(Relaxed), 2);
            assert_eq!(stack.len(), 1);
            let frame = core::mem::ManuallyDrop::new(stack.pop());
            if right {
                let Some(Pending::BinaryRight(
                    span,
                    Binary::Operator(actual),
                    Value::Number(saved),
                )) = &*frame
                else {
                    panic!("missing right frame");
                };
                assert_eq!(*span, root.span);
                assert_eq!(*actual, op);
                assert!(same(0, parts(saved)));
                assert_eq!(domain(saved), domain(&held));
            } else {
                let Some(Pending::BinaryLeft(span, Binary::Operator(actual), saved)) = &*frame
                else {
                    panic!("missing left frame");
                };
                assert_eq!(*span, root.span);
                assert_eq!(*actual, op);
                assert!(core::ptr::eq(*saved, rhs.as_ref()));
            }
            assert!(same(slot, parts(n)));
            assert_eq!(domain(n), DOMAIN.load(Relaxed));
            kani::cover!(choice == 0);
            kani::cover!(choice == 1);
            kani::cover!(choice == 2);
            kani::cover!(choice == 3);
            kani::cover!(choice == 4);
            kani::cover!(choice == 5);
            signed_zero_with_exponent(n)
        }

        #[kani::proof]
        #[kani::unwind(1)]
        #[kani::stub(begin_call, begin_unreachable)]
        #[kani::stub(enter_values, children_unreachable)]
        #[kani::stub(eval_local, local_unreachable)]
        #[kani::stub(eval_host, bound_number)]
        fn numeric_host_left_entry() {
            let zero = check_host_entry(false);
            kani::cover!(zero);
        }

        #[kani::proof]
        #[kani::unwind(1)]
        #[kani::stub(begin_call, begin_unreachable)]
        #[kani::stub(enter_values, children_unreachable)]
        #[kani::stub(eval_local, local_unreachable)]
        #[kani::stub(eval_host, bound_number)]
        fn numeric_host_right_entry() {
            let zero = check_host_entry(true);
            kani::cover!(zero);
        }
    }
}
