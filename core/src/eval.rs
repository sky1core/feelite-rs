// SPDX-License-Identifier: Apache-2.0
mod builtin_aggregate;
mod builtin_binding;
mod builtin_collection;
mod builtin_collection_equal;
mod builtin_context;
mod builtin_list;
mod builtin_scalar;
mod builtin_string;
mod builtin_transcendental;
mod casing_context;
mod conversion;
mod failure;
mod linear;
pub(crate) use linear::LinearProgram;
mod regex;
mod source_eval;
use failure::EvaluationFailure;
use failure::EvaluationResult;
use failure::arity_error;
use failure::semantic_stop;
use failure::subset_stop;
use failure::type_error;
mod numeric;
use numeric::NUMERIC_CAUSE;
use numeric::{Arithmetic, arithmetic};
mod publication;
mod state;
use state::Evaluation;
#[cfg(test)]
mod tests;

use crate::number::WideSlots;
use crate::{
    Collection, Diagnostic, Entry, EvaluationContext, EvaluationOutcome, Number, RuntimeFailure,
    Span, Value,
    host_callbacks::{HostCallReport, HostIssue},
    syntax::{Builtin, Conversion, Op},
    value::ValueLayout,
};
use crate::{
    iteration::{Cursor, Quantifier, iteration_output},
    logic_truth::{LogicalOp, Truth},
    syntax::{IterationKind, SourceType},
};
use feelite_decnum::rounded_power::PowerPrecision;
use std::sync::Arc;

fn in_char_ranges(ranges: &[(u32, u32)], c: char) -> bool {
    let c = u32::from(c);
    let i = ranges.partition_point(|&(_, hi)| hi < c);
    ranges.get(i).is_some_and(|&(lo, _)| lo <= c)
}

fn truth(value: &Value) -> Truth {
    match value {
        Value::Boolean(true) => Truth::True,
        Value::Boolean(false) => Truth::False,
        _ => Truth::Unknown,
    }
}

fn truth_value(value: Truth) -> Value {
    match value {
        Truth::True => Value::Boolean(true),
        Truth::False => Value::Boolean(false),
        Truth::Unknown => Value::Null,
    }
}

fn source_instance(value: &Value, ty: SourceType) -> bool {
    match ty {
        SourceType::Null => matches!(value, Value::Null),
        SourceType::Any => !matches!(value, Value::Null),
        SourceType::Number => matches!(value, Value::Number(_)),
        SourceType::String => matches!(value, Value::String(_)),
        SourceType::Boolean => matches!(value, Value::Boolean(_)),
    }
}

fn eval_host(
    state: &Evaluation<'_>,
    span: Span,
    slot: usize,
    name: &str,
) -> EvaluationResult<Value> {
    state
        .input
        .and_then(|slots| slots.get(&slot))
        .cloned()
        .ok_or_else(|| {
            semantic_stop(
                Diagnostic::new(span, "UNKNOWN_NAME", "the variable has no binding")
                    .at_operation(name),
            )
        })
}

#[derive(Clone, Copy)]
struct BuiltinArguments<'a> {
    values: &'a [Value],
    kinds: crate::value::Kinds,
    /// The form that a named call selected.
    form: Option<usize>,
}

fn data_units(items: usize, bytes: usize) -> usize {
    items / 64 + bytes / 256
}

fn wide_work_units(decimal_width: u128) -> usize {
    if decimal_width <= 77 {
        0
    } else {
        let blocks = usize::try_from(decimal_width / 64).unwrap_or(usize::MAX);
        blocks.saturating_mul(blocks)
    }
}

fn account_data(
    state: &mut Evaluation<'_>,
    span: Span,
    operation: &str,
    units: usize,
) -> Result<(), RuntimeFailure> {
    if units != 0 {
        state.spend_data(span, operation, units)?;
    }
    Ok(())
}

fn contents<'a>(values: impl IntoIterator<Item = &'a Value>) -> (usize, usize) {
    values
        .into_iter()
        .fold((0usize, 0usize), |(items, bytes), value| {
            let usage = value.layout().usage;
            (
                items.saturating_add(usage.items),
                bytes.saturating_add(usage.bytes),
            )
        })
}

fn content_units<'a>(values: impl IntoIterator<Item = &'a Value>) -> usize {
    let (items, bytes) = contents(values);
    data_units(items, bytes)
}

fn lookup_bytes(rows: usize, key: &str) -> usize {
    rows.saturating_mul(key.len())
}

enum ReadScope {
    Contents,
    Rows(Rows),
}

enum Rows {
    Selected,
    FirstList,
    Lists,
    Context,
    Key,
}

fn list_rows(values: &[Value]) -> usize {
    values
        .iter()
        .filter_map(Value::as_list)
        .fold(0usize, |rows, list| rows.saturating_add(list.len()))
}

impl ReadScope {
    fn units(self, args: &[Value], values: &[Value]) -> usize {
        let (items, bytes) = match self {
            Self::Contents => contents(args),
            Self::Rows(rows) => rows.scope(values),
        };
        data_units(items, bytes)
    }
}

impl Rows {
    fn scope(self, values: &[Value]) -> (usize, usize) {
        match self {
            Self::Selected => (values.len(), 0),
            Self::FirstList => {
                let rows = values
                    .first()
                    .and_then(Value::as_list)
                    .map_or(0, <[Value]>::len);
                (rows.saturating_add(values.len().saturating_sub(1)), 0)
            }
            Self::Lists => (list_rows(values), 0),
            Self::Context => (
                values
                    .first()
                    .and_then(Value::as_entries)
                    .map_or(0, <[Entry]>::len),
                0,
            ),
            Self::Key => match values {
                [Value::Context(context), Value::String(key), ..] => {
                    let rows = context.as_slice().len();
                    (rows, lookup_bytes(rows, key))
                }
                _ => (0, 0),
            },
        }
    }
}

fn eval_builtin_values(
    state: &mut Evaluation<'_>,
    span: Span,
    builtin: Builtin,
    operation: &str,
    args: BuiltinArguments<'_>,
) -> EvaluationResult<Value> {
    let builtin = match builtin {
        Builtin::BooleanList(mode) => {
            let input = builtin_binding::bind_boolean(span, operation, args)?;

            account_data(state, span, operation, data_units(input.len(), 0))?;
            return Ok(builtin_list::evaluate_boolean(input, mode));
        }
        Builtin::Regular(builtin) => builtin,
    };
    builtin_binding::validate_call(span, builtin, operation, args)?;
    let integers = builtin_binding::IntegerSlots::bind(span, builtin, operation, args.values)?;
    let mut values = args.values;
    use crate::syntax::{
        BulkListBuiltin as Bulk, CollectionBuiltin as C, ContextBuiltin as Context,
        ListBuiltin as List, RegularBuiltin,
    };
    if let RegularBuiltin::Collection(C::List(List::Sublist)) = builtin {
        values = builtin_list::sublist_rows(span, operation, values, &integers)?;
    }
    let read = match builtin {
        RegularBuiltin::Scalar(_)
        | RegularBuiltin::Transcendental(_)
        | RegularBuiltin::Aggregate(_)
        | RegularBuiltin::Collection(C::Context(Context::Put))
        | RegularBuiltin::Collection(C::List(List::Count)) => None,
        RegularBuiltin::Collection(C::List(List::Sublist)) => Some(ReadScope::Rows(Rows::Selected)),
        RegularBuiltin::Collection(C::List(
            List::Append | List::InsertBefore | List::Remove | List::Replace | List::Reverse,
        )) => Some(ReadScope::Rows(Rows::FirstList)),
        RegularBuiltin::Collection(C::BulkList(Bulk::Concatenate)) => {
            Some(ReadScope::Rows(Rows::Lists))
        }
        RegularBuiltin::Collection(C::Context(Context::GetValue)) => {
            Some(ReadScope::Rows(Rows::Key))
        }
        RegularBuiltin::Collection(C::Context(Context::GetEntries)) => {
            Some(ReadScope::Rows(Rows::Context))
        }
        RegularBuiltin::Collection(
            C::BulkList(Bulk::Distinct | Bulk::Union)
            | C::List(List::Flatten)
            | C::String(_)
            | C::Context(Context::FromEntries | Context::Merge)
            | C::Regex(_)
            | C::Relation(_)
            | C::CollectionRelation(_),
        ) => Some(ReadScope::Contents),
    };
    if let Some(read) = read {
        account_data(state, span, operation, read.units(args.values, values))?;
    }
    let scale = state.automatic_scale;
    match builtin {
        RegularBuiltin::Scalar(scalar) => builtin_scalar::evaluate(
            &mut state.wide_slots,
            scale,
            scalar,
            operation,
            values,
            span,
        ),
        RegularBuiltin::Transcendental(kind) => builtin_transcendental::evaluate(
            &mut state.wide_slots,
            scale,
            kind,
            operation,
            span,
            values,
        ),
        RegularBuiltin::Collection(C::Regex(regex)) => {
            regex::MatchBoundary::evaluate(state, regex, operation, span, values)
        }
        RegularBuiltin::Collection(C::BulkList(bulk)) => match bulk {
            Bulk::Concatenate => builtin_collection::concatenate(span, operation, values),
            Bulk::Distinct | Bulk::Union => {
                builtin_collection::distinct_rows(span, operation, values)
            }
        },
        RegularBuiltin::Collection(C::CollectionRelation(relation)) => {
            builtin_collection::relation(relation, operation, span, values)
        }
        RegularBuiltin::Collection(C::Relation(relation)) => {
            builtin_collection::range_relation(relation, operation, span, values)
        }
        RegularBuiltin::Collection(C::List(list)) => {
            builtin_list::evaluate(list, operation, span, values, integers.first)
        }
        RegularBuiltin::Collection(C::String(string)) => {
            builtin_string::evaluate(string, operation, span, values, &integers)
        }
        RegularBuiltin::Collection(C::Context(context)) => {
            builtin_context::evaluate(state, context, operation, span, values)
        }
        RegularBuiltin::Aggregate(aggregate) => {
            let bound = builtin_aggregate::inputs(aggregate, span, args, operation)?;
            account_data(state, span, operation, content_units(args.values))?;
            builtin_aggregate::evaluate(
                &mut state.wide_slots,
                bound,
                state.automatic_scale,
                span,
                operation,
            )
        }
    }
}

fn finish_conversion(
    state: &mut Evaluation<'_>,
    conversion: Conversion,
    values: &[Value],
    span: Span,
) -> EvaluationResult<Value> {
    let operation = conversion.text();

    match conversion {
        Conversion::String => {
            if let [value @ (Value::String(_) | Value::List(_) | Value::Context(_))] = values {
                account_data(
                    state,
                    span,
                    operation,
                    content_units(std::slice::from_ref(value)),
                )?;
            }
            conversion::render_string(values, span)
        }
        Conversion::Scalar(conversion) => conversion::scalar(conversion, values, span),
    }
}

fn finish_instance(value: Value, ty: SourceType) -> Value {
    Value::Boolean(source_instance(&value, ty))
}

fn finish_membership(
    state: &mut Evaluation<'_>,
    span: Span,
    left: Value,
    right: Value,
) -> EvaluationResult<Value> {
    let domain = || {
        EvaluationFailure::SubsetStop(
            Diagnostic::new(
                span,
                "SUBSET_UNSUPPORTED",
                "membership needs a scalar and a list of scalars from one type domain",
            )
            .at_operation("in"),
        )
    };
    use crate::{ValueKind, value::Kinds};
    let Value::List(list) = &right else {
        return Err(domain());
    };
    let scalars = Kinds::of(ValueKind::Boolean)
        .union(Kinds::of(ValueKind::Number))
        .union(Kinds::of(ValueKind::String));
    let kinds = list
        .layout()
        .child_kinds
        .union(Kinds::of(left.kind()))
        .without(ValueKind::Null);
    if !kinds.fits(scalars) || !kinds.at_most_one_kind() {
        return Err(domain());
    }
    account_data(state, span, "in", content_units([&left, &right]))?;
    Ok(Value::Boolean(list.as_slice().iter().any(|value| {
        builtin_collection_equal::scalar_identical(&left, value)
    })))
}

fn finish_negate(slots: &mut WideSlots, span: Span, value: Value) -> EvaluationResult<Value> {
    match value {
        Value::Number(n) => Ok(Value::Number(n.negated(slots))),
        Value::Null => Ok(Value::Null),
        _ => Err(type_error(span, "-", "sign change requires numeric input")),
    }
}

fn operate_binary(
    state: &mut Evaluation<'_>,
    span: Span,
    op: Op,
    left: Value,
    right: Value,
) -> EvaluationResult<Value> {
    let text = op.text();
    let arithmetic_op = match op {
        Op::Eq | Op::Ne => {
            let (a, b) = (&left, &right);
            builtin_collection_equal::check_operands(span, text, a, b)?;
            if matches!(
                (a, b),
                (Value::String(_), Value::String(_))
                    | (Value::List(_), Value::List(_))
                    | (Value::Context(_), Value::Context(_))
            ) {
                account_data(state, span, text, content_units([a, b]))?;
            }
            return builtin_collection_equal::compare_expression(span, text, (a, b))
                .map(|result| Value::Boolean(result == (op == Op::Eq)));
        }
        Op::Lt => return eval_ordering(state, span, OrderedComparison::Less, &left, &right),
        Op::Le => return eval_ordering(state, span, OrderedComparison::LessOrEqual, &left, &right),
        Op::Gt => return eval_ordering(state, span, OrderedComparison::Greater, &left, &right),
        Op::Ge => {
            return eval_ordering(
                state,
                span,
                OrderedComparison::GreaterOrEqual,
                &left,
                &right,
            );
        }
        Op::Plus => Some(Arithmetic::Plus),
        Op::Minus => Some(Arithmetic::Minus),
        Op::Multiply => Some(Arithmetic::Multiply),
        Op::Divide => Some(Arithmetic::Divide(numeric::division_kind(
            state.division_mode,
            state.automatic_scale,
        ))),
        Op::Power => None,
    };
    let operands = (&left, &right);
    let compatible = matches!(
        operands,
        (
            Value::Number(_) | Value::Null,
            Value::Number(_) | Value::Null,
        )
    ) || op == Op::Plus
        && matches!(
            operands,
            (
                Value::String(_) | Value::Null,
                Value::String(_) | Value::Null,
            )
        );
    let argument_type = || {
        type_error(
            span,
            text,
            "this operator does not accept these operand types",
        )
    };
    let Some(arithmetic_op) = arithmetic_op else {
        if !compatible {
            return Err(argument_type());
        }
        let value = match numeric::prepare_power(
            &mut state.wide_slots,
            span,
            left.as_number(),
            right.as_number(),
            state.automatic_scale,
        )? {
            numeric::PowerRequest::Ready(value) => value,
            numeric::PowerRequest::Certify(operands) => {
                let mut precision = PowerPrecision::INITIAL;
                loop {
                    let (operations, width) = operands.stage_bound(precision);
                    account_data(
                        state,
                        span,
                        text,
                        operations.saturating_mul(wide_work_units(width)),
                    )?;
                    match numeric::finish_integer_power(
                        &mut state.wide_slots,
                        span,
                        operands,
                        precision,
                    )? {
                        numeric::PowerStage::Complete(value) => break Some(value),
                        numeric::PowerStage::Refine => precision = precision.doubled(),
                    }
                }
            }
        };
        return match value {
            Some(number) => Ok(Value::Number(number)),
            None => Ok(Value::Null),
        };
    };
    match (compatible, &left, &right) {
        (true, Value::String(a), Value::String(b)) => {
            let len = a.len().saturating_add(b.len());
            if len > crate::limits::MAX_VALUE_STRING_BYTES {
                return Err(
                    Diagnostic::new(span, "RESOURCE_LIMIT", "concatenated string bytes")
                        .at_operation(text)
                        .into(),
                );
            }
            account_data(state, span, text, data_units(0, len))?;
            Ok(join_text(a, b, len))
        }
        (true, Value::Number(a), Value::Number(b)) => {
            arithmetic(&mut state.wide_slots, span, arithmetic_op, a, b).map(Value::Number)
        }
        (true, Value::Null, _) | (true, _, Value::Null) => Ok(Value::Null),
        _ => Err(argument_type()),
    }
}

fn join_text(a: &str, b: &str, len: usize) -> Value {
    let mut joined = String::with_capacity(len);
    joined.push_str(a);
    joined.push_str(b);
    Value::String(joined.into())
}

#[derive(Clone, Copy)]
enum OrderedComparison {
    Less,
    LessOrEqual,
    Greater,
    GreaterOrEqual,
}

fn eval_ordering(
    state: &mut Evaluation<'_>,
    span: Span,
    op: OrderedComparison,
    left: &Value,
    right: &Value,
) -> EvaluationResult<Value> {
    use OrderedComparison::{Greater, GreaterOrEqual, Less, LessOrEqual};
    let operation = match op {
        Less => Op::Lt,
        LessOrEqual => Op::Le,
        Greater => Op::Gt,
        GreaterOrEqual => Op::Ge,
    }
    .text();
    let pair = Ordered::new(span, operation, left, right)?;
    if let Ordered::Text(a, b) = &pair {
        account_data(
            state,
            span,
            operation,
            data_units(0, a.len().saturating_add(b.len())),
        )?;
    }
    Ok(pair.compare(op))
}

enum Ordered<'a> {
    OneNull,
    BothNull,
    Number(&'a Number, &'a Number),
    Text(&'a str, &'a str),
}

impl<'a> Ordered<'a> {
    fn new(
        span: Span,
        operation: &str,
        left: &'a Value,
        right: &'a Value,
    ) -> EvaluationResult<Self> {
        match (left, right) {
            (Value::Number(a), Value::Number(b)) => Ok(Self::Number(a, b)),
            (Value::String(a), Value::String(b)) => Ok(Self::Text(a, b)),
            (Value::Null, Value::Null) => Ok(Self::BothNull),
            (Value::Null, Value::Number(_) | Value::String(_))
            | (Value::Number(_) | Value::String(_), Value::Null) => Ok(Self::OneNull),
            _ => Err(type_error(
                span,
                operation,
                "ordering is defined only for matching ordered types",
            )),
        }
    }

    fn compare(self, op: OrderedComparison) -> Value {
        let order = match self {
            Self::OneNull => return Value::Null,
            Self::BothNull => {
                return match op {
                    OrderedComparison::LessOrEqual | OrderedComparison::GreaterOrEqual => {
                        Value::Boolean(true)
                    }
                    OrderedComparison::Less | OrderedComparison::Greater => Value::Null,
                };
            }
            Self::Number(x, y) => x.compare(y).cmp(&0),
            Self::Text(x, y) => crate::comparison::compare_strings(x, y),
        };
        Value::Boolean(match op {
            OrderedComparison::Less => order.is_lt(),
            OrderedComparison::LessOrEqual => order.is_le(),
            OrderedComparison::Greater => order.is_gt(),
            OrderedComparison::GreaterOrEqual => order.is_ge(),
        })
    }
}

fn iteration_operation(kind: IterationKind) -> &'static str {
    match kind {
        IterationKind::For => "for",
        IterationKind::Some => "some",
        IterationKind::Every => "every",
    }
}

fn collection_size_limit(
    limit: iteration_output::SizeLimit,
    span: Span,
    operation: &str,
) -> EvaluationFailure {
    let message = match limit {
        iteration_output::SizeLimit::Items => "resulting value items",
        iteration_output::SizeLimit::Bytes => "resulting value size",
        iteration_output::SizeLimit::Strings => "resulting string bytes",
        iteration_output::SizeLimit::Depth => "resulting value depth",
    };
    Diagnostic::new(span, "RESOURCE_LIMIT", message)
        .at_operation(operation)
        .into()
}

fn iteration_endpoint(span: Span, operation: &str, num: Number) -> EvaluationResult<i64> {
    use feelite_decnum::fixed_index::{IntegerEndpointError, bounded_integer_endpoint};
    bounded_integer_endpoint(num.exact_operand_ref()).map_err(|error| match error {
        IntegerEndpointError::Fractional => subset_stop(
            span,
            operation,
            "an iteration endpoint needs an exact integer",
        ),
        IntegerEndpointError::Magnitude => subset_stop(
            span,
            operation,
            "iteration endpoints must satisfy absolute value < 10^18",
        ),
    })
}

#[derive(Default)]
struct RowReads {
    rows: usize,
    bytes: usize,
}

impl RowReads {
    fn visit(
        &mut self,
        state: &mut Evaluation<'_>,
        span: Span,
        operation: &str,
        rows: usize,
        bytes: usize,
    ) -> EvaluationResult<()> {
        let prior = data_units(self.rows, self.bytes);
        self.rows = self.rows.saturating_add(rows);
        self.bytes = self.bytes.saturating_add(bytes);
        let additional = data_units(self.rows, self.bytes) - prior;
        Ok(account_data(state, span, operation, additional)?)
    }

    fn lookup(
        &mut self,
        state: &mut Evaluation<'_>,
        span: Span,
        operation: &str,
        entries: &[Entry],
        key: &str,
    ) -> EvaluationResult<()> {
        self.visit(
            state,
            span,
            operation,
            entries.len(),
            lookup_bytes(entries.len(), key),
        )
    }
}

fn project_member(
    state: &mut Evaluation<'_>,
    span: Span,
    value: &Value,
    key: &str,
) -> EvaluationResult<Value> {
    match value {
        Value::Context(context) => {
            let rows = context.as_slice().len();
            account_data(state, span, ".", data_units(rows, lookup_bytes(rows, key)))?;
            value.get(key).cloned().ok_or_else(|| {
                semantic_stop(
                    Diagnostic::new(
                        span,
                        "MISSING_FIELD",
                        "the context has no field with this name",
                    )
                    .at_operation("."),
                )
            })
        }
        Value::List(list) => {
            use crate::{ValueKind, value::Kinds};
            let layout = list.layout();
            let terminals = layout.projection;
            if !terminals.fits(Kinds::of(ValueKind::Context)) {
                let message = if terminals.contains(ValueKind::Null) {
                    "a member cannot be selected from null"
                } else {
                    "member projection accepts a context or context list"
                };
                return Err(type_error(span, ".", message));
            }
            project_list(state, &mut RowReads::default(), span, list.as_slice(), key)
        }
        Value::Null => Err(type_error(
            span,
            ".",
            "a member cannot be selected from null",
        )),
        _ => Err(type_error(
            span,
            ".",
            "member projection accepts a context or context list",
        )),
    }
}

fn project_list(
    state: &mut Evaluation<'_>,
    reads: &mut RowReads,
    span: Span,
    rows: &[Value],
    key: &str,
) -> EvaluationResult<Value> {
    reads.visit(state, span, ".", rows.len(), 0)?;
    let mut output = builtin_collection::ListBuilder::with_capacity(rows.len());
    for row in rows {
        let value = match row {
            Value::List(children) => project_list(state, reads, span, children.as_slice(), key)?,
            Value::Context(entries) => {
                reads.lookup(state, span, ".", entries.as_slice(), key)?;
                row.get(key).cloned().unwrap_or(Value::Null)
            }
            _ => Value::Null,
        };
        output.push(span, ".", value)?;
    }
    Ok(output.finish())
}

pub(crate) fn evaluate_host_aware(
    program: &LinearProgram,
    input: Option<&Arc<crate::PreparedInputData>>,
    environment: Option<&crate::Environment>,
    context: &EvaluationContext,
    registers: &mut Vec<Value>,
    wide_slots: &mut WideSlots,
) -> Result<EvaluationOutcome, RuntimeFailure> {
    let scale = environment.map_or(feelite_decnum::DecimalScale::DEFAULT, |env| {
        env.automatic_rounding_scale
    });
    let mut state = Evaluation::with_context(
        input.map(|data| &data.slots),
        scale,
        context,
        std::mem::take(wide_slots),
    );
    state.division_mode =
        environment.map_or(crate::DivisionMode::default(), |env| env.division_mode);
    state.callbacks = environment.map_or(&[], |env| &env.callbacks);
    let value = source_eval::evaluate(&mut state, program, registers);
    *wide_slots = state.wide_slots;
    let result = value.and_then(|value| {
        publication::validate(
            &value,
            program.origin.span,
            program.origin.operation.text(program),
        )
        .map(|()| value)
    });
    match result {
        Err(EvaluationFailure::Runtime(error)) => Err(error),
        Ok(value) if !state.warnings.is_empty() => Ok(EvaluationOutcome::WithWarnings {
            value,
            warnings: state.warnings,
            error: None,
        }),
        Ok(value) => Ok(EvaluationOutcome::Value(value)),
        Err(EvaluationFailure::SemanticStop(diagnostic)) => {
            Ok(semantic_outcome(diagnostic, state.warnings))
        }
        Err(EvaluationFailure::SubsetStop(error)) => Ok(EvaluationOutcome::Invalid {
            warnings: state.warnings,
            error,
        }),
        Err(EvaluationFailure::Failure(diagnostic)) => Err(diagnostic.into()),
    }
}

fn semantic_outcome(diagnostic: Diagnostic, warnings: Vec<Diagnostic>) -> EvaluationOutcome {
    if warnings.is_empty() {
        EvaluationOutcome::NullWithError(diagnostic)
    } else {
        EvaluationOutcome::WithWarnings {
            value: Value::Null,
            warnings,
            error: Some(diagnostic),
        }
    }
}

#[cfg(test)]
mod power_tests;

// Numeric `<`, `<=`, `>`, `>=`, `=` and `!=` take their result from the
// decimal order alone. The order is an arbitrary function here; a repeated
// call with the same arguments returns the recorded result.
#[cfg(kani)]
mod number_comparison_kani {
    use super::{Evaluation, Ordered, OrderedComparison, builtin_collection_equal, operate_binary};
    use crate::number::WideSlots;
    use crate::syntax::Op;
    use crate::{EvaluationContext, Number, Span, Value};
    use core::sync::atomic::{AtomicBool, AtomicI8, AtomicI64, AtomicU64, Ordering::Relaxed};
    use feelite_decnum::{DecimalScale, Uint256, fixed_exact::ExactDecimalRef};

    pub(super) type Parts = (Uint256, i64, bool);
    pub(super) type NarrowParts = ([u64; 2], i32, bool);

    static RECORDED: AtomicBool = AtomicBool::new(false);
    static WORDS: [AtomicU64; 8] = [const { AtomicU64::new(0) }; 8];
    static EXPONENTS: [AtomicI64; 2] = [const { AtomicI64::new(0) }; 2];
    static SIGNS: [AtomicBool; 2] = [const { AtomicBool::new(false) }; 2];
    static ORDER: AtomicI8 = AtomicI8::new(0);

    pub(super) fn same(slot: usize, (c, e, n): Parts) -> bool {
        WORDS[4 * slot].load(Relaxed) == c.0[0]
            && WORDS[4 * slot + 1].load(Relaxed) == c.0[1]
            && WORDS[4 * slot + 2].load(Relaxed) == c.0[2]
            && WORDS[4 * slot + 3].load(Relaxed) == c.0[3]
            && EXPONENTS[slot].load(Relaxed) == e
            && SIGNS[slot].load(Relaxed) == n
    }

    pub(super) fn record(slot: usize, (c, e, n): Parts) {
        WORDS[4 * slot].store(c.0[0], Relaxed);
        WORDS[4 * slot + 1].store(c.0[1], Relaxed);
        WORDS[4 * slot + 2].store(c.0[2], Relaxed);
        WORDS[4 * slot + 3].store(c.0[3], Relaxed);
        EXPONENTS[slot].store(e, Relaxed);
        SIGNS[slot].store(n, Relaxed);
    }

    pub(super) fn arbitrary_order(a: Parts, b: Parts) -> i8 {
        if RECORDED.load(Relaxed) && same(0, a) && same(1, b) {
            return ORDER.load(Relaxed);
        }
        let order: i8 = kani::any();
        record(0, a);
        record(1, b);
        ORDER.store(order, Relaxed);
        RECORDED.store(true, Relaxed);
        order
    }

    pub(super) fn operand_parts<'a>(_: ExactDecimalRef<'a>) -> (&'a [u64], i64, bool)
    where
        'a: 'a,
    {
        panic!("operand parts require the decimal accessor")
    }

    pub(super) fn ref_parts(operand: ExactDecimalRef<'_>) -> Parts {
        let (words, exponent, negative) = operand_parts(operand);
        let padded = match *words {
            [] => [0; 4],
            [a] => [a, 0, 0, 0],
            [a, b] => [a, b, 0, 0],
            [a, b, c] => [a, b, c, 0],
            [a, b, c, d] => [a, b, c, d],
            _ => unreachable!(),
        };
        (Uint256(padded), exponent, negative)
    }

    pub(super) fn arbitrary_ref_order(a: ExactDecimalRef<'_>, b: ExactDecimalRef<'_>) -> i8 {
        arbitrary_order(ref_parts(a), ref_parts(b))
    }

    pub(super) fn widen_parts(([lo, hi], exponent, negative): NarrowParts) -> Parts {
        (Uint256([lo, hi, 0, 0]), i64::from(exponent), negative)
    }

    pub(super) fn arbitrary_narrow_order(a: NarrowParts, b: NarrowParts) -> i8 {
        arbitrary_order(widen_parts(a), widen_parts(b))
    }

    pub(super) fn parts(n: &Number) -> Parts {
        let n = n.exact_operand();
        (n.coefficient, n.exponent, n.negative)
    }

    pub(super) fn signed_zero_with_exponent(n: &Number) -> bool {
        let (c, e, negative) = parts(n);
        c.is_zero() && negative && e != 0
    }

    // The harnesses forget the `Value`s they hold: an arbitrary-depth drop of
    // the recursive `Value` type would otherwise be unwound for every variant.
    // The equality harness is in `builtin_collection_equal`.
    #[kani::proof]
    #[kani::unwind(5)]
    #[kani::stub(
        feelite_decnum::fixed_compare::exact_decimal_order,
        arbitrary_ref_order
    )]
    #[kani::stub(
        feelite_decnum::fixed_compare::narrow_decimal_order,
        arbitrary_narrow_order
    )]
    #[kani::stub(operand_parts, ExactDecimalRef::parts)]
    fn numeric_ordering_follows_the_order() {
        let x = Number::arbitrary();
        let y = Number::arbitrary();
        let order = arbitrary_order(parts(&x), parts(&y));
        let op = match kani::any::<u8>() % 4 {
            0 => OrderedComparison::Less,
            1 => OrderedComparison::LessOrEqual,
            2 => OrderedComparison::Greater,
            _ => OrderedComparison::GreaterOrEqual,
        };
        let expected = match op {
            OrderedComparison::Less => order < 0,
            OrderedComparison::LessOrEqual => order <= 0,
            OrderedComparison::Greater => order > 0,
            OrderedComparison::GreaterOrEqual => order >= 0,
        };
        let result = Ordered::Number(&x, &y).compare(op);
        assert!(matches!(result, Value::Boolean(actual) if actual == expected));
        core::mem::forget(result);
        kani::cover!(expected);
        kani::cover!(!expected);
        kani::cover!(signed_zero_with_exponent(&x));
    }
    pub(super) fn comparison_word_count(words: &[u64]) -> usize {
        match *words {
            [_, _, _, d] if d != 0 => 4,
            [_, _, c, _] if c != 0 => 3,
            [_, b] | [_, b, _, _] if b != 0 => 2,
            [a, _] | [a, _, _, _] if a != 0 => 1,
            [_, _] | [_, _, _, _] => 0,
            _ => panic!("comparison operands have two or four words"),
        }
    }

    #[kani::proof]
    #[kani::unwind(5)]
    fn comparison_word_count_matches_product() {
        use feelite_decnum::payload::integer_words;
        let narrow: [u64; 2] = kani::any();
        let wide: [u64; 4] = kani::any();
        let narrow_count = comparison_word_count(&narrow);
        let wide_count = comparison_word_count(&wide);
        assert_eq!(narrow_count, integer_words(&narrow));
        assert_eq!(wide_count, integer_words(&wide));
        kani::cover!(narrow_count == 2);
        kani::cover!(wide_count == 4);
    }

    macro_rules! numeric_operator {
        ($name:ident, $op:ident, $order:ident => $expected:expr) => {
            #[kani::proof]
            #[kani::unwind(1)]
            #[kani::stub(feelite_decnum::fixed_compare::exact_decimal_order, arbitrary_ref_order)]
            #[kani::stub(feelite_decnum::fixed_compare::narrow_decimal_order, arbitrary_narrow_order)]
            #[kani::stub(operand_parts, ExactDecimalRef::parts)]
            #[kani::stub(feelite_decnum::payload::integer_words, comparison_word_count)]
            #[kani::stub(builtin_collection_equal::match_context_keys, builtin_collection_equal::number_equality_kani::context_keys_unreachable)]
            #[kani::stub(builtin_collection_equal::first_child, builtin_collection_equal::number_equality_kani::first_child_unreachable)]
            fn $name() {
                let x = Number::arbitrary();
                let y = Number::arbitrary();
                let $order = arbitrary_order(parts(&x), parts(&y));
                let signed_zero = signed_zero_with_exponent(&x);
                let expected = $expected;
                let context = EvaluationContext::new();
                let mut state = Evaluation::with_context(
                    None,
                    DecimalScale::DEFAULT,
                    &context,
                    WideSlots::default(),
                );
                let span = Span {
                    start: 0,
                    end: 0,
                    line: 1,
                    column: 1,
                };
                let result = operate_binary(
                    &mut state,
                    span,
                    Op::$op,
                    Value::Number(x.clone()),
                    Value::Number(y.clone()),
                );
                assert!(matches!(result, Ok(Value::Boolean(actual)) if actual == expected));
                core::mem::forget((result, state, x, y));
                kani::cover!(expected);
                kani::cover!(!expected);
                kani::cover!(signed_zero);
            }
        };
    }

    numeric_operator!(numeric_operator_lt_follows_the_order, Lt, order => order < 0);
    numeric_operator!(numeric_operator_le_follows_the_order, Le, order => order <= 0);
    numeric_operator!(numeric_operator_gt_follows_the_order, Gt, order => order > 0);
    numeric_operator!(numeric_operator_ge_follows_the_order, Ge, order => order >= 0);
    numeric_operator!(numeric_operator_eq_follows_the_order, Eq, order => order == 0);
    numeric_operator!(numeric_operator_ne_follows_the_order, Ne, order => order != 0);
}
