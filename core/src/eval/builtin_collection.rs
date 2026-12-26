// SPDX-License-Identifier: Apache-2.0
use super::*;

use crate::syntax::{CollectionRelation as CR, RelationBuiltin as R};

pub(super) fn failure(span: Span, name: &str, message: &str) -> EvaluationFailure {
    semantic_stop(
        Diagnostic::new(span, "INVALID_ARGUMENT", message)
            .at_operation(name)
            .with_cause("DMN 1.6 Tables 75, 76, 81, 82"),
    )
}

pub(super) fn require_list<'a>(
    span: Span,
    name: &str,
    value: &'a Value,
) -> EvaluationResult<&'a [Value]> {
    require_list_collection(span, name, value).map(Collection::as_slice)
}

pub(super) fn require_list_collection<'a>(
    span: Span,
    name: &str,
    value: &'a Value,
) -> EvaluationResult<&'a Collection<Value>> {
    match value {
        Value::List(list) => Ok(list),
        _ => Err(failure(span, name, "a list value is required")),
    }
}

pub(super) struct ListBuilder {
    values: Vec<Value>,
    logical_size: iteration_output::Size,
}

impl ListBuilder {
    pub(super) fn new() -> Self {
        Self::with_capacity(0)
    }

    pub(super) fn with_capacity(capacity: usize) -> Self {
        Self {
            values: Vec::with_capacity(capacity),
            logical_size: iteration_output::Size::new(),
        }
    }

    pub(super) fn push(&mut self, span: Span, name: &str, value: Value) -> EvaluationResult<()> {
        self.logical_size
            .check_value(&value)
            .map_err(|limit| super::collection_size_limit(limit, span, name))?;
        self.values.push(value);
        Ok(())
    }

    pub(super) fn finish(self) -> Value {
        Value::List(Collection::with_layout(
            self.values,
            self.logical_size.collection_layout(),
        ))
    }
}

pub(super) fn checked_list(span: Span, name: &str, values: Vec<Value>) -> EvaluationResult<Value> {
    let list = Collection::of_values(values);
    list.layout()
        .check_size()
        .map_err(|limit| super::collection_size_limit(limit, span, name))?;
    Ok(Value::List(list))
}

fn list_items(args: &[Value]) -> impl Iterator<Item = &Value> {
    args.iter().filter_map(Value::as_list).flatten()
}

pub(super) fn concatenate(span: Span, name: &str, args: &[Value]) -> EvaluationResult<Value> {
    let mut layout = ValueLayout::empty();
    let mut count = 0usize;
    for value in args {
        if let Value::List(list) = value {
            count = count.saturating_add(list.as_slice().len());
            layout.extend_list(list);
            layout
                .check_size()
                .map_err(|limit| super::collection_size_limit(limit, span, name))?;
        }
    }
    let mut rows = Vec::with_capacity(count);
    rows.extend(list_items(args).cloned());
    Ok(Value::List(Collection::with_layout(rows, layout)))
}

pub(super) fn relation(
    relation: CR,
    name: &str,
    span: Span,
    args: &[Value],
) -> EvaluationResult<Value> {
    match relation {
        CR::Contains => {
            let items = require_list(span, name, &args[0])?;
            Ok(Value::Boolean(builtin_collection_equal::contains(
                items, &args[1],
            )))
        }
        CR::IndexOf => {
            let items = require_list(span, name, &args[0])?;
            index_of(span, name, items, &args[1])
        }
        CR::Is => Ok(Value::Boolean(builtin_collection_equal::identical(
            &args[0], &args[1],
        ))),
    }
}

pub(super) fn range_relation(
    relation: R,
    name: &str,
    span: Span,
    args: &[Value],
) -> EvaluationResult<Value> {
    let (a, b) = (&args[0], &args[1]);
    if matches!(a, Value::Null) || matches!(b, Value::Null) {
        return Err(semantic_stop(
            Diagnostic::new(
                span,
                "INVALID_ARGUMENT",
                "range relationships require nonnull arguments",
            )
            .at_operation(name)
            .with_cause("DMN-1.6/Table79"),
        ));
    }
    match relation {
        R::Coincides => Ok(Value::Boolean(builtin_collection_equal::scalar_identical(
            a, b,
        ))),
        R::After => {
            Ordered::new(span, name, b, a).map(|pair| pair.compare(OrderedComparison::Less))
        }
        R::Before => {
            Ordered::new(span, name, a, b).map(|pair| pair.compare(OrderedComparison::Less))
        }
    }
}

fn index_of(span: Span, name: &str, items: &[Value], needle: &Value) -> EvaluationResult<Value> {
    let mut output = ListBuilder::new();
    for index in builtin_collection_equal::matching_indices(items, needle) {
        output.push(
            span,
            name,
            Value::Number(Number::from_u64((index + 1) as u64)),
        )?;
    }
    Ok(output.finish())
}

pub(super) fn distinct_rows(span: Span, name: &str, args: &[Value]) -> EvaluationResult<Value> {
    let mut output = ListBuilder::new();
    for value in builtin_collection_equal::distinct(list_items(args)) {
        output.push(span, name, value.clone())?;
    }
    Ok(output.finish())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn distinct_and_union_keep_first_values() {
        for source in [
            "distinct values([1,2,1,[3],[3],2])",
            "union([1,2], [1,[3]], [[3],2])",
            "union([], [1,2], [], [1,[3]], [[3],2], [])",
        ] {
            let program = crate::compile(source).unwrap();
            let outcome = program.evaluate().unwrap();
            let EvaluationOutcome::Value(value) = outcome else {
                panic!("{outcome:?}")
            };
            assert_eq!(value.to_json().unwrap(), b"[1,2,[3]]");
        }
    }
}
