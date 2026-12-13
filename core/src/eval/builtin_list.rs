// SPDX-License-Identifier: Apache-2.0
use super::{
    builtin_binding::IntegerSlots,
    builtin_collection::{ListBuilder, failure, require_list},
    *,
};
use crate::syntax::{BooleanListBuiltin, ListBuiltin as L};

pub(super) fn position_from_edge(
    span: Span,
    name: &str,
    integer: Option<i64>,
    length: usize,
) -> EvaluationResult<(bool, usize)> {
    integer
        .filter(|&n| n != 0)
        .and_then(|n| {
            let offset = usize::try_from(n.unsigned_abs() - 1).ok()?;
            (offset < length).then_some((n < 0, offset))
        })
        .ok_or_else(|| {
            failure(
                span,
                name,
                "the requested position is zero or outside the input",
            )
        })
}

fn position(
    span: Span,
    name: &str,
    integer: Option<i64>,
    length: usize,
) -> EvaluationResult<usize> {
    let (from_end, offset) = position_from_edge(span, name, integer, length)?;
    Ok(if from_end {
        length - 1 - offset
    } else {
        offset
    })
}

fn copy_rows<'a>(
    size: iteration_output::Size,
    span: Span,
    name: &str,
    rows: impl IntoIterator<Item = &'a Value>,
) -> EvaluationResult<Value> {
    let mut output = ListBuilder::new(size);
    for value in rows {
        output.push(span, name, value.clone())?;
    }
    Ok(output.finish())
}

fn shrink_rows<'a>(rows: impl IntoIterator<Item = &'a Value>) -> Value {
    let mut layout = crate::value::ValueLayout::empty();
    let values = rows
        .into_iter()
        .map(|value| {
            layout.push(value.layout(), value.kind(), None);
            value.clone()
        })
        .collect();
    Value::List(Collection::with_layout(values, layout))
}

fn count(rows: &[Value]) -> Value {
    Value::Number(Number::from_u64(rows.len() as u64))
}

pub(super) fn sublist_rows<'a>(
    span: Span,
    name: &str,
    args: &'a [Value],
    integers: &IntegerSlots,
) -> EvaluationResult<&'a [Value]> {
    let list = require_list(span, name, &args[0])?;
    sublist(span, name, list, integers)
}

fn sublist<'a>(
    span: Span,
    name: &str,
    list: &'a [Value],
    integers: &IntegerSlots,
) -> EvaluationResult<&'a [Value]> {
    let start = position(span, name, integers.first, list.len())?;
    let end = if let Some(length) = integers.length {
        let length = length
            .and_then(|n| usize::try_from(n).ok())
            .filter(|&n| n > 0 && n <= list.len() - start)
            .ok_or_else(|| {
                failure(
                    span,
                    name,
                    "the requested list length must fit from the start position and exceed zero",
                )
            })?;
        start + length
    } else {
        list.len()
    };
    Ok(&list[start..end])
}

pub(super) fn evaluate(
    limits: ValueLimits,
    operation: L,
    name: &str,
    span: Span,
    args: &[Value],
    integer: Option<i64>,
) -> EvaluationResult<Value> {
    let list = || require_list(span, name, &args[0]);
    let size = limits.collection_size();
    match operation {
        L::Count => {
            let list = list()?;

            Ok(count(list))
        }
        L::Sublist => Ok(shrink_rows(args)),
        L::Append => {
            let list = list()?;
            let tail = &args[1..];

            copy_rows(size, span, name, list.iter().chain(tail))
        }
        L::Remove => {
            let list = list()?;
            let at = position(span, name, integer, list.len())?;
            Ok(shrink_rows(list[..at].iter().chain(&list[at + 1..])))
        }
        L::InsertBefore | L::Replace => {
            let list = list()?;
            let at = position(span, name, integer, list.len())?;
            let rest = at + usize::from(operation == L::Replace);
            copy_rows(
                size,
                span,
                name,
                list[..at]
                    .iter()
                    .chain(std::iter::once(&args[2]))
                    .chain(&list[rest..]),
            )
        }
        L::Reverse => {
            let list = list()?;

            Ok(shrink_rows(list.iter().rev()))
        }
        L::Flatten => {
            let rows = list()?;
            let layout = args[0].layout();

            Ok(flatten(rows, layout.height))
        }
    }
}

fn flatten(rows: &[Value], depth: usize) -> Value {
    let mut layout = crate::value::ValueLayout::empty();
    let mut values = Vec::new();
    let mut frames = Vec::with_capacity(depth);
    frames.push(rows.iter());
    while let Some(frame) = frames.last_mut() {
        match frame.next() {
            Some(Value::List(list)) => frames.push(list.as_slice().iter()),
            Some(value) => {
                layout.push(value.layout(), value.kind(), None);
                values.push(value.clone());
            }
            None => {
                frames.pop();
            }
        }
    }
    Value::List(Collection::with_layout(values, layout))
}

pub(super) fn evaluate_boolean(items: &[Value], mode: BooleanListBuiltin) -> Value {
    let all = match mode {
        BooleanListBuiltin::All => true,
        BooleanListBuiltin::Any => false,
    };
    let mut has_null = false;
    for item in items {
        if let Value::Boolean(value) = item {
            if *value != all {
                return Value::Boolean(!all);
            }
        } else {
            has_null = true;
        }
    }
    if has_null {
        Value::Null
    } else {
        Value::Boolean(all)
    }
}
