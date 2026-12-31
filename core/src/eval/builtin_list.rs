// SPDX-License-Identifier: Apache-2.0
use super::{
    builtin_binding::IntegerSlots,
    builtin_collection::{ListBuilder, failure, require_list},
    *,
};
use crate::syntax::{BooleanListBuiltin, ListBuiltin as L};

pub(super) fn position_outside(span: Span, name: &str) -> EvaluationFailure {
    failure(
        span,
        name,
        "the requested position is zero or outside the input",
    )
}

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
        .ok_or_else(|| position_outside(span, name))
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
    state: &mut Evaluation<'_>,
    operation: L,
    name: &str,
    span: Span,
    args: &[Value],
    integer: Option<i64>,
) -> EvaluationResult<Value> {
    let list = || require_list(span, name, &args[0]);
    match operation {
        L::Count => {
            let list = list()?;

            Ok(count(list))
        }
        L::Sublist => state.list(span, name, args.to_vec()),
        L::Append | L::InsertBefore => {
            let list = list()?;
            let len = list.len();
            let (at, extra) = if operation == L::Append {
                (len, &args[1..])
            } else {
                (
                    position(span, name, integer, len)?,
                    std::slice::from_ref(&args[2]),
                )
            };
            let (before, after) = list.split_at(at);
            state.list(span, name, [before, extra, after].concat())
        }
        L::Remove => {
            let list = list()?;
            let at = position(span, name, integer, list.len())?;
            state.list(
                span,
                name,
                list[..at].iter().chain(&list[at + 1..]).cloned().collect(),
            )
        }
        L::Replace => {
            let list = list()?;
            let at = position(span, name, integer, list.len())?;
            state.list(
                span,
                name,
                list[..at]
                    .iter()
                    .chain([&args[2]])
                    .chain(&list[at + 1..])
                    .cloned()
                    .collect(),
            )
        }
        L::Reverse => {
            let list = list()?;

            state.list(span, name, list.iter().rev().cloned().collect())
        }
        L::Flatten => {
            let rows = list()?;
            let layout = args[0].layout();

            flatten(state, span, name, rows, layout.height)
        }
    }
}

fn flatten(
    state: &mut Evaluation<'_>,
    span: Span,
    name: &str,
    rows: &[Value],
    depth: usize,
) -> EvaluationResult<Value> {
    let mut values = ListBuilder::new();
    let mut frames = Vec::with_capacity(depth);
    frames.push(rows.iter());
    while let Some(frame) = frames.last_mut() {
        match frame.next() {
            Some(Value::List(list)) => frames.push(list.as_slice().iter()),
            Some(value) => values.push(state, span, name, value.clone())?,
            None => {
                frames.pop();
            }
        }
    }
    values.finish(state, span, name)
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
