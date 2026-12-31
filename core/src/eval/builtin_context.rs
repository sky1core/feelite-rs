// SPDX-License-Identifier: Apache-2.0
use super::{builtin_collection::failure as invalid, *};
use crate::ValueKind;
use crate::syntax::{ContextBuiltin, identifier};
use crate::value::context_key_position;
use std::collections::{BTreeMap, BTreeSet, btree_map};

const ENTRY_KEY_FIELD: &str = "key";
const ENTRY_VALUE_FIELD: &str = "value";

fn checked_context(
    state: &mut Evaluation<'_>,
    span: Span,
    operation: &str,
    entries: Vec<Entry>,
) -> EvaluationResult<Value> {
    let mut layout = ValueLayout::empty();
    for Entry { name, value } in &entries {
        layout.push(value.layout(), value.kind(), Some(name));
    }
    state.context_value(span, operation, entries, layout)
}

pub(super) fn evaluate(
    state: &mut Evaluation<'_>,
    operation: ContextBuiltin,
    name: &str,
    span: Span,
    args: &[Value],
) -> EvaluationResult<Value> {
    // Collection binding checks arity and types; null is checked here.
    match operation {
        ContextBuiltin::GetValue => {
            let Value::Context(_) = &args[0] else {
                return Err(invalid(
                    span,
                    name,
                    "the context argument does not accept null",
                ));
            };
            let Value::String(key) = &args[1] else {
                return Err(invalid(span, name, "a nonnull key is required"));
            };
            Ok(args[0].get(key).cloned().unwrap_or(Value::Null))
        }
        ContextBuiltin::GetEntries => {
            let Value::Context(context) = &args[0] else {
                return Err(invalid(
                    span,
                    name,
                    "the context argument does not accept null",
                ));
            };
            get_entries(state, span, name, context.as_slice())
        }
        ContextBuiltin::FromEntries => {
            let Value::List(entries) = &args[0] else {
                return Err(invalid(span, name, "a list value is required"));
            };
            from_entries(state, name, span, entries.as_slice())
        }
        ContextBuiltin::Put => {
            let (root, keys) = put_input(&args[0], &args[1], span, name)?;
            put(state, name, span, root, keys, &args[2])
        }
        ContextBuiltin::Merge => {
            let Value::List(contexts) = &args[0] else {
                return Err(invalid(span, name, "a list value is required"));
            };
            let outer = contexts.as_slice();
            let layout = contexts.layout();
            if !layout
                .child_kinds
                .fits(crate::value::Kinds::of(crate::ValueKind::Context))
            {
                return Err(invalid(
                    span,
                    name,
                    "the input list contains a non-context value",
                ));
            }
            merge(state, span, name, outer)
        }
    }
}

fn get_entries(
    state: &mut Evaluation<'_>,
    span: Span,
    name: &str,
    entries: &[Entry],
) -> EvaluationResult<Value> {
    if entries.is_empty() {
        return state.list(span, name, Vec::new());
    }
    state.spend_memory(span, name, ENTRY_KEY_FIELD.len() + ENTRY_VALUE_FIELD.len())?;
    let key_name: Arc<str> = ENTRY_KEY_FIELD.into();
    let value_name: Arc<str> = ENTRY_VALUE_FIELD.into();
    let mut record = |entry: &Entry| {
        let record = vec![
            Entry {
                name: Arc::clone(&key_name),
                value: Value::String(Arc::clone(&entry.name)),
            },
            Entry {
                name: Arc::clone(&value_name),
                value: entry.value.clone(),
            },
        ];
        checked_context(state, span, name, record)
    };
    let records = entries.iter().map(&mut record).collect::<Result<_, _>>()?;
    state.list(span, name, records)
}

fn from_entries(
    state: &mut Evaluation<'_>,
    name: &str,
    span: Span,
    rows: &[Value],
) -> EvaluationResult<Value> {
    let mut keys = BTreeSet::<&str>::default();
    let mut output = Vec::with_capacity(rows.len());
    for input in rows {
        if input.kind() != ValueKind::Context {
            return Err(invalid(
                span,
                name,
                "an entry record must have context type",
            ));
        }
        let (Some(Value::String(key)), Some(value)) =
            (input.get(ENTRY_KEY_FIELD), input.get(ENTRY_VALUE_FIELD))
        else {
            return Err(invalid(
                span,
                name,
                "an entry record needs a string key field and a value field",
            ));
        };
        let key = validated_context_key(name, span, key)?;
        if !keys.insert(key.as_ref()) {
            return Err(invalid(
                span,
                name,
                "a context key was defined more than once",
            ));
        }
        output.push(Entry {
            name: Arc::clone(key),
            value: value.clone(),
        });
    }
    checked_context(state, span, name, output)
}

fn build_merged_context<'a>(
    state: &mut Evaluation<'_>,
    span: Span,
    name: &str,
    input: impl IntoIterator<Item = &'a Entry>,
) -> EvaluationResult<Value> {
    let mut positions = BTreeMap::<&str, usize>::new();
    let mut merged: Vec<Entry> = Vec::new();
    for entry in input {
        match positions.entry(entry.name.as_ref()) {
            btree_map::Entry::Occupied(position) => {
                merged[*position.get()].value = entry.value.clone();
            }
            btree_map::Entry::Vacant(position) => {
                position.insert(merged.len());
                merged.push(entry.clone());
            }
        }
    }
    checked_context(state, span, name, merged)
}

fn validated_context_key<'a>(
    name: &str,
    span: Span,
    key: &'a Arc<str>,
) -> EvaluationResult<&'a Arc<str>> {
    if !identifier(key) {
        return Err(subset_stop(span, name, "context keys must be identifiers"));
    }
    Ok(key)
}

fn with_entry(
    state: &mut Evaluation<'_>,
    span: Span,
    operation: &str,
    context: &Collection<Entry>,
    index: usize,
    name: &Arc<str>,
    value: &Value,
) -> EvaluationResult<Value> {
    let rows = context.as_slice();
    let entry = Entry {
        name: Arc::clone(name),
        value: value.clone(),
    };
    let entries = rows[..index]
        .iter()
        .chain([&entry])
        .chain(rows.iter().skip(index + 1))
        .cloned();
    checked_context(state, span, operation, entries.collect())
}

struct PutPath<'a> {
    prefix: &'a [Value],
    last: &'a Value,
}

fn put_input<'a>(
    context: &'a Value,
    keys: &'a Value,
    span: Span,
    name: &str,
) -> EvaluationResult<(&'a Collection<Entry>, PutPath<'a>)> {
    let Value::Context(root) = context else {
        return Err(invalid(span, name, "a context value is required"));
    };
    if matches!(keys, Value::String(_)) {
        return Ok((
            root,
            PutPath {
                prefix: &[],
                last: keys,
            },
        ));
    }
    let Value::List(keys) = keys else {
        return Err(invalid(span, name, "a nonnull key or key path is required"));
    };
    let Some((last, prefix)) = keys.as_slice().split_last() else {
        return Err(invalid(
            span,
            name,
            "a key path needs at least one list element",
        ));
    };
    Ok((root, PutPath { prefix, last }))
}

fn put(
    state: &mut Evaluation<'_>,
    name: &str,
    span: Span,
    mut context: &Collection<Entry>,
    keys: PutPath<'_>,
    value: &Value,
) -> EvaluationResult<Value> {
    let PutPath { prefix, last } = keys;
    let mut spine = Vec::with_capacity(prefix.len().min(context.layout().height));
    let mut reads = RowReads::default();
    for selector in prefix {
        let key = put_path_key(state, &mut reads, selector, span, name)?;
        let rows = context.as_slice();
        reads.lookup(state, span, name, rows, key)?;
        let index = context_key_position(rows, key)
            .ok_or_else(|| invalid(span, name, "a context path component does not exist"))?;
        let child = path_context(&rows[index].value, span, name)?;
        spine.push((context, index));
        context = child;
    }
    let key = put_path_key(state, &mut reads, last, span, name)?;
    let rows = context.as_slice();
    reads.lookup(state, span, name, rows, key)?;
    let index = context_key_position(rows, key).unwrap_or(rows.len());
    let mut result = with_entry(state, span, name, context, index, key, value)?;
    for (context, index) in spine.into_iter().rev() {
        let key = &context.as_slice()[index].name;
        result = with_entry(state, span, name, context, index, key, &result)?;
    }
    Ok(result)
}

fn path_context<'a>(
    value: &'a Value,
    span: Span,
    name: &str,
) -> EvaluationResult<&'a Collection<Entry>> {
    match value {
        Value::Context(context) => Ok(context),
        Value::List(items) if matches!(items.as_slice(), [Value::Context(_)]) => Err(subset_stop(
            span,
            name,
            "a path can traverse only context values",
        )),
        _ => Err(invalid(
            span,
            name,
            "a path can traverse only context values",
        )),
    }
}

fn put_path_key<'a>(
    state: &mut Evaluation<'_>,
    reads: &mut RowReads,
    value: &'a Value,
    span: Span,
    name: &str,
) -> EvaluationResult<&'a Arc<str>> {
    match value {
        Value::String(key) => {
            reads.visit(state, span, name, 0, key.len() as u128)?;
            validated_context_key(name, span, key)
        }
        _ => Err(invalid(
            span,
            name,
            "every key path element must have string type",
        )),
    }
}

fn merge(
    state: &mut Evaluation<'_>,
    span: Span,
    name: &str,
    outer: &[Value],
) -> EvaluationResult<Value> {
    let entries = outer.iter().filter_map(Value::as_entries).flatten();
    build_merged_context(state, span, name, entries)
}
