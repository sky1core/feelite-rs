// SPDX-License-Identifier: Apache-2.0
use super::{builtin_collection::failure as invalid, *};
use crate::syntax::{ContextBuiltin, identifier};
use crate::value::context_key_position;
use crate::{ValueKind, value::ValueLayout};
use std::collections::BTreeSet;

const ENTRY_KEY_FIELD: &str = "key";
const ENTRY_VALUE_FIELD: &str = "value";

fn unsupported(span: Span, name: &str, message: &str) -> EvaluationFailure {
    EvaluationFailure::SubsetStop(
        Diagnostic::new(span, "SUBSET_UNSUPPORTED", message).at_operation(name),
    )
}

fn resource(span: Span, name: &str, message: &str) -> EvaluationFailure {
    Diagnostic::new(span, "RESOURCE_LIMIT", message)
        .at_operation(name)
        .into()
}

pub(super) fn evaluate(
    state: &mut Evaluation<'_, '_>,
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
            get_entries(span, name, context.as_slice())
        }
        ContextBuiltin::FromEntries => {
            let Value::List(entries) = &args[0] else {
                return Err(invalid(span, name, "a list value is required"));
            };
            from_entries(name, span, entries.as_slice())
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
            merge(span, name, outer)
        }
    }
}

fn get_entries(span: Span, name: &str, entries: &[Entry]) -> EvaluationResult<Value> {
    let mut size = iteration_output::Size::new();
    let mut rows = Vec::new();
    let key_name: Arc<str> = ENTRY_KEY_FIELD.into();
    let value_name: Arc<str> = ENTRY_VALUE_FIELD.into();
    for entry in entries {
        let key = Value::String(Arc::clone(&entry.name));
        let mut record_layout = ValueLayout::empty();
        record_layout.push(key.layout(), key.kind(), Some(ENTRY_KEY_FIELD));
        record_layout.push(
            entry.value.layout(),
            entry.value.kind(),
            Some(ENTRY_VALUE_FIELD),
        );
        size.check_child_layout(record_layout, ValueKind::Context)
            .map_err(|limit| collection_size_limit(limit, span, name))?;
        let record = vec![
            Entry {
                name: Arc::clone(&key_name),
                value: key,
            },
            Entry {
                name: Arc::clone(&value_name),
                value: entry.value.clone(),
            },
        ];
        rows.push(Value::Context(Collection::with_layout(
            record,
            record_layout,
        )));
    }
    Ok(Value::List(Collection::with_layout(
        rows,
        size.collection_layout(),
    )))
}

fn from_entries(name: &str, span: Span, rows: &[Value]) -> EvaluationResult<Value> {
    let mut size = iteration_output::Size::new();
    let mut keys = BTreeSet::<&str>::default();
    let mut entries = Vec::new();
    let missing = || {
        invalid(
            span,
            name,
            "an entry record needs a string key field and a value field",
        )
    };
    for input in rows {
        let Value::Context(entry) = input else {
            return Err(invalid(
                span,
                name,
                "an entry record must have context type",
            ));
        };
        let fields = entry.as_slice();
        // A key/value record has two required fields. Their absence in a
        // shorter record is already certain without reading any row.
        if fields.len() < 2 {
            return Err(missing());
        }
        let mut key = None;
        let mut value = None;
        for field in fields {
            match field.name.as_ref() {
                ENTRY_KEY_FIELD => {
                    let Value::String(text) = &field.value else {
                        return Err(missing());
                    };
                    let checked = validated_context_key(name, span, text)?;
                    if !keys.insert(checked.as_ref()) {
                        return Err(invalid(
                            span,
                            name,
                            "a context key was defined more than once",
                        ));
                    }
                    key = Some(checked);
                }
                ENTRY_VALUE_FIELD => value = Some(&field.value),
                _ => {}
            }
            if key.is_some() && value.is_some() {
                break;
            }
        }
        let (Some(key), Some(value)) = (key, value) else {
            return Err(missing());
        };
        size.push_entry(key, value)
            .map_err(|_| resource(span, name, "resulting value size"))?;
        entries.push(Entry {
            name: Arc::clone(key),
            value: value.clone(),
        });
    }
    Ok(Value::Context(Collection::with_layout(
        entries,
        size.collection_layout(),
    )))
}

fn build_merged_context(
    span: Span,
    name: &str,
    input: &[(&Arc<str>, &Value)],
) -> EvaluationResult<Value> {
    let mut size = iteration_output::Size::new();
    let count = input.len();
    let mut order = Vec::with_capacity(count);
    order.extend(0..count);
    let mut last_at_first = Vec::with_capacity(count);
    order.sort_unstable_by(|&a, &b| input[a].0.cmp(input[b].0).then(a.cmp(&b)));
    last_at_first.resize(count, None);
    for group in order.chunk_by(|&a, &b| input[a].0 == input[b].0) {
        last_at_first[group[0]] = group.last().copied();
    }
    let mut entries = Vec::new();
    for (&(key, _), last) in input.iter().zip(last_at_first) {
        let Some(last) = last else {
            continue;
        };
        let value = input[last].1;
        size.push_entry(key, value)
            .map_err(|_| resource(span, name, "resulting value size"))?;
        entries.push(Entry {
            name: Arc::clone(key),
            value: value.clone(),
        });
    }
    Ok(Value::Context(Collection::with_layout(
        entries,
        size.collection_layout(),
    )))
}

fn validated_context_key<'a>(
    name: &str,
    span: Span,
    key: &'a Arc<str>,
) -> EvaluationResult<&'a Arc<str>> {
    if !identifier(key) {
        return Err(unsupported(span, name, "context keys must be identifiers"));
    }
    Ok(key)
}

fn replace_entry(
    context: &Collection<Entry>,
    index: usize,
    value: &Value,
    added: ValueLayout,
    mut layout: ValueLayout,
) -> Value {
    let entries = context.as_slice();
    let mut rows = Vec::with_capacity(entries.len());
    for (i, entry) in entries.iter().enumerate() {
        let (row, child) = if i == index {
            (value, added)
        } else {
            (&entry.value, entry.value.layout())
        };
        layout.record_sized_child(child, row.kind(), Some(&entry.name));
        rows.push(Entry {
            name: Arc::clone(&entry.name),
            value: row.clone(),
        });
    }
    Value::Context(Collection::with_layout(rows, layout))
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
    let missing = || invalid(span, name, "a key path needs at least one list element");
    let Value::List(keys) = keys else {
        return Err(missing());
    };
    let keys = keys.as_slice();
    let Some((last, prefix)) = keys.split_last() else {
        return Err(missing());
    };
    Ok((root, PutPath { prefix, last }))
}

fn put(
    state: &mut Evaluation<'_, '_>,
    name: &str,
    span: Span,
    mut context: &Collection<Entry>,
    keys: PutPath<'_>,
    value: &Value,
) -> EvaluationResult<Value> {
    let root = context.layout();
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
    let replacement = context_key_position(rows, key);
    let added = value.layout();
    let removed = replacement.map(|i| rows[i].value.layout().usage);
    let key_bytes = if replacement.is_some() { 0 } else { key.len() };
    let leaf = if replacement.is_none() {
        let mut layout = context.layout();
        layout.push(added, value.kind(), Some(key));
        layout
    } else {
        context.layout().begin_edit(removed, added, 0, 0)
    };
    let total = if spine.is_empty() {
        leaf
    } else {
        root.begin_edit(removed, added, key_bytes, spine.len())
    };
    total
        .check_size()
        .map_err(|limit| super::collection_size_limit(limit, span, name))?;
    let mut result = if let Some(index) = replacement {
        replace_entry(context, index, value, added, leaf)
    } else {
        let mut entries = Vec::with_capacity(rows.len() + 1);
        entries.extend_from_slice(rows);
        entries.push(Entry {
            name: Arc::clone(key),
            value: value.clone(),
        });
        Value::Context(Collection::with_layout(entries, leaf))
    };
    for (level, (ancestor, index)) in spine.into_iter().rev().enumerate() {
        let layout = if level + 1 == prefix.len() {
            total
        } else {
            ancestor
                .layout()
                .begin_edit(removed, added, key_bytes, level + 1)
        };
        result = replace_entry(ancestor, index, &result, result.layout(), layout);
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
        Value::List(items) if matches!(items.as_slice(), [Value::Context(_)]) => Err(unsupported(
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
    state: &mut Evaluation<'_, '_>,
    reads: &mut RowReads,
    value: &'a Value,
    span: Span,
    name: &str,
) -> EvaluationResult<&'a Arc<str>> {
    match value {
        Value::String(key) => {
            reads.visit(state, span, name, 0, key.len())?;
            validated_context_key(name, span, key)
        }
        _ => Err(invalid(
            span,
            name,
            "every key path element must have string type",
        )),
    }
}

fn merge(span: Span, name: &str, outer: &[Value]) -> EvaluationResult<Value> {
    let mut input = Vec::new();
    for context in outer.iter().filter_map(|value| match value {
        Value::Context(context) => Some(context),
        _ => None,
    }) {
        // Merge keeps each distinct input key, even when a value is replaced.
        input.extend(context.as_slice().iter().map(|row| (&row.name, &row.value)));
    }
    build_merged_context(span, name, &input)
}
