// SPDX-License-Identifier: Apache-2.0
use super::{builtin_collection::failure as invalid, *};
use crate::syntax::{ContextBuiltin, ascii_identifier};
use crate::value::context_key_position;
use crate::{
    ValueKind,
    value::{LayoutKey, ValueLayout},
};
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
    let limits = state.value_limits();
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
            get_entries(limits.collection_size(), span, name, context.as_slice())
        }
        ContextBuiltin::FromEntries => {
            let Value::List(entries) = &args[0] else {
                return Err(invalid(span, name, "a list value is required"));
            };
            let size = limits.collection_size();
            from_entries(size, name, span, entries.as_slice())
        }
        ContextBuiltin::Put => {
            let (root, keys) = put_input(&args[0], &args[1], span, name)?;
            let size = limits.collection_size();
            put(state, size, name, span, root, keys, &args[2])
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
            let size = limits.collection_size();
            merge(size, span, name, outer)
        }
    }
}

fn get_entries(
    mut size: iteration_output::Size,
    span: Span,
    name: &str,
    entries: &[Entry],
) -> EvaluationResult<Value> {
    let mut rows = Vec::new();
    let key_name: Arc<str> = ENTRY_KEY_FIELD.into();
    let value_name: Arc<str> = ENTRY_VALUE_FIELD.into();
    let classified = |name| {
        Some(LayoutKey::Classified {
            name,
            identifiers_valid: true,
        })
    };
    for entry in entries {
        let key = Value::String(Arc::clone(&entry.name));
        let mut record_layout = ValueLayout::empty();
        record_layout.push(key.layout(), key.kind(), classified(ENTRY_KEY_FIELD));
        record_layout.push(
            entry.value.layout(),
            entry.value.kind(),
            classified(ENTRY_VALUE_FIELD),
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

fn from_entries(
    mut size: iteration_output::Size,
    name: &str,
    span: Span,
    rows: &[Value],
) -> EvaluationResult<Value> {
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
                    key = Some(text);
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
        let key = validated_context_key(name, span, key)?;
        if !keys.insert(key.as_ref()) {
            return Err(invalid(
                span,
                name,
                "a context key was defined more than once",
            ));
        }
        size.push_entry(key, value, true)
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
    mut size: iteration_output::Size,
    span: Span,
    name: &str,
    input: &[(&Arc<str>, &Value)],
    identifiers_valid: bool,
) -> EvaluationResult<Value> {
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
        size.push_entry(key, value, identifiers_valid)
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
    if !ascii_identifier(key) {
        return Err(unsupported(
            span,
            name,
            "context keys must be ASCII identifiers",
        ));
    }
    Ok(key)
}

fn rebuild_put_rows(
    mut size: crate::iteration::iteration_output::Size,
    span: Span,
    name: &str,
    context: &Collection<Entry>,
    key: &Arc<str>,
    value: &Value,
    replacement: Option<usize>,
) -> EvaluationResult<Value> {
    let entries = context.as_slice();
    let identifiers_valid = context.layout().direct_identifiers_valid;
    let count = entries.len() + usize::from(replacement.is_none());
    let mut rows = Vec::with_capacity(count);
    let mut insert = |key: &Arc<str>, value: &Value| -> EvaluationResult<()> {
        size.push_entry(key, value, identifiers_valid)
            .map_err(|limit| super::collection_size_limit(limit, span, name))?;
        rows.push(Entry {
            name: Arc::clone(key),
            value: value.clone(),
        });
        Ok(())
    };
    for (index, entry) in entries.iter().enumerate() {
        let row_value = if replacement == Some(index) {
            value
        } else {
            &entry.value
        };
        insert(&entry.name, row_value)?;
    }
    if replacement.is_none() {
        insert(key, value)?;
    }
    Ok(Value::Context(Collection::with_layout(
        rows,
        size.collection_layout(),
    )))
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
    size: iteration_output::Size,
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
        let key = validated_context_key(name, span, path_key(selector, span, name)?)?;
        let rows = context.as_slice();
        reads.lookup(state, span, name, rows, key)?;
        let index = context_key_position(rows, key)
            .ok_or_else(|| invalid(span, name, "a context path component does not exist"))?;
        let child = path_context(&rows[index].value, span, name)?;
        spine.push((context, index));
        context = child;
    }
    let key = validated_context_key(name, span, path_key(last, span, name)?)?;
    let rows = context.as_slice();
    reads.lookup(state, span, name, rows, key)?;
    let replacement = context_key_position(rows, key);
    let mut result = rebuild_put_rows(size, span, name, context, key, value, replacement)?;
    for (ancestor, index) in spine.into_iter().rev() {
        let key = &ancestor.as_slice()[index].name;
        result = rebuild_put_rows(size, span, name, ancestor, key, &result, Some(index))?;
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

fn path_key<'a>(value: &'a Value, span: Span, name: &str) -> EvaluationResult<&'a Arc<str>> {
    match value {
        Value::String(key) => Ok(key),
        _ => Err(invalid(
            span,
            name,
            "every key path element must have string type",
        )),
    }
}

fn merge(
    size: iteration_output::Size,
    span: Span,
    name: &str,
    outer: &[Value],
) -> EvaluationResult<Value> {
    let mut input = Vec::new();
    let mut identifiers_valid = true;
    for context in outer.iter().filter_map(|value| match value {
        Value::Context(context) => Some(context),
        _ => None,
    }) {
        // Merge keeps each distinct input key, even when a value is replaced.
        identifiers_valid &= context.layout().direct_identifiers_valid;
        input.extend(context.as_slice().iter().map(|row| (&row.name, &row.value)));
    }
    build_merged_context(size, span, name, &input, identifiers_valid)
}
