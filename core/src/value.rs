// SPDX-License-Identifier: Apache-2.0
pub(crate) use crate::limits::MAX_VALUE_DEPTH as MAX_DEPTH;
use crate::limits::{MAX_VALUE_BYTES, MAX_VALUE_ITEMS, MAX_VALUE_STRING_BYTES};
#[cfg(test)]
use crate::{BindingError, Environment};
use crate::{Diagnostic, Number, number::literal, syntax};
use std::{collections::BTreeSet, error::Error, fmt, sync::Arc};
pub(crate) fn context_key_position(entries: &[Entry], key: &str) -> Option<usize> {
    entries.iter().position(|entry| entry.name.as_ref() == key)
}

#[derive(Clone, Debug)]
pub enum Value {
    Null,
    String(Arc<str>),
    Number(Number),
    Boolean(bool),
    List(Collection<Value>),
    Context(Collection<Entry>),
    Function(FunctionValue),
}

/// ```compile_fail
/// let _ = feelite::Value::Function(feelite::FunctionValue);
/// ```
/// ```compile_fail
/// let _ = feelite::Value::Function(feelite::FunctionValue(()));
/// ```
#[derive(Clone)]
pub struct FunctionValue(());

impl fmt::Debug for FunctionValue {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str("FunctionValue")
    }
}

impl From<i64> for Value {
    fn from(value: i64) -> Self {
        Self::Number(Number::from_i64(value))
    }
}

pub struct Collection<T> {
    pub(crate) rows: Arc<CollectionBacking<T>>,
}

pub(crate) struct CollectionBacking<T> {
    rows: Vec<T>,
    layout: ValueLayout,
}

impl<T> fmt::Debug for Collection<T> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("Collection")
            .field("len", &self.rows.rows.len())
            .field("depth", &self.rows.layout.height)
            .finish()
    }
}

impl<T> Clone for Collection<T> {
    fn clone(&self) -> Self {
        Self {
            rows: Arc::clone(&self.rows),
        }
    }
}

impl<T> Collection<T> {
    pub fn as_slice(&self) -> &[T] {
        &self.rows.rows
    }

    // Move the Vec header and immutable summary into one Arc; element
    // addresses and per-Value storage width remain unchanged.
    pub(crate) fn with_layout(rows: Vec<T>, layout: ValueLayout) -> Self {
        debug_assert!(layout.usage.items > rows.len());
        debug_assert_eq!(layout.height == 1, rows.is_empty());
        Self {
            rows: Arc::new(CollectionBacking { rows, layout }),
        }
    }

    pub(crate) fn layout(&self) -> ValueLayout {
        self.rows.layout
    }
}

impl Collection<Value> {
    pub(crate) fn inserted(&self, at: usize, extra: &[Value]) -> Result<Self, SizeLimit> {
        let (before, after) = self.as_slice().split_at(at);
        let mut layout = self.layout();
        let check_order = !after.is_empty() && layout.numeric_domain.is_some();
        let mut inserted_domain = None;
        for value in extra {
            let child = value.layout();
            layout.push_checked(child, value.kind(), None)?;
            if check_order {
                inserted_domain = inserted_domain.or(child.numeric_domain);
            }
        }
        let mut rows = Vec::with_capacity(self.as_slice().len() + extra.len());
        for value in before {
            if inserted_domain.is_some() && value.numeric_domain().is_some() {
                inserted_domain = None;
            }
            rows.push(value.clone());
        }
        layout.numeric_domain = inserted_domain.or(layout.numeric_domain);
        rows.extend_from_slice(extra);
        rows.extend_from_slice(after);
        Ok(Self::with_layout(rows, layout))
    }
}

#[derive(Clone, Copy)]
pub(crate) struct LayoutUse {
    pub(crate) items: usize,
    pub(crate) bytes: usize,
    pub(crate) largest_string: usize,
}

impl LayoutUse {
    pub(crate) const ATOM_BYTES: usize = 1;
    pub(crate) const fn scalar(bytes: usize, largest_string: usize) -> Self {
        Self {
            items: 1,
            bytes,
            largest_string,
        }
    }

    pub(crate) fn append(self, next: Self, key_bytes: usize) -> Self {
        Self {
            items: self.items.saturating_add(next.items),
            bytes: self
                .bytes
                .saturating_add(key_bytes)
                .saturating_add(next.bytes),
            largest_string: self.largest_string.max(next.largest_string),
        }
    }
}

/// Set of immediate immutable element kinds, composed at construction.
#[derive(Clone, Copy)]
pub(crate) struct Kinds(u8);

impl Kinds {
    pub(crate) const EMPTY: Self = Self(0);
    pub(crate) fn of(kind: ValueKind) -> Self {
        Self(1 << (kind as u8))
    }
    pub(crate) fn nullable(kind: ValueKind) -> Self {
        Self::of(kind).union(Self::of(ValueKind::Null))
    }
    pub(crate) fn union(self, other: Self) -> Self {
        Self(self.0 | other.0)
    }
    pub(crate) fn without(self, kind: ValueKind) -> Self {
        Self(self.0 & !Self::of(kind).0)
    }
    pub(crate) fn fits(self, allowed: Self) -> bool {
        self.0 & !allowed.0 == 0
    }
    pub(crate) fn contains(self, kind: ValueKind) -> bool {
        self.0 & Self::of(kind).0 != 0
    }
    pub(crate) fn at_most_one_kind(self) -> bool {
        self.0.count_ones() <= 1
    }
}

#[derive(Clone, Copy)]
pub(crate) enum SizeLimit {
    Items,
    Bytes,
    Strings,
    Depth,
}

#[derive(Clone, Copy)]
pub(crate) struct ValueLayout {
    pub(crate) usage: LayoutUse,
    pub(crate) height: usize,
    pub(crate) projection: Kinds,
    pub(crate) child_kinds: Kinds,
    pub(crate) contains_function: bool,
    // Immutable numeric-domain classification, not a stored diagnostic.
    // Composition retains the first nonpublic digit domain in value order.
    numeric_domain: Option<crate::number::DigitDomain>,
}

impl ValueLayout {
    pub(crate) fn check_size(&self) -> Result<(), SizeLimit> {
        if self.height > MAX_DEPTH {
            Err(SizeLimit::Depth)
        } else if self.usage.items > MAX_VALUE_ITEMS {
            Err(SizeLimit::Items)
        } else if self.usage.largest_string > MAX_VALUE_STRING_BYTES {
            Err(SizeLimit::Strings)
        } else if self.usage.bytes > MAX_VALUE_BYTES {
            Err(SizeLimit::Bytes)
        } else {
            Ok(())
        }
    }

    pub(crate) fn with_child_size(mut self, child: Self, key_bytes: usize) -> Self {
        (self.usage, self.height) = self.child_size(child, key_bytes);
        self
    }

    pub(crate) const fn empty() -> Self {
        Self::scalar(LayoutUse::scalar(0, 0))
    }

    const fn scalar(usage: LayoutUse) -> Self {
        Self {
            usage,
            height: 1,
            projection: Kinds::EMPTY,
            child_kinds: Kinds::EMPTY,
            contains_function: false,
            numeric_domain: None,
        }
    }

    pub(crate) fn push(&mut self, child: Self, kind: ValueKind, key: Option<&str>) {
        let key_bytes = key.map_or(0, str::len);
        let (usage, height) = self.child_size(child, key_bytes);
        self.push_sized(child, kind, key, usage, height);
    }

    pub(crate) fn push_checked(
        &mut self,
        child: Self,
        kind: ValueKind,
        key: Option<&str>,
    ) -> Result<(), SizeLimit> {
        let next = self.with_child_size(child, key.map_or(0, str::len));
        next.check_size()?;
        self.push_sized(child, kind, key, next.usage, next.height);
        Ok(())
    }

    fn child_size(&self, child: Self, key_bytes: usize) -> (LayoutUse, usize) {
        // Shared children are counted once per occurrence. Saturation is
        // fail-closed: all public and evaluator limits are below usize::MAX.
        (
            self.usage.append(child.usage, key_bytes),
            self.height.max(child.height.saturating_add(1)),
        )
    }

    pub(crate) fn begin_edit(
        self,
        removed: Option<LayoutUse>,
        added: Self,
        key_bytes: usize,
        ancestors: usize,
    ) -> Self {
        let mut kept = Self::empty();
        kept.usage.items = self.usage.items;
        kept.usage.bytes = self.usage.bytes;
        if let Some(old) = removed {
            kept.usage.items -= old.items;
            kept.usage.bytes -= old.bytes;
        }
        let mut result = kept.with_child_size(added, key_bytes);
        result.height += ancestors;
        result
    }

    pub(crate) fn record_sized_child(&mut self, child: Self, kind: ValueKind, key: Option<&str>) {
        let usage = LayoutUse {
            largest_string: self.usage.largest_string.max(child.usage.largest_string),
            ..self.usage
        };
        self.push_sized(child, kind, key, usage, self.height.max(child.height + 1));
    }

    fn push_sized(
        &mut self,
        child: Self,
        kind: ValueKind,
        key: Option<&str>,
        usage: LayoutUse,
        height: usize,
    ) {
        if key.is_none() {
            self.projection = self.projection.union(if kind == ValueKind::List {
                child.projection
            } else {
                Kinds::of(kind)
            });
        }
        self.child_kinds = self.child_kinds.union(Kinds::of(kind));
        self.contains_function |= child.contains_function;
        self.numeric_domain = self.numeric_domain.or(child.numeric_domain);
        self.usage = usage;
        self.height = height;
    }

    /// Splice the existing children of a list, not the list root itself.
    /// Only concatenation reuses the entire sequence of children.
    pub(crate) fn extend_list(&mut self, list: &Collection<Value>) {
        let other = list.layout();
        let children = LayoutUse {
            items: other.usage.items - 1,
            ..other.usage
        };
        self.usage = self.usage.append(children, 0);
        self.height = self.height.max(other.height);
        self.projection = self.projection.union(other.projection);
        self.child_kinds = self.child_kinds.union(other.child_kinds);
        self.contains_function |= other.contains_function;
        self.numeric_domain = self.numeric_domain.or(other.numeric_domain);
    }
}

#[derive(Clone, Debug)]
pub struct Entry {
    pub name: Arc<str>,
    pub value: Value,
}

impl Value {
    pub(crate) fn source_function() -> Self {
        Self::Function(FunctionValue(()))
    }

    pub(crate) fn numeric_domain(&self) -> Option<crate::number::DigitDomain> {
        match self {
            Self::Number(number) => number.public_domain().err(),
            Self::List(list) => list.layout().numeric_domain,
            Self::Context(context) => context.layout().numeric_domain,
            Self::Null | Self::Boolean(_) | Self::String(_) | Self::Function(_) => None,
        }
    }

    pub(crate) fn layout(&self) -> ValueLayout {
        match self {
            Self::Null | Self::Boolean(_) => {
                ValueLayout::scalar(LayoutUse::scalar(LayoutUse::ATOM_BYTES, 0))
            }
            Self::String(text) => {
                let bytes = text.len();
                ValueLayout::scalar(LayoutUse::scalar(bytes, bytes))
            }
            Self::Number(n) => {
                let numeric_domain = n.public_domain().err();
                ValueLayout {
                    numeric_domain,
                    ..ValueLayout::scalar(LayoutUse::scalar(crate::number::LOGICAL_NUMBER_BYTES, 0))
                }
            }
            Self::Function(_) => ValueLayout {
                contains_function: true,
                ..ValueLayout::scalar(LayoutUse::scalar(LayoutUse::ATOM_BYTES, 0))
            },
            Self::List(collection) => collection.layout(),
            Self::Context(collection) => collection.layout(),
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[non_exhaustive]
pub enum ValueKind {
    Null,
    Boolean,
    Number,
    String,
    List,
    Context,
    Function,
}

#[derive(Clone, Debug, PartialEq, Eq)]
#[non_exhaustive]
pub enum ValueBuildError {
    InvalidValue,
    InvalidNumber(Diagnostic),
    DuplicateContextKey,
    ResourceLimit,
}
impl Value {
    pub fn kind(&self) -> ValueKind {
        match self {
            Self::Null => ValueKind::Null,
            Self::Boolean(_) => ValueKind::Boolean,
            Self::Number(_) => ValueKind::Number,
            Self::String(_) => ValueKind::String,
            Self::List(_) => ValueKind::List,
            Self::Context(_) => ValueKind::Context,
            Self::Function(_) => ValueKind::Function,
        }
    }

    pub fn is_null(&self) -> bool {
        matches!(self, Self::Null)
    }

    pub fn as_bool(&self) -> Option<bool> {
        match self {
            Self::Boolean(value) => Some(*value),
            _ => None,
        }
    }

    pub fn as_str(&self) -> Option<&str> {
        match self {
            Self::String(value) => Some(value),
            _ => None,
        }
    }

    pub fn as_number(&self) -> Option<&Number> {
        match self {
            Self::Number(value) => Some(value),
            _ => None,
        }
    }

    pub fn as_list(&self) -> Option<&[Value]> {
        match self {
            Self::List(value) => Some(value.as_slice()),
            _ => None,
        }
    }

    pub fn as_entries(&self) -> Option<&[Entry]> {
        match self {
            Self::Context(value) => Some(value.as_slice()),
            _ => None,
        }
    }

    pub fn get(&self, name: &str) -> Option<&Value> {
        let entries = self.as_entries()?;
        context_key_position(entries, name).map(|index| &entries[index].value)
    }

    pub fn new_string(bytes: &[u8]) -> Result<Self, ValueBuildError> {
        if bytes.len() > MAX_VALUE_STRING_BYTES {
            return Err(ValueBuildError::ResourceLimit);
        }
        let text = std::str::from_utf8(bytes).map_err(|_| ValueBuildError::InvalidValue)?;
        Ok(Self::String(text.into()))
    }

    pub fn new_number(text: &str) -> Result<Self, ValueBuildError> {
        literal::parse(text, literal::TextStyle::Bare)
            .map(Self::Number)
            .map_err(|failure| {
                failure.bare_range_diagnostic(text).map_or(
                    ValueBuildError::InvalidValue,
                    ValueBuildError::InvalidNumber,
                )
            })
    }

    pub fn new_list(values: Vec<Value>) -> Result<Self, ValueBuildError> {
        let mut layout = ValueLayout::empty();
        for value in &values {
            let child = value.layout();
            layout
                .push_checked(child, value.kind(), None)
                .map_err(|_| ValueBuildError::ResourceLimit)?;
        }
        Ok(Self::List(Collection::with_layout(values, layout)))
    }

    pub fn new_context(entries: Vec<Entry>) -> Result<Self, ValueBuildError> {
        let mut layout = ValueLayout::empty();
        // Bound each accepted prefix before investing in key indexing.
        let mut keys = BTreeSet::default();
        for entry in &entries {
            let key_bytes = entry.name.len();
            if key_bytes > MAX_VALUE_STRING_BYTES {
                return Err(ValueBuildError::ResourceLimit);
            }
            if !syntax::identifier(&entry.name) {
                return Err(ValueBuildError::InvalidValue);
            }
            layout
                .push_checked(entry.value.layout(), entry.value.kind(), Some(&entry.name))
                .map_err(|_| ValueBuildError::ResourceLimit)?;
            if !keys.insert(entry.name.as_ref()) {
                return Err(ValueBuildError::DuplicateContextKey);
            }
        }
        Ok(Self::Context(Collection::with_layout(entries, layout)))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn entry(name: &str, value: Value) -> Entry {
        Entry {
            name: name.into(),
            value,
        }
    }

    #[test]
    fn context_preserves_order_and_requires_distinct_identifier_keys() {
        let context =
            Value::new_context(vec![entry("z", Value::from(2)), entry("a", Value::Null)]).unwrap();
        assert_eq!(
            context
                .as_entries()
                .unwrap()
                .iter()
                .map(|entry| &*entry.name)
                .collect::<Vec<_>>(),
            ["z", "a"]
        );
        assert!(context.get("a").is_some_and(Value::is_null));
        let names = Value::new_context(vec![
            entry("한", Value::from(1)),
            entry("가", Value::from(2)),
            entry("각", Value::from(3)),
            entry("é", Value::from(4)),
        ])
        .unwrap();
        assert_eq!(names.get("한").unwrap().to_json().unwrap(), b"1");
        assert_eq!(names.get("가").unwrap().to_json().unwrap(), b"2");
        assert_eq!(names.get("각").unwrap().to_json().unwrap(), b"3");
        assert_eq!(names.get("é").unwrap().to_json().unwrap(), b"4");
        for key in ["A", " a", "missing"] {
            assert!(context.get(key).is_none());
        }
        assert!(context.as_list().is_none());
        for key in [
            "",
            "8a",
            "a-b",
            "K",
            "e\u{301}",
            "\u{301}e",
            "a.b",
            "a b",
            "a  b",
            "/* hi */ name",
            "a+b",
            "a + b",
            "x 12",
            "x /* separator */ 12",
            " if ",
            "\0💡",
            "a bc",
            "ab c",
            "a 12",
            "a 1 2",
            "a’b",
            "a ’ b",
        ] {
            assert!(
                matches!(
                    Value::new_context(vec![entry(key, Value::Null)]),
                    Err(ValueBuildError::InvalidValue)
                ),
                "{key:?}"
            );
        }
        for key in ["_", "A0", "a9_b", "if", "true", "sum", "item"] {
            let context = Value::new_context(vec![entry(key, Value::Null)]).unwrap();
            assert!(context.get(key).is_some_and(Value::is_null));
        }
        assert!(matches!(
            Value::new_context(vec![entry("a", Value::Null), entry("a", Value::Null)]),
            Err(ValueBuildError::DuplicateContextKey)
        ));
    }

    #[test]
    fn construction_refuses_excess_combined_payload_and_key_bytes() {
        let chunk = Value::new_string(&[b'x'; 60_000]).unwrap();
        let payload = Value::new_list(vec![chunk; 17]).unwrap();
        assert!(matches!(
            Value::new_context(vec![entry(&"a".repeat(50_000), payload)]),
            Err(ValueBuildError::ResourceLimit)
        ));
    }

    #[test]
    fn construction_refuses_excess_items_with_shared_children() {
        let mut value = Value::Null;
        for _ in 0..14 {
            value = Value::new_list(vec![value.clone(), value]).unwrap();
        }
        assert!(matches!(
            Value::new_list(vec![value; 4]),
            Err(ValueBuildError::ResourceLimit)
        ));
    }

    // Expanded bytes include every occurrence.
    #[test]
    fn list_constructor_counts_bytes_of_shared_and_distinct_children() {
        let text = vec![b'x'; 60_000];
        let child = Value::new_string(&text).unwrap();
        for list in [
            vec![child; 20],
            (0..20).map(|_| Value::new_string(&text).unwrap()).collect(),
        ] {
            assert!(matches!(
                Value::new_list(list),
                Err(ValueBuildError::ResourceLimit)
            ));
        }
    }

    #[test]
    fn construction_refuses_excess_depth() {
        let mut inner = Value::Null;
        let result = (0..600).try_for_each(|_| {
            inner = Value::new_list(vec![inner.clone()])?;
            Ok(())
        });
        assert_eq!(result, Err(ValueBuildError::ResourceLimit));
    }
}
impl fmt::Display for crate::ValueBuildError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::InvalidValue => f.write_str("invalid FEEL value"),
            Self::InvalidNumber(e) => e.fmt(f),
            Self::DuplicateContextKey => f.write_str("duplicate FEEL context key"),
            Self::ResourceLimit => f.write_str("FEEL value resource limit exceeded"),
        }
    }
}
impl Error for crate::ValueBuildError {
    fn source(&self) -> Option<&(dyn Error + 'static)> {
        match self {
            Self::InvalidNumber(e) => Some(e),
            _ => None,
        }
    }
}
#[cfg(test)]
mod function_value_tests {
    use super::*;

    // Transported input cannot contain function values.
    #[test]
    fn prepared_input_rejects_function_markers() {
        let env = Environment::new(["x"]).unwrap();
        let function = Value::source_function();
        assert_eq!(function.layout().height, 1);
        assert!(matches!(function.clone(), Value::Function(_)));
        assert!(matches!(
            env.prepare_input([("x", function)]),
            Err(BindingError::InvalidValue)
        ));

        let nested = Value::new_list(vec![
            Value::new_context(vec![Entry {
                name: Arc::from("f"),
                value: Value::source_function(),
            }])
            .unwrap(),
        ])
        .unwrap();
        assert!(matches!(
            env.prepare_input([("x", nested)]),
            Err(BindingError::InvalidValue)
        ));
    }
}
#[cfg(test)]
#[test]
fn source_function_markers_do_not_retain_programs_or_host_state() {
    use std::sync::atomic::{AtomicBool, Ordering};

    struct CallbackState(Arc<AtomicBool>);

    impl Drop for CallbackState {
        fn drop(&mut self) {
            self.0.store(true, Ordering::SeqCst);
        }
    }

    let callback_dropped = Arc::new(AtomicBool::new(false));
    let callback_state = CallbackState(Arc::clone(&callback_dropped));
    let environment = Environment::new(["input"])
        .unwrap()
        .with_host_functions(vec![crate::HostFunction::new(
            "relay",
            &["value"],
            move |_, values| {
                let _state = &callback_state;
                Ok(crate::HostCallReport::Success {
                    value: values[0].clone(),
                    warnings: vec![],
                })
            },
        )])
        .unwrap();
    let program = environment
        .compile("{f:function(x) relay(x)+input}")
        .unwrap();
    let source = Arc::downgrade(&program.source);
    let input = environment
        .prepare_input([("input", Value::from(3))])
        .unwrap();
    let result = program.evaluate_prepared_value(&input).unwrap();
    let function = &result.as_entries().unwrap()[0].value;
    assert!(matches!(function, Value::Function(_)));
    drop(input);
    drop(program);
    drop(environment);
    assert!(source.upgrade().is_none());
    assert!(callback_dropped.load(Ordering::SeqCst));
    assert!(matches!(function.clone(), Value::Function(_)));
}

#[test]
fn numeric_text_ingress_does_not_implicitly_round_or_accept_padding_past_limits() {
    let edge = format!("-0.{}1", "0".repeat(37));
    let long = format!("{edge}0");
    assert_eq!(edge.len(), 41);
    assert_eq!(long.len(), 42);
    assert!(Value::new_number(&edge).is_ok());
    assert!(crate::compile(&edge).unwrap().evaluate_value().is_ok());
    assert!(Value::new_number(&long).is_err());
    assert!(crate::compile(&long).is_err());
    let padded = format!("{}.10", "0".repeat(38));
    assert_eq!(padded.len(), 41);
    assert!(crate::compile(&padded).unwrap().evaluate_value().is_ok());
    for source in [
        format!("-{padded}"),
        format!("- {padded}"),
        format!("-({padded})"),
        format!("0-{padded}"),
    ] {
        assert_eq!(
            crate::compile(&source)
                .unwrap()
                .evaluate_value()
                .unwrap()
                .to_json()
                .unwrap(),
            b"-0.1"
        );
    }
    assert!(matches!(
        Value::new_number(&format!("-{padded}")),
        Err(ValueBuildError::InvalidValue)
    ));
    let allowed = format!("12.{}00", "1".repeat(36));
    assert_eq!(allowed.len(), 41);
    assert!(Value::new_number(&allowed).is_ok());
    assert!(crate::compile(&allowed).unwrap().evaluate_value().is_ok());
    assert_eq!(
        crate::compile(&format!("-{allowed}"))
            .unwrap()
            .evaluate_value()
            .unwrap()
            .to_json()
            .unwrap(),
        format!("-12.{}", "1".repeat(36)).as_bytes()
    );
    let p39 = format!("1.{}1", "0".repeat(37));
    let fraction_39 = format!("0.5{}", "0".repeat(38));
    let integer_39 = format!("{}1", "0".repeat(38));
    for (text, code) in [
        (&p39, "NUMBER_OVERFLOW"),
        (&fraction_39, "INVALID_VALUE"),
        (&integer_39, "INVALID_VALUE"),
    ] {
        let host = Value::new_number(text);
        if code == "INVALID_VALUE" {
            assert_eq!(host.unwrap_err(), ValueBuildError::InvalidValue);
        } else {
            assert!(matches!(host, Err(ValueBuildError::InvalidNumber(d)) if d.code == code));
        }
        let expr = format!("number(\"{text}\")");
        assert_eq!(
            match crate::compile(&expr).unwrap().evaluate_value() {
                Err(crate::ValueEvaluationError::Diagnostic(d)) => d.code,
                other => panic!("expected a semantic error, got {other:?}"),
            },
            code
        );
        assert_eq!(crate::compile(text).err().unwrap().code, code);
    }
}
