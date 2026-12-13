// SPDX-License-Identifier: Apache-2.0

use crate::{
    BindingError, Value, ValueKind,
    limits::{MAX_HOST_BYTES, MAX_HOST_FIELDS, MAX_VALUE_DEPTH},
    syntax,
    value::{Kinds, LayoutUse},
};
use std::{
    collections::{BTreeMap, btree_map::Entry},
    sync::Arc,
};

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Declaration {
    pub name: Arc<str>,
    pub shape: Shape,
}

impl Declaration {
    pub fn new(name: impl Into<Arc<str>>, shape: Shape) -> Self {
        Self {
            name: name.into(),
            shape,
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Shape {
    kind: ShapeKind,
    cost: usize,
    depth: usize,
}

#[derive(Clone, Debug, PartialEq, Eq)]
enum ShapeKind {
    Any,
    Number,
    String,
    Boolean,
    List(Arc<Shape>),
    Context {
        fields: Arc<[Field]>,
        required: usize,
    },
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct Field {
    name: Arc<str>,
    optional: bool,
    shape: Shape,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum ShapeMemberError {
    Absent,
    Scalar,
}

impl Default for Shape {
    fn default() -> Self {
        Self::any()
    }
}

impl Shape {
    pub const fn any() -> Self {
        Self {
            kind: ShapeKind::Any,
            cost: 0,
            depth: 0,
        }
    }

    pub const fn number() -> Self {
        Self::scalar(ShapeKind::Number)
    }

    pub const fn string() -> Self {
        Self::scalar(ShapeKind::String)
    }

    pub const fn boolean() -> Self {
        Self::scalar(ShapeKind::Boolean)
    }

    const fn scalar(kind: ShapeKind) -> Self {
        Self {
            kind,
            cost: 0,
            depth: 1,
        }
    }

    pub fn list(element: Self) -> Result<Self, BindingError> {
        let cost = element.cost + 1;
        let depth = element.depth + 1;
        if cost > MAX_HOST_BYTES || depth > MAX_VALUE_DEPTH {
            return Err(BindingError::ResourceLimit);
        }
        Ok(Self {
            kind: ShapeKind::List(Arc::new(element)),
            cost,
            depth,
        })
    }

    pub fn context<N: AsRef<str>>(
        required: impl IntoIterator<Item = (N, Shape)>,
        optional: impl IntoIterator<Item = (N, Shape)>,
    ) -> Result<Self, BindingError> {
        let required = required.into_iter();
        let optional = optional.into_iter();
        let mut fields = BTreeMap::<Arc<str>, (bool, Shape)>::new();
        let mut required_count = 0;
        let mut cost = 0usize;
        let mut depth = 1;
        for (optional, (name, shape)) in required
            .map(|field| (false, field))
            .chain(optional.map(|field| (true, field)))
        {
            let name = name.as_ref();
            if fields.len() == MAX_HOST_FIELDS {
                return Err(BindingError::ResourceLimit);
            }
            cost += name.len() + shape.cost + 1;
            depth = depth.max(shape.depth + 1);
            if cost > MAX_HOST_BYTES || depth > MAX_VALUE_DEPTH {
                return Err(BindingError::ResourceLimit);
            }
            if !syntax::valid_raw_identifier(name) {
                return Err(BindingError::InvalidDeclaration);
            }
            match fields.entry(name.into()) {
                Entry::Occupied(_) => return Err(BindingError::DuplicateDeclaration),
                Entry::Vacant(field) => {
                    required_count += usize::from(!optional);
                    field.insert((optional, shape));
                }
            }
        }
        let fields = fields
            .into_iter()
            .map(|(name, (optional, shape))| Field {
                name,
                optional,
                shape,
            })
            .collect();
        Ok(Self {
            kind: ShapeKind::Context {
                fields,
                required: required_count,
            },
            cost,
            depth,
        })
    }

    pub(crate) fn declaration_cost(&self) -> usize {
        self.cost
    }

    pub(crate) fn check_prepared_value(
        &self,
        value: &Value,
        size: &mut LayoutUse,
    ) -> Result<(), BindingError> {
        let shape = self.plan_match(value);
        let layout = value.layout();
        let needs_walk = !matches!(shape, ShapeMatch::Valid);
        if matches!(shape, ShapeMatch::Invalid) || (!needs_walk && !layout.host_valid()) {
            return Err(BindingError::InvalidValue);
        }
        // Do not traverse a reached input exceeding the hard logical cap.
        // The outcome of nonrecursive shape validation is already known.
        let accepted = layout.with_root_usage(*size);
        crate::value::ValueLimits::HARD
            .check(accepted)
            .map_err(|_| BindingError::ResourceLimit)?;
        // Check the declared shape before validating the host value.
        if needs_walk && (!shape.conforms() || !layout.host_valid()) {
            return Err(BindingError::InvalidValue);
        }
        *size = accepted.usage;
        Ok(())
    }

    fn plan_match<'a>(&'a self, value: &'a Value) -> ShapeMatch<'a> {
        if matches!(value, Value::Null) || matches!(self.kind, ShapeKind::Any) {
            return ShapeMatch::Valid;
        }
        match (&self.kind, value) {
            (ShapeKind::Number, Value::Number(_))
            | (ShapeKind::String, Value::String(_))
            | (ShapeKind::Boolean, Value::Boolean(_)) => ShapeMatch::Valid,
            (ShapeKind::List(element), Value::List(items)) => {
                let kinds = items.layout().child_kinds;
                let (kind, recursive) = match &element.kind {
                    ShapeKind::Any => return ShapeMatch::Valid,
                    ShapeKind::Number => (ValueKind::Number, false),
                    ShapeKind::String => (ValueKind::String, false),
                    ShapeKind::Boolean => (ValueKind::Boolean, false),
                    ShapeKind::List(_) => (ValueKind::List, true),
                    ShapeKind::Context { .. } => (ValueKind::Context, true),
                };
                if !kinds.fits(Kinds::nullable(kind)) {
                    ShapeMatch::Invalid
                } else if recursive {
                    ShapeMatch::List(element, items.as_slice())
                } else {
                    ShapeMatch::Valid
                }
            }
            (ShapeKind::Context { fields, required }, Value::Context(entries)) => {
                let entries = entries.as_slice();
                if entries.len() < *required || entries.len() > fields.len() {
                    ShapeMatch::Invalid
                } else {
                    ShapeMatch::Context(fields, entries, *required)
                }
            }
            _ => ShapeMatch::Invalid,
        }
    }

    pub(crate) fn member(&self, name: &str) -> Result<Option<&Shape>, ShapeMemberError> {
        match &self.kind {
            ShapeKind::Number | ShapeKind::String | ShapeKind::Boolean => {
                Err(ShapeMemberError::Scalar)
            }
            ShapeKind::Context { fields, .. } => find_field(fields, name)
                .map(|field| Some(&field.shape))
                .ok_or(ShapeMemberError::Absent),
            ShapeKind::Any | ShapeKind::List(_) => Ok(None),
        }
    }
}

fn find_field<'a>(fields: &'a [Field], name: &str) -> Option<&'a Field> {
    fields
        .binary_search_by(|field| field.name.as_ref().cmp(name))
        .ok()
        .map(|index| &fields[index])
}

enum ShapeMatch<'a> {
    Invalid,
    Valid,
    List(&'a Shape, &'a [Value]),
    Context(&'a [Field], &'a [crate::Entry], usize),
}

impl ShapeMatch<'_> {
    fn conforms(self) -> bool {
        match self {
            Self::Valid => true,
            Self::Invalid => false,
            Self::List(element, items) => {
                items.iter().all(|item| element.plan_match(item).conforms())
            }
            Self::Context(fields, entries, required) => {
                let mut present = 0;
                for entry in entries {
                    let Some(field) = find_field(fields, &entry.name) else {
                        return false;
                    };
                    present += usize::from(!field.optional);
                    if !field.shape.plan_match(&entry.value).conforms() {
                        return false;
                    }
                }
                present == required
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn validate_input(shape: &Shape, value: &Value) -> Result<(), BindingError> {
        let mut size = LayoutUse::EMPTY;
        shape.check_prepared_value(value, &mut size)
    }

    fn numbered_context(count: usize) -> Value {
        Value::new_context(
            (0..count)
                .map(|i| crate::Entry {
                    name: format!("f{i}").into(),
                    value: Value::Null,
                })
                .collect(),
        )
        .unwrap()
    }

    // an absent required field or an undeclared key is InvalidValue; an
    // absent optional field is allowed.
    #[test]
    fn context_shape_accepts_optional_fields_and_rejects_missing_or_extra_fields() {
        let required = (0..8).map(|i| (format!("f{i}"), Shape::any()));
        let optional = [("f8".to_owned(), Shape::any())];
        let shape = Shape::context(required, optional).unwrap();

        for count in [7, 10, 90_000] {
            assert_eq!(
                validate_input(&shape, &numbered_context(count)),
                Err(BindingError::InvalidValue)
            );
        }
        for count in [8, 9] {
            assert_eq!(validate_input(&shape, &numbered_context(count)), Ok(()));
        }
        let wrong_required = Value::new_context(
            (1..=8)
                .map(|i| crate::Entry {
                    name: format!("f{i}").into(),
                    value: Value::Null,
                })
                .collect(),
        )
        .unwrap();
        assert_eq!(
            validate_input(&shape, &wrong_required),
            Err(BindingError::InvalidValue)
        );
    }

    #[test]
    fn context_shape_stops_at_the_duplicate_field() {
        let visited = std::cell::Cell::new(0);
        let required = [("field", Shape::number())];
        let optional = [
            ("different", Shape::any()),
            ("field", Shape::number()),
            ("later", Shape::number()),
        ]
        .into_iter()
        .inspect(|_| visited.set(visited.get() + 1));
        assert_eq!(
            Shape::context(required, optional),
            Err(BindingError::DuplicateDeclaration)
        );
        assert_eq!(visited.get(), 2);
    }

    // Null conforms in a list. Any nonnull mismatched
    // scalar fails, including behind a nested list declaration.
    #[test]
    fn scalar_list_kinds_follow_host_shape_rules() {
        let numeric_list = Shape::list(Shape::number()).unwrap();
        let nested_list = Shape::list(numeric_list.clone()).unwrap();
        for count in [1, 65, 4096] {
            let mut rows = vec![Value::Null; count];
            rows[0] = Value::from(1);
            let valid = Value::new_list(rows.clone()).unwrap();
            assert_eq!(validate_input(&numeric_list, &valid), Ok(()));
            rows[count - 1] = Value::Boolean(true);
            let invalid = Value::new_list(rows).unwrap();
            assert_eq!(
                validate_input(&numeric_list, &invalid),
                Err(BindingError::InvalidValue)
            );
            let nested = Value::new_list(vec![valid, invalid]).unwrap();
            assert_eq!(
                validate_input(&nested_list, &nested),
                Err(BindingError::InvalidValue)
            );
        }
    }

    // Host data boundaries reject function markers even with an Any shape.
    #[test]
    fn shape_walk_rejects_nested_function_values_even_with_any_elements() {
        let value = Value::new_list(vec![Value::Null, Value::source_function()]).unwrap();
        for shape in [
            Shape::list(Shape::number()).unwrap(),
            Shape::any(),
            Shape::list(Shape::any()).unwrap(),
        ] {
            assert_eq!(
                validate_input(&shape, &value),
                Err(BindingError::InvalidValue)
            );
        }
    }
}
