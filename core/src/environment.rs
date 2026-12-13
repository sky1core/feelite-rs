// SPDX-License-Identifier: Apache-2.0
use crate::{
    CompileOptions, Declaration, Diagnostic, HostFunction, HostRegistrationError, Program, Shape,
    Value, host_callbacks,
    limits::{MAX_HOST_BYTES, MAX_HOST_FIELDS},
    program::compile_input,
    syntax,
};
use feelite_decnum::DecimalScale;
use std::{
    collections::{BTreeMap, HashMap},
    error::Error,
    fmt,
    sync::Arc,
};

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum BindingError {
    InvalidOptions,
    InvalidDeclaration,
    InvalidValue,
    DuplicateDeclaration,
    UndeclaredInput,
    DuplicateInput,
    ResourceLimit,
}

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
#[non_exhaustive]
pub enum DivisionMode {
    #[default]
    Div,
    DivRound,
    Floor,
    Ceil,
}

#[derive(Clone)]
pub struct Environment {
    pub(crate) names: Arc<[Arc<str>]>,
    pub(crate) shapes: Arc<[Shape]>,
    pub(crate) identity: Arc<EnvironmentIdentity>,
    pub(crate) callbacks: Arc<[host_callbacks::ValidHostFunction]>,
    pub(crate) automatic_rounding_scale: DecimalScale,
    pub(crate) division_mode: DivisionMode,
}

pub(crate) struct EnvironmentIdentity;

impl Environment {
    pub fn new<S: AsRef<str>>(
        declarations: impl IntoIterator<Item = S>,
    ) -> Result<Self, BindingError> {
        Self::build(declarations.into_iter().map(|name| (name, Shape::any())))
    }

    pub fn from_declarations(
        declarations: impl IntoIterator<Item = Declaration>,
    ) -> Result<Self, BindingError> {
        Self::build(declarations.into_iter().map(|decl| (decl.name, decl.shape)))
    }

    /// Sets the environment-wide half-even rounding scale for automatic-scale operations.
    pub fn from_declarations_with_automatic_rounding_scale(
        declarations: impl IntoIterator<Item = Declaration>,
        scale: i32,
    ) -> Result<Self, BindingError> {
        Self::from_declarations_with_division(declarations, DivisionMode::default(), scale)
    }

    pub fn from_declarations_with_division(
        declarations: impl IntoIterator<Item = Declaration>,
        mode: DivisionMode,
        scale: i32,
    ) -> Result<Self, BindingError> {
        let scale = DecimalScale::new(scale).ok_or(BindingError::InvalidOptions)?;
        let mut environment = Self::from_declarations(declarations)?;
        environment.automatic_rounding_scale = scale;
        environment.division_mode = mode;
        Ok(environment)
    }

    fn build<S: AsRef<str>>(
        declarations: impl Iterator<Item = (S, Shape)>,
    ) -> Result<Self, BindingError> {
        let mut bindings = BTreeMap::new();
        let mut bytes = 0;
        for (name, shape) in declarations {
            let name = name.as_ref();
            let items = 1 + shape.declaration_cost();
            check_binding_size(&mut bytes, bindings.len(), name.len(), items)?;
            if !syntax::valid_declaration_name(name) {
                return Err(BindingError::InvalidDeclaration);
            }
            if bindings.insert(Arc::<str>::from(name), shape).is_some() {
                return Err(BindingError::DuplicateDeclaration);
            }
        }
        let (names, shapes): (Vec<_>, Vec<_>) = bindings.into_iter().unzip();
        Ok(Self {
            names: names.into(),
            shapes: shapes.into(),
            identity: Arc::new(EnvironmentIdentity),
            callbacks: Arc::from([]),
            automatic_rounding_scale: DecimalScale::DEFAULT,
            division_mode: DivisionMode::default(),
        })
    }

    pub fn with_host_functions(
        mut self,
        functions: Vec<HostFunction>,
    ) -> Result<Self, HostRegistrationError> {
        self.callbacks = host_callbacks::register(&self.names, functions)?.into();
        self.identity = Arc::new(EnvironmentIdentity);
        Ok(self)
    }

    pub fn compile(&self, source: &str) -> Result<Program, Diagnostic> {
        self.compile_with_options(source.as_bytes(), CompileOptions::default())
    }

    pub fn compile_with_options(
        &self,
        source: &[u8],
        options: CompileOptions<'_>,
    ) -> Result<Program, Diagnostic> {
        compile_input(Some(self), source, options)
    }

    pub fn prepare_input<'a>(
        &self,
        values: impl IntoIterator<Item = (&'a str, Value)>,
    ) -> Result<PreparedInput, BindingError> {
        let mut rows = Vec::new();
        let mut raw_bytes = 0;
        for (name, value) in values {
            check_binding_size(&mut raw_bytes, rows.len(), name.len(), 0)?;
            let name = syntax::binding_word(name).ok_or(BindingError::UndeclaredInput)?;
            rows.push((name, value));
        }
        // Check shapes in resolved name order, regardless of input order
        // or trivia around selectors.
        rows.sort_unstable_by_key(|(name, _)| *name);
        let mut slots = HashMap::with_capacity(rows.len());
        let mut previous = None;
        let mut value_size = crate::value::LayoutUse::EMPTY;
        for (name, value) in rows {
            let slot = self
                .names
                .binary_search_by(|n| n.as_ref().cmp(name))
                .map_err(|_| BindingError::UndeclaredInput)?;
            if previous == Some(slot) {
                return Err(BindingError::DuplicateInput);
            }
            self.shapes[slot].check_prepared_value(&value, &mut value_size)?;
            slots.insert(slot, value);
            previous = Some(slot);
        }
        Ok(PreparedInput {
            backing: Arc::new(PreparedInputData {
                environment: self.clone(),
                slots,
                value_size,
            }),
        })
    }
}

fn check_binding_size(
    bytes: &mut usize,
    count: usize,
    len: usize,
    overhead: usize,
) -> Result<(), BindingError> {
    let remaining = MAX_HOST_BYTES - *bytes;
    if count >= MAX_HOST_FIELDS || len > remaining || overhead > remaining - len {
        return Err(BindingError::ResourceLimit);
    }
    *bytes += len + overhead;
    Ok(())
}

#[derive(Clone)]
pub struct PreparedInput {
    pub(crate) backing: Arc<PreparedInputData>,
}

pub(crate) struct PreparedInputData {
    pub(crate) environment: Environment,
    pub(crate) slots: HashMap<usize, Value>,
    pub(crate) value_size: crate::value::LayoutUse,
}
impl fmt::Display for BindingError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(match self {
            Self::InvalidOptions => "invalid FEEL environment options",
            Self::InvalidDeclaration => "invalid FEEL declaration",
            Self::InvalidValue => "invalid FEEL input value",
            Self::DuplicateDeclaration => "duplicate FEEL declaration",
            Self::UndeclaredInput => "undeclared FEEL input",
            Self::DuplicateInput => "duplicate FEEL input",
            Self::ResourceLimit => "FEEL input resource limit exceeded",
        })
    }
}
impl Error for BindingError {}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{Entry, value::LayoutUse};

    #[test]
    fn excess_context_fields_are_refused_before_accepting_input_layout() {
        let shape = Shape::context([("a", Shape::boolean())], []).unwrap();
        let context = |keys: &[&str]| {
            Value::new_context(
                keys.iter()
                    .map(|&key| Entry {
                        name: key.into(),
                        value: Value::Boolean(true),
                    })
                    .collect(),
            )
            .unwrap()
        };
        let excess = context(&["a", "b"]);
        let fits_shape = context(&["a"]);

        let mut size = LayoutUse::EMPTY;
        assert_eq!(
            shape.check_prepared_value(&excess, &mut size),
            Err(BindingError::InvalidValue)
        );
        assert!(shape.check_prepared_value(&fits_shape, &mut size).is_ok());

        let env = Environment::from_declarations([Declaration::new("x", shape)]).unwrap();
        assert!(matches!(
            env.prepare_input([("x", excess)]),
            Err(BindingError::InvalidValue)
        ));
        assert!(env.prepare_input([("x", fits_shape)]).is_ok());
    }
    #[test]
    fn prepared_input_resolves_single_binding_words_and_checks_duplicates() {
        let environment = Environment::new(["x"]).unwrap();
        for name in [" x ", "/* comment */x", "x//tail"] {
            assert!(
                environment.prepare_input([(name, Value::Null)]).is_ok(),
                "{name}"
            );
        }
        for name in ["x y", "한글", "x+0", "x + 1"] {
            assert!(
                matches!(
                    environment.prepare_input([(name, Value::Null)]),
                    Err(BindingError::UndeclaredInput)
                ),
                "{name}"
            );
        }
        assert!(matches!(
            environment.prepare_input([("x", Value::Null), (" x ", Value::Null)]),
            Err(BindingError::DuplicateInput)
        ));
    }

    #[test]
    fn prepared_input_preserves_owned_values_and_still_validates_host_shapes() {
        let environment = Environment::new(["x"]).unwrap();
        let text = Value::new_string(b"shared payload").unwrap();
        let value = Value::new_list(vec![text.clone(), text]).unwrap();
        let input = environment.prepare_input([("x", value.clone())]).unwrap();
        let program = environment.compile("count(x)").unwrap();
        assert_eq!(
            program
                .evaluate_prepared_value(&input.clone())
                .unwrap()
                .to_json()
                .unwrap(),
            b"2"
        );

        let typed = Environment::from_declarations([Declaration::new(
            "x",
            Shape::list(Shape::number()).unwrap(),
        )])
        .unwrap();
        assert!(matches!(
            typed.prepare_input([("x", value)]),
            Err(BindingError::InvalidValue)
        ));

        let records = Environment::from_declarations([Declaration::new(
            "x",
            Shape::list(Shape::context([("required", Shape::number())], []).unwrap()).unwrap(),
        )])
        .unwrap();
        let missing_nested = Value::new_list(vec![Value::new_context(vec![]).unwrap()]).unwrap();
        assert!(matches!(
            records.prepare_input([("x", missing_nested)]),
            Err(BindingError::InvalidValue)
        ));

        let context_with_invalid_host_key = Value::new_context(vec![Entry {
            name: "invalid-key".into(),
            value: Value::Null,
        }])
        .unwrap();
        assert!(matches!(
            environment.prepare_input([("x", context_with_invalid_host_key)]),
            Err(BindingError::InvalidValue)
        ));

        let function = crate::compile("{base:3,f:function(x)base+x}")
            .unwrap()
            .evaluate_value()
            .unwrap();
        assert!(matches!(
            environment.prepare_input([("x", function)]),
            Err(BindingError::InvalidValue)
        ));
    }
}
