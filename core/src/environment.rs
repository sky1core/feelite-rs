// SPDX-License-Identifier: Apache-2.0
use crate::{
    CompileOptions, Declaration, Diagnostic, HostFunction, HostRegistrationError, ParsedExpression,
    Program, Shape, Value, host_callbacks, limits::MAX_HOST_BYTES, program::parse_input,
    slot_map::Slots, syntax,
};
use feelite_decnum::DecimalScale;
use std::{collections::BTreeMap, error::Error, fmt, sync::Arc};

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

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct EvaluationLimits {
    pub memory_bytes: usize,
    pub steps: usize,
    pub data_units: usize,
}

impl Default for EvaluationLimits {
    fn default() -> Self {
        Self {
            memory_bytes: 256 << 20,
            steps: 100_000_000,
            data_units: 100 << 20,
        }
    }
}

#[derive(Clone)]
pub struct Environment {
    pub(crate) names: Arc<[Arc<str>]>,
    pub(crate) shapes: Arc<[Shape]>,
    pub(crate) identity: Arc<EnvironmentIdentity>,
    pub(crate) callbacks: Arc<[host_callbacks::ValidHostFunction]>,
    pub(crate) automatic_rounding_scale: DecimalScale,
    pub(crate) division_mode: DivisionMode,
    pub(crate) evaluation_limits: EvaluationLimits,
}

pub(crate) struct EnvironmentIdentity;

impl Environment {
    pub fn new<S: AsRef<str>>(
        declarations: impl IntoIterator<Item = S>,
    ) -> Result<Self, BindingError> {
        let mut bytes = 0;
        Self::build(
            declarations
                .into_iter()
                .map(|name| checked_declaration(&mut bytes, name.as_ref(), Shape::any())),
        )
    }

    pub fn from_declarations(
        declarations: impl IntoIterator<Item = Declaration>,
    ) -> Result<Self, BindingError> {
        let mut bytes = 0;
        Self::build(
            declarations
                .into_iter()
                .map(|decl| checked_declaration(&mut bytes, decl.name, decl.shape)),
        )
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

    fn build(
        declarations: impl Iterator<Item = Result<Declaration, BindingError>>,
    ) -> Result<Self, BindingError> {
        let mut bindings = BTreeMap::new();
        for declaration in declarations {
            let Declaration { name, shape } = declaration?;
            if bindings.insert(name, shape).is_some() {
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
            evaluation_limits: EvaluationLimits::default(),
        })
    }

    pub fn with_evaluation_limits(mut self, limits: EvaluationLimits) -> Self {
        self.evaluation_limits = limits;
        self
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
        Ok(self.parse(source, options)?.compile())
    }

    pub fn parse(
        &self,
        source: &[u8],
        options: CompileOptions<'_>,
    ) -> Result<ParsedExpression, Diagnostic> {
        parse_input(Some(self), source, options)
    }

    #[inline]
    fn slot(&self, name: &str) -> Result<usize, BindingError> {
        self.names
            .binary_search_by(|n| n.as_ref().cmp(name))
            .map_err(|_| BindingError::UndeclaredInput)
    }

    pub fn prepare_input<'a>(
        &self,
        values: impl IntoIterator<Item = (&'a str, Value)>,
    ) -> Result<PreparedInput, BindingError> {
        let mut slots = Slots::default();
        for (name, value) in values {
            let slot = self.slot(name)?;
            let std::collections::hash_map::Entry::Vacant(entry) = slots.entry(slot) else {
                return Err(BindingError::DuplicateInput);
            };
            self.shapes[slot].check_prepared_value(&value, self.evaluation_limits.data_units)?;
            entry.insert(value);
        }
        Ok(PreparedInput {
            backing: Arc::new(PreparedInputData {
                environment: self.clone(),
                slots,
            }),
        })
    }
}

fn checked_declaration(
    bytes: &mut usize,
    name: impl AsRef<str> + Into<Arc<str>>,
    shape: Shape,
) -> Result<Declaration, BindingError> {
    let raw = name.as_ref();
    check_binding_size(bytes, raw.len(), 1 + shape.declaration_cost())?;
    if !syntax::valid_declaration_name(raw) {
        return Err(BindingError::InvalidDeclaration);
    }
    Ok(Declaration::new(name, shape))
}

fn check_binding_size(bytes: &mut usize, len: usize, overhead: usize) -> Result<(), BindingError> {
    let remaining = MAX_HOST_BYTES - *bytes;
    if len > remaining || overhead > remaining - len {
        return Err(BindingError::ResourceLimit);
    }
    *bytes += len + overhead;
    Ok(())
}

#[derive(Clone)]
pub struct PreparedInput {
    pub(crate) backing: Arc<PreparedInputData>,
}

impl PreparedInput {
    /// Binds a declared input, replacing the value it had. An error changes nothing, and clones
    /// made before the call keep their values.
    pub fn set(&mut self, name: &str, value: Value) -> Result<(), BindingError> {
        let environment = &self.backing.environment;
        let slot = environment.slot(name)?;
        environment.shapes[slot]
            .check_prepared_value(&value, environment.evaluation_limits.data_units)?;
        Arc::make_mut(&mut self.backing).slots.insert(slot, value);
        Ok(())
    }
}

#[derive(Clone)]
pub(crate) struct PreparedInputData {
    pub(crate) environment: Environment,
    pub(crate) slots: Slots,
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
    use crate::Entry;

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

        assert_eq!(
            shape.check_prepared_value(&excess, EvaluationLimits::default().data_units),
            Err(BindingError::InvalidValue)
        );
        assert!(
            shape
                .check_prepared_value(&fits_shape, EvaluationLimits::default().data_units)
                .is_ok()
        );

        let env = Environment::from_declarations([Declaration::new("x", shape)]).unwrap();
        assert!(matches!(
            env.prepare_input([("x", excess)]),
            Err(BindingError::InvalidValue)
        ));
        assert!(env.prepare_input([("x", fits_shape)]).is_ok());
    }
    #[test]
    fn prepared_input_distinguishes_exact_and_duplicate_names() {
        let environment = Environment::new(["x", "X"]).unwrap();
        assert!(
            environment
                .prepare_input([("x", Value::Null), ("X", Value::Null)])
                .is_ok()
        );
        for name in [
            " x ",
            "/* comment */x",
            "x//tail",
            "x y",
            "한글",
            "x+0",
            "x + 1",
        ] {
            assert!(
                matches!(
                    environment.prepare_input([("x", Value::Null), (name, Value::Null)]),
                    Err(BindingError::UndeclaredInput)
                ),
                "{name}"
            );
        }
        assert!(matches!(
            environment.prepare_input([("x", Value::Null), ("x", Value::Null)]),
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
                .to_json(usize::MAX)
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

        assert!(matches!(
            Value::new_context(vec![Entry {
                name: "invalid-key".into(),
                value: Value::Null,
            }]),
            Err(crate::ValueBuildError::InvalidValue)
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
