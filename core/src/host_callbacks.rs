// SPDX-License-Identifier: Apache-2.0

use crate::{
    EvaluationContext, Shape, Value,
    limits::{MAX_HOST_BYTES, MAX_HOST_FIELDS},
    syntax,
};
use std::{collections::BTreeSet, error::Error, fmt, sync::Arc};

pub type HostCallback = dyn Fn(&EvaluationContext, &[Value]) -> Result<HostCallReport, Box<dyn Error + Send + Sync>>
    + Send
    + Sync;

pub struct HostFunction {
    pub name: String,
    pub parameters: Vec<(String, Shape)>,
    pub result: Shape,
    pub invoke: Option<Arc<HostCallback>>,
}

impl HostFunction {
    pub fn new<F>(name: impl Into<String>, parameter_names: &[&str], invoke: F) -> Self
    where
        F: Fn(&EvaluationContext, &[Value]) -> Result<HostCallReport, Box<dyn Error + Send + Sync>>
            + Send
            + Sync
            + 'static,
    {
        Self {
            name: name.into(),
            parameters: parameter_names
                .iter()
                .map(|&name| (name.to_owned(), Shape::any()))
                .collect(),
            result: Shape::any(),
            invoke: Some(Arc::new(invoke)),
        }
    }
}

#[derive(Clone)]
pub struct HostCallReport {
    pub value: Value,
    pub issues: Vec<HostIssue>,
}

impl fmt::Debug for HostCallReport {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("HostCallReport")
            .field("value", &self.value)
            .field("issue_count", &self.issues.len())
            .finish()
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum HostIssue {
    Warning {
        code: String,
        message: String,
        cause: String,
    },
    Error {
        code: String,
        message: String,
        cause: String,
    },
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum HostRegistrationError {
    InvalidFunctionName,
    InvalidParameterName,
    ReservedFunctionName,
    ReservedParameterName,
    InvalidParameterType,
    InvalidResultType,
    DuplicateParameter,
    InvalidOrCollidingFunction,
    ResourceLimit,
}

pub(crate) struct ValidHostFunction {
    pub(crate) name: Arc<str>,
    pub(crate) arity: usize,
    pub(crate) callback: Arc<HostCallback>,
}

fn check_registration_size(total: &mut usize, add: usize) -> Result<(), HostRegistrationError> {
    if add > MAX_HOST_BYTES - *total {
        return Err(HostRegistrationError::ResourceLimit);
    }
    *total += add;
    Ok(())
}

pub(crate) fn register(
    declarations: &[Arc<str>],
    functions: Vec<HostFunction>,
) -> Result<Vec<ValidHostFunction>, HostRegistrationError> {
    if functions.len() > MAX_HOST_FIELDS {
        return Err(HostRegistrationError::ResourceLimit);
    }
    let mut seen = BTreeSet::default();
    let mut out = Vec::new();
    let mut total = 0;
    for f in functions {
        check_registration_size(&mut total, 1usize.saturating_add(f.name.len()))?;
        if syntax::reserved_definition(&f.name) {
            return Err(HostRegistrationError::ReservedFunctionName);
        }
        if !syntax::valid_raw_identifier(&f.name) {
            return Err(HostRegistrationError::InvalidFunctionName);
        }
        let name: Arc<str> = f.name.into();
        if declarations.binary_search(&name).is_ok() || !seen.insert(Arc::clone(&name)) {
            return Err(HostRegistrationError::InvalidOrCollidingFunction);
        }
        let callback = f
            .invoke
            .ok_or(HostRegistrationError::InvalidOrCollidingFunction)?;
        if f.parameters.len() > MAX_HOST_FIELDS {
            return Err(HostRegistrationError::ResourceLimit);
        }
        let mut parameter_keys = BTreeSet::default();
        for (name, shape) in &f.parameters {
            check_registration_size(&mut total, 1usize.saturating_add(name.len()))?;
            if syntax::reserved_definition(name) {
                return Err(HostRegistrationError::ReservedParameterName);
            }
            if !syntax::valid_raw_identifier(name) {
                return Err(HostRegistrationError::InvalidParameterName);
            }
            if *shape != Shape::any() {
                return Err(HostRegistrationError::InvalidParameterType);
            }
            if !parameter_keys.insert(name.as_str()) {
                return Err(HostRegistrationError::DuplicateParameter);
            }
        }
        if f.result != Shape::any() {
            return Err(HostRegistrationError::InvalidResultType);
        }
        out.push(ValidHostFunction {
            name,
            arity: f.parameters.len(),
            callback,
        });
    }
    out.sort_unstable_by(|a, b| a.name.cmp(&b.name));
    Ok(out)
}

#[cfg(test)]
mod tests;

impl fmt::Display for crate::HostRegistrationError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::InvalidFunctionName => f.write_str("invalid FEEL host function name"),
            Self::InvalidParameterName => f.write_str("invalid FEEL host parameter name"),
            Self::ReservedFunctionName => f.write_str("reserved FEEL host function name"),
            Self::ReservedParameterName => f.write_str("reserved FEEL host parameter name"),
            Self::InvalidParameterType => f.write_str("invalid FEEL host parameter type"),
            Self::InvalidResultType => f.write_str("invalid FEEL host result type"),
            Self::DuplicateParameter => f.write_str("duplicate FEEL host parameter"),
            Self::InvalidOrCollidingFunction => {
                f.write_str("invalid or colliding FEEL host function")
            }
            Self::ResourceLimit => f.write_str("FEEL host registration resource limit exceeded"),
        }
    }
}
impl Error for crate::HostRegistrationError {}
