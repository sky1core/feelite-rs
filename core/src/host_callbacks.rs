// SPDX-License-Identifier: Apache-2.0

use crate::{
    EvaluationContext, Value,
    limits::{MAX_HOST_BYTES, MAX_HOST_FIELDS},
    syntax,
};
use std::{collections::BTreeSet, error::Error, fmt, sync::Arc};

pub type HostCallback = dyn Fn(&EvaluationContext, &[Value]) -> Result<HostCallReport, Box<dyn Error + Send + Sync>>
    + Send
    + Sync;

pub struct HostFunction {
    pub name: String,
    pub parameters: Vec<String>,
    pub invoke: Arc<HostCallback>,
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
                .map(|&name| name.to_owned())
                .collect(),
            invoke: Arc::new(invoke),
        }
    }
}

#[derive(Clone)]
pub enum HostCallReport {
    Success {
        value: Value,
        warnings: Vec<HostIssue>,
    },
    Failure {
        warnings: Vec<HostIssue>,
        error: HostIssue,
    },
}

impl fmt::Debug for HostCallReport {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Success { value, warnings } => f
                .debug_struct("HostCallReport::Success")
                .field("value", value)
                .field("warning_count", &warnings.len())
                .finish(),
            Self::Failure { warnings, .. } => f
                .debug_struct("HostCallReport::Failure")
                .field("warning_count", &warnings.len())
                .finish_non_exhaustive(),
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct HostIssue {
    pub code: String,
    pub message: String,
    pub cause: String,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum HostRegistrationError {
    InvalidFunctionName,
    InvalidParameterName,
    ReservedFunctionName,
    ReservedParameterName,
    DuplicateParameter,
    InvalidOrCollidingFunction,
    ResourceLimit,
}

pub(crate) struct ValidHostFunction {
    pub(crate) name: Arc<str>,
    /// Each parameter name with its declared position, ordered by name.
    pub(crate) parameters: Box<[(Box<str>, usize)]>,
    pub(crate) callback: Arc<HostCallback>,
}

impl ValidHostFunction {
    pub(crate) fn parameter(&self, name: &str) -> Option<usize> {
        self.parameters
            .binary_search_by(|(parameter, _)| parameter.as_ref().cmp(name))
            .ok()
            .map(|index| self.parameters[index].1)
    }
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
        if declarations
            .binary_search_by(|decl| decl.as_ref().cmp(&f.name))
            .is_ok()
        {
            return Err(HostRegistrationError::InvalidOrCollidingFunction);
        }
        let name: Arc<str> = f.name.into();
        if !seen.insert(Arc::clone(&name)) {
            return Err(HostRegistrationError::InvalidOrCollidingFunction);
        }
        if f.parameters.len() > MAX_HOST_FIELDS {
            return Err(HostRegistrationError::ResourceLimit);
        }
        let mut parameter_keys = BTreeSet::default();
        for name in &f.parameters {
            check_registration_size(&mut total, 1usize.saturating_add(name.len()))?;
            if syntax::reserved_definition(name) {
                return Err(HostRegistrationError::ReservedParameterName);
            }
            if !syntax::valid_raw_identifier(name) {
                return Err(HostRegistrationError::InvalidParameterName);
            }
            if !parameter_keys.insert(name.as_str()) {
                return Err(HostRegistrationError::DuplicateParameter);
            }
        }
        let mut parameters: Box<[(Box<str>, usize)]> = f
            .parameters
            .into_iter()
            .enumerate()
            .map(|(position, name)| (name.into_boxed_str(), position))
            .collect();
        parameters.sort_unstable();
        out.push(ValidHostFunction {
            name,
            parameters,
            callback: f.invoke,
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
            Self::DuplicateParameter => f.write_str("duplicate FEEL host parameter"),
            Self::InvalidOrCollidingFunction => {
                f.write_str("invalid or colliding FEEL host function")
            }
            Self::ResourceLimit => f.write_str("FEEL host registration resource limit exceeded"),
        }
    }
}
impl Error for crate::HostRegistrationError {}
