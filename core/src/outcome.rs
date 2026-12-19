// SPDX-License-Identifier: Apache-2.0
use crate::{BindingError, Diagnostic, EvaluationStop, Value};
use std::{error::Error, fmt};
#[derive(Clone, Debug)]
#[non_exhaustive]
pub enum EvaluationOutcome {
    Value(Value),
    NullWithError(Diagnostic),
    WithWarnings {
        value: Value,
        warnings: Vec<Diagnostic>,
        error: Option<Diagnostic>,
    },
    Invalid {
        warnings: Vec<Diagnostic>,
        error: Diagnostic,
    },
}

impl EvaluationOutcome {
    pub(crate) fn into_value_result(self) -> Result<Value, Diagnostic> {
        match self {
            Self::Value(value) => Ok(value),
            Self::NullWithError(diagnostic) => Err(diagnostic),
            Self::WithWarnings { value, error, .. } => error.map_or(Ok(value), Err),
            Self::Invalid { error, .. } => Err(error),
        }
    }
}

#[derive(Debug)]
pub enum ValueEvaluationError {
    Diagnostic(Diagnostic),
    Runtime(RuntimeFailure),
}

#[derive(Debug)]
#[non_exhaustive]
pub enum RuntimeFailure {
    Diagnostic(Diagnostic),
    EnvironmentMismatch,
    Stopped(EvaluationStop),
    HostPanic,
    HostError(Box<dyn std::error::Error + Send + Sync>),
    InvalidHostReport(&'static str),
    HostInvalidValue(BindingError),
}
impl From<Diagnostic> for RuntimeFailure {
    fn from(error: Diagnostic) -> Self {
        Self::Diagnostic(error)
    }
}
impl fmt::Display for RuntimeFailure {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Diagnostic(d) => d.fmt(f),
            Self::EnvironmentMismatch => {
                f.write_str("prepared input belongs to another environment")
            }
            Self::Stopped(stop) => stop.fmt(f),
            Self::HostPanic => f.write_str("FEEL host callback panicked"),
            Self::HostError(e) => write!(f, "FEEL host callback failed: {e}"),
            Self::InvalidHostReport(reason) => write!(f, "invalid FEEL host report: {reason}"),
            Self::HostInvalidValue(e) => write!(f, "invalid FEEL host return value: {e}"),
        }
    }
}
impl Error for RuntimeFailure {
    fn source(&self) -> Option<&(dyn Error + 'static)> {
        match self {
            Self::Diagnostic(e) => Some(e),
            Self::HostError(e) => Some(e.as_ref()),
            Self::HostInvalidValue(e) => Some(e),
            _ => None,
        }
    }
}

impl fmt::Display for ValueEvaluationError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Diagnostic(e) => e.fmt(f),
            Self::Runtime(e) => e.fmt(f),
        }
    }
}
impl Error for ValueEvaluationError {
    fn source(&self) -> Option<&(dyn Error + 'static)> {
        match self {
            Self::Diagnostic(e) => Some(e),
            Self::Runtime(e) => Some(e),
        }
    }
}
