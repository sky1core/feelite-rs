// SPDX-License-Identifier: Apache-2.0
use crate::{BindingError, Diagnostic, EvaluationStop, Span, Value};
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

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum PreparedEvaluationError {
    EnvironmentMismatch,
    Diagnostic(Diagnostic),
}

#[derive(Debug)]
#[non_exhaustive]
pub enum RuntimeFailure {
    Diagnostic(Diagnostic),
    InvalidOptions,
    EnvironmentMismatch,
    Stopped(EvaluationStop),
    HostPanic,
    HostError(Box<dyn std::error::Error + Send + Sync>),
    InvalidHostReport(&'static str),
    HostInvalidValue(BindingError),
}
impl RuntimeFailure {
    pub(crate) fn into_diagnostic(self, span: Span) -> Diagnostic {
        match self {
            Self::Diagnostic(d) => d,
            Self::InvalidOptions => Diagnostic::new(
                span,
                "INVALID_OPTIONS",
                "evaluation options failed validation",
            ),
            Self::EnvironmentMismatch => Diagnostic::new(
                span,
                "ENVIRONMENT_MISMATCH",
                "prepared input belongs to another environment",
            ),
            Self::Stopped(EvaluationStop::Cancelled) => Diagnostic::new(
                span,
                "EVALUATION_CANCELLED",
                EvaluationStop::Cancelled.to_string(),
            ),
            Self::Stopped(EvaluationStop::DeadlineExceeded) => Diagnostic::new(
                span,
                "EVALUATION_DEADLINE",
                EvaluationStop::DeadlineExceeded.to_string(),
            ),
            Self::HostPanic => Diagnostic::new(span, "HOST_FAILURE", "callback panic"),
            Self::HostError(e) => Diagnostic::new(span, "HOST_FAILURE", e.to_string()),
            Self::HostInvalidValue(_) => {
                Diagnostic::new(span, "HOST_FAILURE", "callback returned invalid value")
            }
            Self::InvalidHostReport(reason) => Diagnostic::new(span, "HOST_FAILURE", reason),
        }
    }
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
            Self::InvalidOptions => f.write_str("evaluation options failed validation"),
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

impl fmt::Display for PreparedEvaluationError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Diagnostic(e) => e.fmt(f),
            Self::EnvironmentMismatch => RuntimeFailure::EnvironmentMismatch.fmt(f),
        }
    }
}
impl Error for PreparedEvaluationError {
    fn source(&self) -> Option<&(dyn Error + 'static)> {
        match self {
            Self::Diagnostic(e) => Some(e),
            Self::EnvironmentMismatch => None,
        }
    }
}
