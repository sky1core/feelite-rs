// SPDX-License-Identifier: Apache-2.0
use crate::Diagnostic;
use crate::RuntimeFailure;
use crate::Span;

pub(super) enum EvaluationFailure {
    Runtime(RuntimeFailure),
    SemanticStop(Diagnostic),
    SubsetStop(Diagnostic),
    Failure(Diagnostic),
}

impl From<Diagnostic> for EvaluationFailure {
    fn from(diagnostic: Diagnostic) -> Self {
        Self::Failure(diagnostic)
    }
}

impl From<RuntimeFailure> for EvaluationFailure {
    fn from(failure: RuntimeFailure) -> Self {
        match failure {
            RuntimeFailure::Diagnostic(diagnostic) => Self::Failure(diagnostic),
            failure => Self::Runtime(failure),
        }
    }
}

pub(super) type EvaluationResult<T> = Result<T, EvaluationFailure>;
pub(super) fn type_error(span: Span, op: &str, message: &'static str) -> EvaluationFailure {
    semantic_stop(Diagnostic::new(span, "TYPE_MISMATCH", message).at_operation(op))
}

pub(super) fn arity_error(span: Span, op: &str) -> EvaluationFailure {
    semantic_stop(
        Diagnostic::new(
            span,
            "INVALID_ARITY",
            "the call has an unsupported number of arguments",
        )
        .at_operation(op),
    )
}

/// Refuses a value whose use the subset excludes.
pub(super) fn subset_stop(span: Span, op: &str, message: &str) -> EvaluationFailure {
    EvaluationFailure::SubsetStop(
        Diagnostic::new(span, "SUBSET_UNSUPPORTED", message).at_operation(op),
    )
}

pub(super) fn semantic_stop(diagnostic: Diagnostic) -> EvaluationFailure {
    EvaluationFailure::SemanticStop(diagnostic)
}
