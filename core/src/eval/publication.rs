// SPDX-License-Identifier: Apache-2.0
use super::failure::{EvaluationResult, semantic_stop};
use super::numeric::NUMERIC_CAUSE;
use crate::{Diagnostic, Span, Value};

/// Create a diagnostic only at the publication boundary, using the immutable
/// value's digit-domain classification. No value traversal is needed.
pub(super) fn validate(value: &Value, span: Span, operation: &str) -> EvaluationResult<()> {
    if let Some(domain) = value.numeric_domain() {
        let (code, message) = domain.diagnostic_fields();
        return Err(semantic_stop(
            Diagnostic::new(span, code, message)
                .at_operation(operation)
                .with_cause(NUMERIC_CAUSE),
        ));
    }
    Ok(())
}
