// SPDX-License-Identifier: Apache-2.0
use crate::EvaluationContext;
use crate::Span;
use crate::host_callbacks::ValidHostFunction;
use crate::number::WideSlots;
use crate::slot_map::Slots;
use crate::{Diagnostic, RuntimeFailure};
use feelite_decnum::DecimalScale;

const MAX_OPERATION_UNITS: usize = 1 << 20;
const MAX_STEPS: usize = 1_000_000;

pub(super) struct StepBudget {
    remaining: usize,
}

pub(super) enum StepRefusal {
    Cancelled,
    Limit,
}

impl StepBudget {
    pub(super) fn new() -> Self {
        Self {
            remaining: MAX_STEPS,
        }
    }

    #[inline(always)]
    pub(super) fn spend_step(&mut self, context: &EvaluationContext) -> Result<(), StepRefusal> {
        if context.is_cancelled() {
            return Err(StepRefusal::Cancelled);
        }
        let Some(remaining) = self.remaining.checked_sub(1) else {
            return Err(StepRefusal::Limit);
        };
        self.remaining = remaining;
        Ok(())
    }
}

pub(super) struct Evaluation<'a> {
    pub(super) input: Option<&'a Slots>,
    pub(super) wide_slots: WideSlots,
    pub(super) context: &'a EvaluationContext,
    pub(super) callbacks: &'a [ValidHostFunction],
    pub(super) automatic_scale: DecimalScale,
    pub(super) division_mode: crate::DivisionMode,
    operations: usize,
    pub(super) warnings: Vec<Diagnostic>,
}

impl<'a> Evaluation<'a> {
    pub(super) fn spend_data(
        &mut self,
        span: Span,
        operation: &str,
        units: usize,
    ) -> Result<(), RuntimeFailure> {
        if self.context.is_cancelled() {
            return Err(RuntimeFailure::Cancelled);
        }
        self.operations = self.operations.checked_sub(units).ok_or_else(|| {
            Diagnostic::new(
                span,
                "RESOURCE_LIMIT",
                "evaluation data throughput limit exceeded",
            )
            .at_operation(operation)
        })?;
        Ok(())
    }

    pub(super) fn with_context(
        input: Option<&'a Slots>,
        automatic_scale: DecimalScale,
        context: &'a EvaluationContext,
        wide_slots: WideSlots,
    ) -> Self {
        Self {
            input,
            context,
            wide_slots,
            callbacks: &[],
            automatic_scale,
            division_mode: crate::DivisionMode::default(),
            operations: MAX_OPERATION_UNITS,
            warnings: Vec::new(),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{EvaluationOutcome, Value};

    #[test]
    fn spending_data_stops_on_cancellation() {
        let (cancelled, signal) = EvaluationContext::cancellable();
        signal.cancel();
        let span = Span {
            start: 0,
            end: 1,
            line: 1,
            column: 1,
        };
        assert!(matches!(
            Evaluation::with_context(
                None,
                DecimalScale::DEFAULT,
                &cancelled,
                WideSlots::default()
            )
            .spend_data(span, "all", 1),
            Err(RuntimeFailure::Cancelled)
        ));
    }

    #[test]
    fn declared_inputs_can_be_unbound() {
        let environment = crate::Environment::new(["optional_input"]).unwrap();
        let input = environment.compile("optional_input").unwrap();
        assert!(matches!(
            input.evaluate().unwrap(),
            EvaluationOutcome::NullWithError(error) if error.code == "UNKNOWN_NAME"
        ));
    }

    // Division by zero stops evaluation. Bindings keep their lexical scopes.
    #[test]
    fn nested_calls_and_iterations_close_scope_on_success_and_stop_on_failure() {
        let good = crate::compile(
            "{ offset: 10, f: function(x) for y in [1, 2] return x + y + offset, result: f(3) }.result",
        )
        .unwrap();
        let bad = crate::compile(
            "{ f: function(x) for y in [1, 2] return x / (y - 1), result: f(3) }.result",
        )
        .unwrap();
        let value = good.evaluate_value().unwrap();
        let Value::List(values) = value else {
            panic!("a two-element numeric list is required");
        };
        let actual = values
            .as_slice()
            .iter()
            .map(|value| value.as_number().unwrap().to_decimal_text().unwrap())
            .collect::<Vec<_>>();
        assert_eq!(actual, ["14", "15"]);
        let result = bad.evaluate().unwrap();
        assert!(
            matches!(result, EvaluationOutcome::NullWithError(d) if d.code == "DIVISION_BY_ZERO")
        );
    }
}
