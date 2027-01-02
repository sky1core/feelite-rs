// SPDX-License-Identifier: Apache-2.0
use super::{EvaluationResult, collection_depth_limit};
use crate::EvaluationContext;
use crate::Span;
use crate::host_callbacks::ValidHostFunction;
use crate::number::WideSlots;
use crate::slot_map::Slots;
use crate::value::{CollectionBacking, ValueLayout};
use crate::{Collection, Diagnostic, Entry, EvaluationLimits, RuntimeFailure, Value};
use feelite_decnum::DecimalScale;

pub(super) struct StepBudget {
    remaining: usize,
}

pub(super) enum StepRefusal {
    Cancelled,
    Limit,
}

impl StepBudget {
    pub(super) fn new(remaining: usize) -> Self {
        Self { remaining }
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
    memory_remaining: usize,
    pub(super) warnings: Vec<Diagnostic>,
}

pub(super) fn memory_diagnostic(span: Span, name: &str) -> Diagnostic {
    Diagnostic::new(span, "RESOURCE_LIMIT", "evaluation memory limit exceeded").at_operation(name)
}

impl<'a> Evaluation<'a> {
    pub(super) fn spend_memory(
        &mut self,
        span: Span,
        name: &str,
        bytes: usize,
    ) -> EvaluationResult<()> {
        self.memory_remaining = self
            .memory_remaining
            .checked_sub(bytes)
            .ok_or_else(|| memory_diagnostic(span, name))?;
        Ok(())
    }

    pub(super) fn memory_remaining(&self) -> usize {
        self.memory_remaining
    }

    pub(super) fn string(&mut self, span: Span, name: &str, text: &str) -> EvaluationResult<Value> {
        self.spend_memory(span, name, text.len())?;
        Ok(Value::String(text.into()))
    }

    pub(super) fn list(
        &mut self,
        span: Span,
        name: &str,
        rows: Vec<Value>,
    ) -> EvaluationResult<Value> {
        let mut layout = ValueLayout::empty();
        for value in &rows {
            layout.push(value.layout(), value.kind(), None);
        }
        self.list_from(span, name, rows.len(), || (rows, layout))
    }

    pub(super) fn list_from(
        &mut self,
        span: Span,
        name: &str,
        new_rows: usize,
        build: impl FnOnce() -> (Vec<Value>, ValueLayout),
    ) -> EvaluationResult<Value> {
        self.spend_memory(span, name, size_of::<CollectionBacking<Value>>())?;
        self.spend_memory(span, name, new_rows.saturating_mul(size_of::<Value>()))?;
        let (rows, layout) = build();
        layout
            .check_depth()
            .map_err(|_| collection_depth_limit(span, name))?;
        Ok(Value::List(Collection::with_layout(rows, layout)))
    }

    pub(super) fn context_value(
        &mut self,
        span: Span,
        name: &str,
        rows: Vec<Entry>,
        layout: ValueLayout,
    ) -> EvaluationResult<Value> {
        layout
            .check_depth()
            .map_err(|_| collection_depth_limit(span, name))?;
        self.spend_memory(span, name, size_of::<CollectionBacking<Entry>>())?;
        self.spend_memory(span, name, rows.len().saturating_mul(size_of::<Entry>()))?;
        Ok(Value::Context(Collection::with_layout(rows, layout)))
    }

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

    pub(super) fn start(
        input: Option<&'a std::sync::Arc<crate::PreparedInputData>>,
        environment: Option<&'a crate::Environment>,
        context: &'a EvaluationContext,
        wide_slots: WideSlots,
    ) -> (Self, usize) {
        let limits =
            environment.map_or_else(EvaluationLimits::default, |env| env.evaluation_limits);
        let scale = environment.map_or(DecimalScale::DEFAULT, |env| env.automatic_rounding_scale);
        let mut state = Self::with_context(
            input.map(|data| &data.slots),
            scale,
            context,
            wide_slots,
            limits,
        );
        if let Some(env) = environment {
            state.division_mode = env.division_mode;
            state.callbacks = &env.callbacks;
        }
        (state, limits.steps)
    }

    pub(super) fn with_context(
        input: Option<&'a Slots>,
        automatic_scale: DecimalScale,
        context: &'a EvaluationContext,
        wide_slots: WideSlots,
        limits: EvaluationLimits,
    ) -> Self {
        Self {
            input,
            context,
            wide_slots,
            callbacks: &[],
            automatic_scale,
            division_mode: crate::DivisionMode::default(),
            operations: limits.data_units,
            memory_remaining: limits.memory_bytes,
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
                WideSlots::default(),
                crate::EvaluationLimits::default(),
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
