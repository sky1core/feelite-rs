// SPDX-License-Identifier: Apache-2.0
use super::configured_limits::configured_limit;
use crate::Entry;
use crate::EvaluationContext;
use crate::EvaluationOptions;
use crate::Span;
use crate::Value;
use crate::host_callbacks::ValidHostFunction;
use crate::iteration::iteration_output;
use crate::syntax::Expr;
pub(super) use crate::value::ValueLimits;
use crate::{Diagnostic, RuntimeFailure};
use feelite_decnum::DecimalScale;
use std::collections::HashMap;

#[derive(Clone, Copy)]
pub(crate) struct EvaluationLimits {
    operation_units: usize,
    steps: usize,
    call_depth: usize,
    value: ValueLimits,
}

impl EvaluationLimits {
    pub(crate) fn value_limits(&self) -> ValueLimits {
        self.value
    }

    pub(crate) const DEFAULT: Self = Self {
        operation_units: 1 << 20,
        steps: 100_000,
        call_depth: Self::MAX_CALL_DEPTH,
        value: ValueLimits::HARD,
    };

    pub(super) const MAX_CALL_DEPTH: usize = 128;

    pub(crate) fn from_options(options: EvaluationOptions) -> Option<Self> {
        let d = Self::DEFAULT;
        Some(Self {
            steps: configured_limit(options.max_steps, d.steps)?,
            operation_units: configured_limit(options.max_operation_units, d.operation_units)?,
            call_depth: configured_limit(options.max_call_depth, d.call_depth)?,
            value: ValueLimits::new(
                configured_limit(options.max_items, d.value.items)?,
                configured_limit(options.max_value_bytes, d.value.bytes)?,
                configured_limit(options.max_string_bytes, d.value.strings)?,
            ),
        })
    }
}

#[derive(Clone)]
pub(super) struct SourceFunction<'expr> {
    pub(super) formals: usize,
    pub(super) body: &'expr Expr,
}

#[derive(Clone, Copy)]
pub(super) struct ContextSlot(usize);

#[derive(Clone, Copy)]
pub(super) struct IteratorSlot(usize);

pub(super) struct ContextFrame<'expr> {
    pub(super) entries: Vec<Entry>,
    pub(super) functions: Vec<Option<SourceFunction<'expr>>>,
}

pub(super) enum Frame {
    Context(ContextSlot),
    Iterator(IteratorSlot),
    FilterIndex,
    Formals { args: Vec<Value> },
}

pub(super) struct Evaluation<'a, 'expr> {
    pub(super) input: Option<&'a HashMap<usize, Value>>,
    pub(super) context: &'a EvaluationContext,
    pub(super) callbacks: &'a [ValidHostFunction],
    pub(super) automatic_scale: DecimalScale,
    pub(super) division_mode: crate::DivisionMode,
    pub(super) frames: Vec<Frame>,
    contexts: Vec<ContextFrame<'expr>>,
    iterators: Vec<Value>,
    operations: usize,
    steps_remaining: usize,
    call_depth_remaining: usize,
    layout: ValueLimits,
    pub(super) warnings: Vec<Diagnostic>,
}

impl<'a, 'expr> Evaluation<'a, 'expr> {
    fn consume_within_limit(
        context: &EvaluationContext,
        remaining: &mut usize,
        units: usize,
        span: Span,
        operation: &str,
        message: &'static str,
    ) -> Result<(), RuntimeFailure> {
        context.check().map_err(RuntimeFailure::Stopped)?;
        *remaining = remaining.checked_sub(units).ok_or_else(|| {
            Diagnostic::new(span, "RESOURCE_LIMIT", message).at_operation(operation)
        })?;
        Ok(())
    }

    pub(super) fn enter_node(&mut self, span: Span, operation: &str) -> Result<(), RuntimeFailure> {
        Self::consume_within_limit(
            self.context,
            &mut self.steps_remaining,
            1,
            span,
            operation,
            "evaluated expression limit exceeded",
        )
    }

    pub(super) fn spend_data(
        &mut self,
        span: Span,
        operation: &str,
        units: usize,
    ) -> Result<(), RuntimeFailure> {
        Self::consume_within_limit(
            self.context,
            &mut self.operations,
            units,
            span,
            operation,
            "evaluation data throughput limit exceeded",
        )
    }

    pub(super) fn call_depth_available(&self) -> bool {
        self.call_depth_remaining != 0
    }

    pub(super) fn enter_source_call(&mut self) {
        self.call_depth_remaining -= 1;
    }

    pub(super) fn leave_source_call(&mut self) {
        self.call_depth_remaining += 1;
    }

    pub(super) fn with_context(
        input: Option<&'a HashMap<usize, Value>>,
        automatic_scale: DecimalScale,
        limits: EvaluationLimits,
        context: &'a EvaluationContext,
    ) -> Self {
        Self {
            input,
            context,
            callbacks: &[],
            automatic_scale,
            division_mode: crate::DivisionMode::default(),
            frames: Vec::new(),
            contexts: Vec::new(),
            iterators: Vec::new(),
            operations: limits.operation_units,
            steps_remaining: limits.steps,
            call_depth_remaining: limits.call_depth,
            layout: limits.value_limits(),
            warnings: Vec::new(),
        }
    }

    pub(super) fn collection_size(&self) -> iteration_output::Size {
        self.layout.collection_size()
    }

    pub(super) fn push_context(&mut self, entries: Vec<Entry>) -> ContextSlot {
        let slot = ContextSlot(self.contexts.len());
        self.contexts.push(ContextFrame {
            entries,
            functions: Vec::new(),
        });
        self.frames.push(Frame::Context(slot));
        slot
    }

    pub(super) fn push_iterator(&mut self, value: Value) -> IteratorSlot {
        let slot = IteratorSlot(self.iterators.len());
        self.iterators.push(value);
        self.frames.push(Frame::Iterator(slot));
        slot
    }

    pub(super) fn push_formals(&mut self, args: Vec<Value>) {
        self.frames.push(Frame::Formals { args });
    }

    pub(super) fn context(&self, slot: ContextSlot) -> &ContextFrame<'expr> {
        &self.contexts[slot.0]
    }

    pub(super) fn context_mut(&mut self, slot: ContextSlot) -> &mut ContextFrame<'expr> {
        &mut self.contexts[slot.0]
    }

    pub(super) fn iterator(&self, slot: IteratorSlot) -> &Value {
        &self.iterators[slot.0]
    }

    pub(super) fn update_iterator(&mut self, slot: IteratorSlot, value: Value) {
        self.iterators[slot.0] = value;
    }

    pub(super) fn pop_frame(&mut self) {
        match self.frames.pop() {
            Some(Frame::Context(slot)) => self.contexts.truncate(slot.0),
            Some(Frame::Iterator(slot)) => self.iterators.truncate(slot.0),
            Some(Frame::Formals { .. } | Frame::FilterIndex) | None => {}
        }
    }

    pub(super) fn value_limits(&self) -> ValueLimits {
        self.layout
    }
}

impl ValueLimits {
    pub(super) fn collection_size(&self) -> iteration_output::Size {
        iteration_output::Size::new(*self)
    }
}

#[cfg(test)]
pub(super) mod frame_storage_tests {
    use super::super::failure::EvaluationFailure;
    use super::*;
    use crate::eval::tests::FailureDiagnostic as _;

    fn state(context: &EvaluationContext) -> Evaluation<'_, '_> {
        Evaluation::with_context(
            None,
            feelite_decnum::DecimalScale::DEFAULT,
            EvaluationLimits::DEFAULT,
            context,
        )
    }

    #[test]
    fn spending_data_stops_on_cancellation_and_expiry() {
        use crate::EvaluationStop;
        let (cancelled, signal) = EvaluationContext::cancellable();
        signal.cancel();
        let expired = EvaluationContext::new().with_deadline(std::time::Instant::now());
        let span = Span {
            start: 0,
            end: 1,
            line: 1,
            column: 1,
        };
        for (context, expected) in [
            (cancelled, EvaluationStop::Cancelled),
            (expired, EvaluationStop::DeadlineExceeded),
        ] {
            assert!(matches!(
                state(&context).spend_data(span, "all", 1),
                Err(RuntimeFailure::Stopped(stop)) if stop == expected
            ));
        }
    }

    #[test]
    fn missing_resolved_slots_are_internal_but_inputs_can_be_unbound() {
        use super::super::source_eval;
        use crate::syntax::ExprKind;
        let context = EvaluationContext::new();

        let local = crate::compile("{a:true,b:a}").unwrap();
        let ExprKind::Context(entries) = &local.root.kind else {
            panic!("context")
        };
        assert!(matches!(entries[1].value.kind, ExprKind::Local(..)));
        let expr = &entries[1].value;
        let err = source_eval::evaluate(&mut state(&context), expr, local.source())
            .unwrap_err()
            .into_diagnostic();
        assert_eq!(err.code.as_ref(), "INTERNAL_ERROR");
        assert_eq!(err.span, expr.span);

        let local_call = crate::compile("{f:function() true,r:f()}").unwrap();
        let ExprKind::Context(entries) = &local_call.root.kind else {
            panic!("context")
        };
        let host = crate::Environment::new(["optional_input"])
            .unwrap()
            .with_host_functions(vec![crate::HostFunction::new(
                "test_callback",
                &[],
                |_, _| {
                    Ok(crate::HostCallReport {
                        value: Value::Boolean(true),
                        issues: vec![],
                    })
                },
            )])
            .unwrap();
        let host_call = host.compile("test_callback()").unwrap();
        for (expr, source) in [
            (&entries[1].value, local_call.source()),
            (&host_call.root, host_call.source()),
        ] {
            let ExprKind::Call(callee, ..) = &expr.kind else {
                panic!("call")
            };
            let err = source_eval::evaluate(&mut state(&context), expr, source)
                .unwrap_err()
                .into_diagnostic();
            assert_eq!(err.code.as_ref(), "INTERNAL_ERROR");
            let expected_span = if matches!(callee.kind, crate::syntax::CalleeKind::Host(_)) {
                expr.span
            } else {
                callee.span
            };
            assert_eq!(err.span, expected_span);
        }

        let input = host.compile("optional_input").unwrap();
        let err = source_eval::evaluate(&mut state(&context), &input.root, input.source())
            .unwrap_err()
            .into_diagnostic();
        assert_eq!(err.code.as_ref(), "UNKNOWN_NAME");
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
        let context = EvaluationContext::new();
        let mut evaluation = state(&context);
        let value = super::super::source_eval::evaluate(&mut evaluation, &good.root, good.source())
            .map_err(crate::eval::tests::FailureDiagnostic::into_diagnostic)
            .unwrap();
        let Value::List(values) = value else {
            panic!("a two-element numeric list is required");
        };
        let actual = values
            .as_slice()
            .iter()
            .map(|value| value.as_number().unwrap().to_decimal_text(16).unwrap())
            .collect::<Vec<_>>();
        assert_eq!(actual, ["14", "15"]);
        let mut fresh = state(&context);
        let result = super::super::source_eval::evaluate(&mut fresh, &bad.root, bad.source());
        assert!(
            matches!(result, Err(EvaluationFailure::SemanticStop(d)) if d.code == "DIVISION_BY_ZERO")
        );
    }
}
