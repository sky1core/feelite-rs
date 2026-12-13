// SPDX-License-Identifier: Apache-2.0
use super::failure::EvaluationFailure;
use super::failure::EvaluationResult;
use super::failure::semantic_stop;
use super::failure::type_error;
use super::numeric::NUMERIC_CAUSE;
use crate::Diagnostic;
use crate::Entry;
use crate::Span;
use crate::Value;
use crate::number::{decimal_text, literal};
use crate::syntax::ScalarConversion;
fn invalid_number(span: Span, operation: &str, message: &str) -> EvaluationFailure {
    semantic_stop(
        Diagnostic::new(span, "INVALID_ARGUMENT", message)
            .at_operation(operation)
            .with_cause(NUMERIC_CAUSE),
    )
}

pub(super) fn scalar(
    conversion: ScalarConversion,
    values: &[Value],
    span: Span,
) -> EvaluationResult<Value> {
    let op = conversion.text();
    let issue =
        |code, message| semantic_stop(Diagnostic::new(span, code, message).at_operation(op));
    let mismatch = || type_error(span, op, "argument types do not match this function");
    let arity = || {
        issue(
            "INVALID_ARITY",
            "the call has an unsupported number of arguments",
        )
    };
    let count = values.len();
    match conversion {
        ScalarConversion::Not => {
            let [value] = values else { return Err(arity()) };
            match value {
                Value::Boolean(value) => Ok(Value::Boolean(!value)),
                Value::Null => Ok(Value::Null),
                Value::List(list)
                    if matches!(list.as_slice(), [Value::Boolean(_) | Value::Null]) =>
                {
                    Err(EvaluationFailure::SubsetStop(
                        Diagnostic::new(
                            span,
                            "SUBSET_UNSUPPORTED",
                            "this subset does not unwrap a list argument for this call",
                        )
                        .at_operation(op),
                    ))
                }
                _ => Err(mismatch()),
            }
        }
        ScalarConversion::Number => {
            if !matches!(count, 1 | 3) {
                return Err(arity());
            }
            let (raw, style) = match values {
                [Value::String(raw)] => (raw, literal::TextStyle::Bare),
                [Value::Number(n)] => return Ok(Value::Number(n.clone())),
                [
                    Value::String(raw),
                    group @ (Value::String(_) | Value::Null),
                    decimal @ (Value::String(_) | Value::Null),
                ] => (
                    raw,
                    literal::TextStyle::NumberConversion {
                        group: group.as_str(),
                        decimal: decimal.as_str(),
                    },
                ),
                [Value::Null]
                | [
                    Value::Null,
                    Value::String(_) | Value::Null,
                    Value::String(_) | Value::Null,
                ] => {
                    return Err(invalid_number(
                        span,
                        op,
                        "number conversion does not accept null",
                    ));
                }
                _ => {
                    let domain = |v: &Value| {
                        matches!(v, Value::Null | Value::String(_))
                            || count == 1 && matches!(v, Value::Number(_))
                    };
                    if values.iter().all(|value| match value {
                        Value::List(list) => matches!(list.as_slice(), [child] if domain(child)),
                        _ => domain(value),
                    }) {
                        return Err(EvaluationFailure::SubsetStop(
                            Diagnostic::new(
                                span,
                                "SUBSET_UNSUPPORTED",
                                "this subset does not unwrap a list argument for this call",
                            )
                            .at_operation(op),
                        ));
                    }
                    return Err(mismatch());
                }
            };
            let digits = literal::digits(raw, style).map_err(|failure| match failure {
                literal::LiteralFailure::InvalidText => invalid_number(
                    span,
                    op,
                    "separator processing must produce exactly one decimal literal",
                ),
                failure => semantic_stop(failure.diagnostic(span, op)),
            })?;
            Ok(Value::Number(digits.into_number()))
        }
    }
}

fn function_string_error(span: Span) -> EvaluationFailure {
    type_error(span, "string", "cannot convert function value to string")
}

enum RenderStep<'a> {
    Value(&'a Value),
    List(&'a [Value], bool),
    Context(std::slice::Iter<'a, Entry>, bool),
}

pub(super) fn render_string(values: &[Value], span: Span, cap: usize) -> EvaluationResult<Value> {
    let [value] = values else {
        return Err(semantic_stop(
            Diagnostic::new(
                span,
                "INVALID_ARITY",
                "the call has an unsupported number of arguments",
            )
            .at_operation("string"),
        ));
    };
    super::publication::validate(value, span, "string")?;
    let layout = value.layout();
    if layout.contains_function {
        return Err(function_string_error(span));
    }
    if value.is_null() {
        return Ok(Value::Null);
    }
    // The payload already includes every string, key, and possible
    // numeric byte. Add at most nine bytes per node for framing,
    // incoming separators, and spelling of Boolean or null.
    let framing = if matches!(value, Value::List(_) | Value::Context(_)) {
        layout.usage.items.saturating_mul(9)
    } else if matches!(value, Value::Boolean(_)) {
        4
    } else {
        0
    };
    let output_bound = layout.usage.bytes.saturating_add(framing).min(cap);
    let cursor_bound = layout.height.saturating_add(1);
    let text = String::with_capacity(output_bound);
    let mut pending = Vec::with_capacity(cursor_bound);
    pending.push(RenderStep::Value(value));
    let mut render = StringRendering {
        pending,
        text,
        span,
        max_bytes: cap,
    };
    while let Some(step) = render.pending.pop() {
        render.advance(step)?;
    }
    Ok(Value::String(render.text.into()))
}

struct StringRendering<'a> {
    pending: Vec<RenderStep<'a>>,
    text: String,
    span: Span,
    max_bytes: usize,
}

impl<'a> StringRendering<'a> {
    fn limited(&self) -> Diagnostic {
        Diagnostic::new(self.span, "RESOURCE_LIMIT", "string conversion bytes")
            .at_operation("string")
    }

    fn write(&mut self, text: &str) -> EvaluationResult<()> {
        if !decimal_text::fits_output(self.text.len(), text.len(), self.max_bytes) {
            return Err(EvaluationFailure::Failure(self.limited()));
        }
        self.text.push_str(text);
        Ok(())
    }

    fn advance(&mut self, step: RenderStep<'a>) -> EvaluationResult<()> {
        match step {
            RenderStep::List(values, has_items) => {
                let Some((value, rest)) = values.split_first() else {
                    return self.write(if has_items { " ]" } else { "]" });
                };
                if has_items {
                    self.write(", ")?;
                }
                self.pending.push(RenderStep::List(rest, true));
                self.pending.push(RenderStep::Value(value));
                Ok(())
            }
            RenderStep::Context(mut rows, has_items) => {
                let Some(entry) = rows.next() else {
                    return self.write(if has_items { " }" } else { "}" });
                };
                if has_items {
                    self.write(", ")?;
                }
                self.write(&entry.name)?;
                self.write(" : ")?;
                self.pending.push(RenderStep::Context(rows, true));
                self.pending.push(RenderStep::Value(&entry.value));
                Ok(())
            }
            RenderStep::Value(value) => match value {
                Value::Null => self.write("null"),
                Value::Boolean(b) => self.write(if *b { "true" } else { "false" }),
                Value::String(text) => self.write(text),
                Value::Number(number) => self.write(number.render_checked_digits().as_str()),
                Value::Function(_) => Err(function_string_error(self.span)),
                Value::List(items) => {
                    self.write("[ ")?;
                    self.pending.push(RenderStep::List(items.as_slice(), false));
                    Ok(())
                }
                Value::Context(entries) => {
                    self.write("{ ")?;
                    self.pending
                        .push(RenderStep::Context(entries.as_slice().iter(), false));
                    Ok(())
                }
            },
        }
    }
}

#[cfg(test)]
#[test]
fn pure_scalar_conversions_compute_not_and_number() {
    use crate::eval::tests::FailureDiagnostic as _;
    let span = crate::compile("0").unwrap().root.span;
    for (operation, input, expected) in [
        (
            ScalarConversion::Not,
            Value::Boolean(true),
            b"false".as_slice(),
        ),
        (ScalarConversion::Not, Value::Null, b"null"),
        (
            ScalarConversion::Number,
            Value::new_string(b"1.25").unwrap(),
            b"1.25",
        ),
    ] {
        let value =
            scalar(operation, &[input], span).unwrap_or_else(|e| panic!("{}", e.into_diagnostic()));
        assert_eq!(value.to_json().unwrap(), expected);
    }
    let error = scalar(ScalarConversion::Not, &[Value::from(1)], span).unwrap_err();
    assert_eq!(error.into_diagnostic().code, "TYPE_MISMATCH");
}

#[cfg(kani)]
mod number_string_cap_kani {
    use super::{EvaluationFailure, Span, Value, render_string};
    use crate::Diagnostic;
    use crate::number::{DigitDomain, decimal_text::decimal_text_cap_kani::arbitrary_number};

    fn default_string_limit() -> usize {
        crate::eval::EvaluationLimits::DEFAULT
            .value_limits()
            .max_string_bytes()
    }

    fn arbitrary_span() -> Span {
        Span {
            start: kani::any(),
            end: kani::any(),
            line: kani::any(),
            column: kani::any(),
        }
    }

    impl<'a> super::StringRendering<'a> {
        fn unexpected_advance(&mut self, _: super::RenderStep<'a>) -> super::EvaluationResult<()> {
            panic!("an invalid input must not be rendered")
        }
    }

    fn assert_bytes(actual: &[u8], expected: &[u8]) {
        assert_eq!(actual.len(), expected.len());
        let i = usize::from(kani::any::<u8>());
        if i < expected.len() {
            assert_eq!(actual[i], expected[i]);
        }
    }

    fn assert_site(diagnostic: &Diagnostic, span: Span) {
        assert_eq!(diagnostic.span.start, span.start);
        assert_eq!(diagnostic.span.end, span.end);
        assert_eq!(diagnostic.span.line, span.line);
        assert_eq!(diagnostic.span.column, span.column);
        assert_bytes(diagnostic.operation.as_bytes(), b"string");
    }

    #[kani::proof]
    #[kani::unwind(3)]
    #[kani::stub(
        super::StringRendering::advance,
        super::StringRendering::unexpected_advance
    )]
    fn render_string_rejects_before_advance() {
        let selector: u8 = kani::any();
        kani::assume(selector < 3);
        let domain = match selector {
            0 => DigitDomain::Overflow,
            1 => DigitDomain::FractionalPrecision,
            _ => DigitDomain::Precision,
        };
        let n = arbitrary_number(Err(domain));
        let span = arbitrary_span();
        let input = [Value::Number(n)];
        let result = render_string(&input, span, default_string_limit());
        core::mem::forget(input);
        assert!(matches!(&result, Err(EvaluationFailure::SemanticStop(_))));
        if let Err(EvaluationFailure::SemanticStop(diagnostic)) = &result {
            assert_bytes(diagnostic.code.as_bytes(), b"NUMBER_OVERFLOW");
            assert_site(diagnostic, span);
        }
        kani::cover!(selector == 0 && matches!(&result, Err(EvaluationFailure::SemanticStop(_))));
        kani::cover!(selector == 1 && matches!(&result, Err(EvaluationFailure::SemanticStop(_))));
        kani::cover!(selector == 2 && matches!(&result, Err(EvaluationFailure::SemanticStop(_))));
        core::mem::forget(result);
    }

    #[cfg(extended_numeric_checks)]
    use crate::{
        Number,
        number::decimal_text::{self, rendered_ascii_kani as contract},
    };

    #[cfg(extended_numeric_checks)]
    fn render_contract(number: &Number) -> decimal_text::PlainDecimal {
        contract::public_ascii_contract(number.exact_operand())
    }

    #[cfg(extended_numeric_checks)]
    #[kani::proof]
    #[kani::unwind(6)]
    #[kani::stub(Number::render_checked_digits, render_contract)]
    fn numeric_string_single_advance_output() {
        let position: u8 = kani::any();
        let input = Value::Number(contract::prepare_public_input(position));
        let span = arbitrary_span();
        let cap: usize = kani::any();
        let mut rendering = super::StringRendering {
            pending: Vec::new(),
            text: String::with_capacity(cap.min(41)),
            span,
            max_bytes: cap,
        };
        let result = rendering.advance(super::RenderStep::Value(&input));
        let (len, expected_byte) = contract::observed_output();
        assert!(rendering.pending.is_empty());
        if result.is_ok() {
            assert!(len <= cap);
            assert_eq!(rendering.text.len(), len);
            let i = usize::from(position);
            if i < len {
                assert_eq!(rendering.text.as_bytes()[i], expected_byte);
            }
        } else {
            assert_ne!(cap, default_string_limit());
            assert!(rendering.text.is_empty());
            assert!(matches!(&result, Err(EvaluationFailure::Failure(_))));
            if let Err(EvaluationFailure::Failure(diagnostic)) = &result {
                assert_bytes(diagnostic.code.as_bytes(), b"RESOURCE_LIMIT");
                assert_site(diagnostic, span);
            }
        }
        kani::cover!(cap < len && result.is_err());
        kani::cover!(cap == default_string_limit() && len == 41 && result.is_ok());
        kani::cover!(position > 0 && usize::from(position) < len && result.is_ok());
        core::mem::forget(rendering);
        core::mem::forget(input);
        core::mem::forget(result);
    }
}
