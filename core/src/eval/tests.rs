// SPDX-License-Identifier: Apache-2.0
use super::*;

#[test]
fn saturated_data_sizes_remain_saturated_in_units() {
    assert_eq!(data_units(usize::MAX, 0), usize::MAX);
    assert_eq!(data_units(0, usize::MAX), usize::MAX);
}

#[test]
fn lookup_units_preserve_order_beyond_pointer_width() {
    let rows = usize::MAX / 2;
    assert!(lookup_units(rows, "abc") < lookup_units(rows, "abcd"));
}

pub(super) fn builtin_args(values: &[Value]) -> BuiltinArguments<'_> {
    use crate::value::Kinds;
    let kinds = values.iter().fold(Kinds::EMPTY, |kinds, value| {
        kinds.union(Kinds::of(value.kind()))
    });
    BuiltinArguments {
        values,
        kinds,
        form: None,
    }
}

pub(super) trait FailureDiagnostic {
    fn into_diagnostic(self) -> Diagnostic;
}

impl FailureDiagnostic for EvaluationFailure {
    fn into_diagnostic(self) -> Diagnostic {
        match self {
            Self::Runtime(RuntimeFailure::Diagnostic(diagnostic)) => diagnostic,
            Self::Runtime(other) => panic!("expected a diagnostic, got {other:?}"),
            Self::SemanticStop(diagnostic)
            | Self::SubsetStop(diagnostic)
            | Self::Failure(diagnostic) => diagnostic,
        }
    }
}

#[test]
fn collection_results_preserve_values_with_and_without_source_calls() {
    for (source, expected, depth) in [
        ("reverse([null,[null]])", "[[null],null]", 3),
        (
            "[null,[null]][not(item instance of number)]",
            "[null,[null]]",
            3,
        ),
        ("[null,[null]]", "[null,[null]]", 3),
        ("{a:[null], b:null}", r#"{"a":[null],"b":null}"#, 3),
        ("[{a:[null]}].a", "[[null]]", 3),
        (r#"context put({a:[null]}, "a", null)"#, r#"{"a":null}"#, 2),
    ] {
        let call = format!(
            "{{f:function() null,r:{}}}.r",
            source.replacen("null", "f()", 1)
        );
        for source in [source, call.as_str()] {
            let result = crate::compile(source).unwrap().evaluate_value().unwrap();
            assert_eq!(
                result.to_json(usize::MAX).unwrap(),
                expected.as_bytes(),
                "{source}"
            );
            let debug = format!("{result:?}");
            assert_eq!(debug_field(&debug, "depth:"), Some(depth), "{source}");
        }
    }
    let empty = crate::compile("{}").unwrap().evaluate_value().unwrap();
    assert_eq!(empty.to_json(usize::MAX).unwrap(), b"{}");
}

fn debug_field(debug: &str, label: &str) -> Option<usize> {
    debug
        .split_once(label)?
        .1
        .trim_start()
        .split(|ch: char| !ch.is_ascii_digit())
        .next()?
        .parse()
        .ok()
}

#[test]
fn context_debug_displays_length_and_depth_without_entries() {
    // Collections display only length and depth.
    for (source, length, depth) in [
        ("{}", 0, 1),
        (r#"{left:[null], right:"unrendered entry"}"#, 2, 3),
    ] {
        let value = crate::compile(source).unwrap().evaluate_value().unwrap();
        let debug = format!("{value:?}");
        assert_eq!(debug_field(&debug, "len:"), Some(length), "{debug}");
        assert_eq!(debug_field(&debug, "depth:"), Some(depth), "{debug}");
        for entry in ["left", "right", "unrendered entry"] {
            assert!(!debug.contains(entry), "{debug}");
        }
    }
}

#[test]
fn publication_preserves_values_and_validates_every_occurrence() {
    // publication preserves the logical result, including
    // repeated values in lists or contexts. 2^100 is computed independently.
    let power = 2u128.pow(100);
    let list = format!("[[{power}],[{power}]]");
    let context = format!(r#"[{{"x":{power}}},{{"x":{power}}}]"#);
    for (source, expected) in [
        ("{a:[2.00**100],r:[a,a]}.r", list.as_str()),
        ("[[2.00**100],[2.00**100]]", list.as_str()),
        ("{a:{x:2.00**100},r:[a,a]}.r", context.as_str()),
        ("{a:[17],r:[a,a]}.r", "[[17],[17]]"),
    ] {
        let result = crate::compile(source).unwrap().evaluate_value().unwrap();
        assert_eq!(
            result.to_json(usize::MAX).unwrap(),
            expected.as_bytes(),
            "{source}"
        );
    }
    let inner = Value::new_list(vec![Value::Number(Number::from_fixed(
        &mut crate::number::WideSlots::default(),
        feelite_decnum::Uint256([1, 0, 0, 0]),
        -39,
        false,
    ))])
    .unwrap();
    let outer = Value::new_list(vec![inner.clone(), inner.clone()]).unwrap();
    let span = Span {
        start: 0,
        end: 0,
        line: 1,
        column: 1,
    };
    let result = publication::validate(&outer, span, "");
    let Err(EvaluationFailure::SemanticStop(report)) = result else {
        panic!("expected a bounded numeric range report");
    };
    assert_eq!(report.code, "NUMBER_OVERFLOW");
    let original = inner.as_list().unwrap()[0]
        .as_number()
        .unwrap()
        .exact_operand();
    assert!(!original.is_zero());
}

#[test]
fn composite_publication_reports_each_numeric_domain_with_valid_siblings() {
    use crate::Entry;
    let span = source_span("null");
    let number = |coefficient, exponent| {
        Value::Number(Number::from_fixed(
            &mut crate::number::WideSlots::default(),
            feelite_decnum::Uint256([coefficient, 0, 0, 0]),
            exponent,
            false,
        ))
    };
    let out_of_magnitude = number(1, 38);
    let excessive_fractional_places = number(123, -39);
    let tail = Value::new_list(vec![Value::from(1); 16_384]).unwrap();
    for (invalid, expected) in [
        (
            out_of_magnitude,
            "the numeric value is outside the supported range",
        ),
        (
            excessive_fractional_places,
            "numeric value exceeds supported fractional precision",
        ),
    ] {
        let input = Value::new_context(vec![
            Entry {
                name: "first".into(),
                value: Value::new_list(vec![tail.clone(), invalid]).unwrap(),
            },
            Entry {
                name: "second".into(),
                value: Value::from(7),
            },
        ])
        .unwrap();
        let error = publication::validate(&input, span, "{")
            .unwrap_err()
            .into_diagnostic();
        assert_eq!(error.code, "NUMBER_OVERFLOW");
        assert_eq!(error.message.as_ref(), expected);
        assert_eq!(error.span, span);
        assert_eq!(error.operation.as_ref(), "{");
        assert_eq!(error.cause.as_ref(), "DMN-1.6/numeric-semantics");
    }
}

// a caller stop is distinct from exceeding a configured limit.
#[test]
fn evaluation_cancellation_is_not_a_resource_diagnostic() {
    let program = crate::compile("2**2").unwrap();
    let (context, signal) = EvaluationContext::cancellable();
    signal.cancel();
    assert!(matches!(
        program.evaluate_with_context(None, &context),
        Err(RuntimeFailure::Cancelled)
    ));
}

// Check the canonical power result bytes and refusal when they exceed
// the output limit.
#[test]
fn normalized_power_preserves_fixed_output_boundary() {
    use crate::Environment;
    let value = crate::compile("round half up(2.00**100, 8)")
        .unwrap()
        .evaluate_value()
        .unwrap();
    let env = Environment::new(["x"])
        .unwrap()
        .with_evaluation_limits(crate::EvaluationLimits {
            memory_bytes: 80 << 10,
            ..Default::default()
        });
    let input = env.prepare_input([("x", value)]).unwrap();
    let program = env.compile("string(x)").unwrap();
    let wanted = (1u128 << 100).to_string();
    assert!(
        matches!(program.evaluate_prepared(&input), Ok(EvaluationOutcome::Value(Value::String(s))) if s.as_ref() == wanted)
    );
    assert!(matches!(
        env.compile("string(for i in 1..2400 return x)").unwrap().evaluate_prepared(&input),
        Err(RuntimeFailure::Diagnostic(d)) if d.code == "RESOURCE_LIMIT"
    ));
}

// byte limits apply to the complete requested string, with no
// truncation.
#[test]
fn public_scalar_string_preserves_actual_publication_input() {
    use crate::Environment;

    let environment = Environment::new(["x"]).unwrap();
    let context = EvaluationContext::default();
    for source in ["string(x)", "{f:function(y) y,r:string(f(x))}.r"] {
        let program = environment.compile(source).unwrap();
        for (input_text, expected) in [
            ("0", "0"),
            ("-12.3400", "-12.34"),
            ("0.000000123", "0.000000123"),
            (
                "-0.00000000000000000000000000000000000001",
                "-0.00000000000000000000000000000000000001",
            ),
            (
                "99999999999999999999.999999999999999999",
                "99999999999999999999.999999999999999999",
            ),
        ] {
            let input = environment
                .prepare_input([("x", Value::new_number(input_text).unwrap())])
                .unwrap();
            let result = program.evaluate_with_context(Some(&input), &context);
            let Ok(EvaluationOutcome::Value(Value::String(result))) = result else {
                panic!("plain decimal did not publish: {source}: {input_text}");
            };
            assert_eq!(result.as_bytes(), expected.as_bytes());
        }
    }
}

#[test]
fn public_scalar_string_keeps_original_bytes_with_warnings() {
    use crate::{Environment, HostCallReport, HostFunction, HostIssue};

    let number = Value::from_json(b"-12.3400").unwrap();
    let environment = Environment::new(std::iter::empty::<&str>())
        .unwrap()
        .with_host_functions(vec![HostFunction::new("mark", &[], move |_, _| {
            Ok(HostCallReport::Success {
                value: number.clone(),
                warnings: vec![HostIssue {
                    code: "MARK_WARNING".into(),
                    message: "test warning".into(),
                    cause: String::new(),
                }],
            })
        })])
        .unwrap();
    let context = EvaluationContext::default();
    let source = "string(mark())";
    let program = environment.compile(source).unwrap();
    let result = program.evaluate_with_context(None, &context);
    let Ok(EvaluationOutcome::WithWarnings {
        value: Value::String(returned),
        warnings,
        error: None,
    }) = result
    else {
        panic!("expected exactly a public string and warnings in {source}");
    };
    assert_eq!(warnings.len(), 1);
    assert_eq!(warnings[0].code, "MARK_WARNING");
    assert_eq!(returned.as_bytes(), b"-12.34");
}

#[test]
fn public_negative_numbers_keep_arithmetic_sign_outside_formatter_coefficients() {
    use crate::{Environment, EvaluationContext};

    let cases = [
        "-99999999999999999999.999999999999999999",
        "-(10 ** 35) / 2",
        "-(10 ** 18) * (10 ** 18)",
        "-(10 ** 20 + 1)",
        "-(10 ** 37)",
    ];
    let context = EvaluationContext::new();
    let env = Environment::new(["x"]).unwrap();
    let stringify = env.compile("string(x)").unwrap();
    let check = |value: Value, label: &str| {
        let Value::Number(number) = &value else {
            panic!("non-number from {label}: {value:?}");
        };
        assert!(number.exact_operand().negative(), "{label}");
        let prepared = env.prepare_input([("x", value)]).unwrap();
        let outcome = stringify.evaluate_with_context(Some(&prepared), &context);
        let Ok(EvaluationOutcome::Value(Value::String(string))) = outcome else {
            panic!("string conversion failed for {label}: {outcome:?}");
        };
        assert!(
            string.starts_with('-') && !string[1..].starts_with('-'),
            "{label}: {string}"
        );
    };
    for expression in cases {
        check(
            crate::compile(expression)
                .unwrap()
                .evaluate_value()
                .unwrap(),
            expression,
        );
    }
    let token = format!("-{}.100", "1".repeat(36));
    check(
        Value::from_json(token.as_bytes()).unwrap(),
        "bounded exact JSON",
    );
    let tagged = format!(r#"["feelite/v1",["number","{token}"]]"#);
    check(
        Value::from_tagged_json(tagged.as_bytes()).unwrap(),
        "bounded tagged JSON",
    );
}

#[test]
fn wide_arithmetic_normalizes_stored_coefficients_before_the_next_operation() {
    let l = "1.00000000000000000000000000";
    let chained = format!("({l} * {l}) * {l}");
    let large = "10000000000000000000000000";
    let tiny = format!("0.{}1", "0".repeat(37));
    let scale = format!("(({large} * {large}) * {large})");
    let second = format!("({large} * 100000000000000)");
    let cases = [
        (chained.clone(), "1"),
        (format!("product([{l}, {l}, {l}])"), "1"),
        (format!("sum([{chained}, 0])"), "1"),
        (format!("({scale} + 0) * {tiny} * {tiny} * 10"), "1"),
        (format!("(0 - {scale}) * {tiny} * {tiny} * 10"), "-1"),
        (
            format!("({scale} + {second}) * {tiny} * {tiny} * 10"),
            "1.000000000000000000000000000000000001",
        ),
    ];
    for (source, whole) in cases {
        let value = crate::compile(&source)
            .unwrap()
            .evaluate_value()
            .unwrap_or_else(|error| panic!("{source}: {error:?}"));
        let number = value.as_number().unwrap();
        let display = number.to_decimal_text().unwrap();
        let normalized = if display.contains('.') {
            display.trim_end_matches('0').trim_end_matches('.')
        } else {
            &display
        };
        assert_eq!(normalized, whole, "{source}");
    }
}

#[test]
fn exact_arithmetic_keeps_small_integer_and_fractional_results() {
    for (source, expected) in [("(3 + 4) * 5", "35"), ("12345.67 * 0.25 - 1", "3085.4175")] {
        let value = crate::compile(source).unwrap().evaluate_value().unwrap();
        assert_eq!(
            value.as_number().unwrap().to_decimal_text().unwrap(),
            expected,
            "{source}"
        );
    }
}

#[test]
fn wide_arithmetic_caps_the_normalized_result_not_the_aligned_operands() {
    let p = "(10**37 * 10)";
    let max = format!("(({p} - 1) * ({p} + 1))");
    let dec_radix = "(10**37 * 10**37 * 10)";
    for source in [
        format!("(2 * {dec_radix}) - ({dec_radix} - 1) = {dec_radix} + 1"),
        format!("({dec_radix} - 1) - (2 * {dec_radix}) = -({dec_radix} + 1)"),
        format!("({dec_radix} - 0.1) + 0.1 = {dec_radix}"),
        format!("div(({max} - 1) - 8, 10) = div({max} - 19, 10) + 1"),
    ] {
        let answer = crate::compile(&source).unwrap().evaluate_value();
        assert!(
            matches!(answer, Ok(Value::Boolean(true))),
            "{source}: {answer:?}"
        );
    }
    for (overflow, operation) in [
        (format!("(9 * {dec_radix}) + {dec_radix}"), "+"),
        (format!("(-9 * {dec_radix}) - {dec_radix}"), "-"),
        (format!("(({max} - 1) + 5)"), "+"),
    ] {
        let source = format!("{overflow} > 0");
        let crate::ValueEvaluationError::Diagnostic(error) = crate::compile(&source)
            .unwrap()
            .evaluate_value()
            .unwrap_err()
        else {
            panic!("expected a semantic error")
        };
        assert_eq!(error.code, "NUMBER_OVERFLOW", "{source}");
        assert_eq!(error.operation.as_ref(), operation, "{source}");
        assert_eq!(
            (error.span.start, error.span.end),
            (0, overflow.len()),
            "{source}"
        );
    }
}

// Fractional positions are unsupported. An invalid integer position
// gets the ordinary diagnostic.
#[test]
fn fixed_list_position_keeps_fractional_and_range_outcomes_separate() {
    use crate::Environment;
    let env = Environment::new(["x"]).unwrap();
    let program = env.compile("remove([1,2,3], x)").unwrap();
    let ctx = EvaluationContext::default();
    let run = |text| {
        let number = Value::new_number(text).unwrap();
        let input = env.prepare_input([("x", number)]).unwrap();
        program.evaluate_with_context(Some(&input), &ctx).unwrap()
    };
    for text in ["2.00", "-2.00"] {
        let EvaluationOutcome::Value(list) = run(text) else {
            panic!("{text}")
        };
        assert_eq!(list.to_json(usize::MAX).unwrap(), b"[1,3]");
    }
    let one = format!("1.{}", "0".repeat(20));
    for (base, fractional) in [("2.00", false), ("-2.00", false), ("1.50", true)] {
        let source = format!("(({base}*{one})*{one})*{one}");
        let value = crate::compile(&source).unwrap().evaluate_value().unwrap();
        let expected = Value::new_number(base).unwrap();
        assert_eq!(
            value
                .as_number()
                .unwrap()
                .compare(expected.as_number().unwrap()),
            0,
            "{source}"
        );
        let input = env.prepare_input([("x", value)]).unwrap();
        let outcome = program.evaluate_with_context(Some(&input), &ctx).unwrap();
        if fractional {
            assert!(
                matches!(outcome, EvaluationOutcome::Invalid{error,..} if error.code=="SUBSET_UNSUPPORTED")
            );
        } else {
            let EvaluationOutcome::Value(v) = outcome else {
                panic!("{source}")
            };
            assert_eq!(v.to_json(usize::MAX).unwrap(), b"[1,3]");
        }
    }
    for text in ["0", "9223372036854775808", "-9223372036854775809"] {
        assert!(
            matches!(run(text), EvaluationOutcome::NullWithError(d) if d.code == "INVALID_ARGUMENT"),
            "{text}"
        );
    }
    for text in ["1.1", "-1.1", "9223372036854775808.5"] {
        assert!(
            matches!(run(text), EvaluationOutcome::Invalid {error,..} if error.code == "SUBSET_UNSUPPORTED"),
            "{text}"
        );
    }
}

// An absent integer index returns null. A fractional index is unsupported.
#[test]
fn fixed_positional_index_keeps_fraction_and_bounds() {
    use crate::Environment;

    let env = Environment::new(["x"]).unwrap();
    let program = env.compile("[10,20,30][x]").unwrap();
    let ctx = EvaluationContext::default();
    let one = "1.00000000000000000000";
    for (text, expected) in [("2.00", Some("20")), ("-2.00", Some("20")), ("1.50", None)] {
        let built = crate::compile(&format!("(({text}*{one})*{one})*{one}"))
            .unwrap()
            .evaluate_value()
            .unwrap();
        let source_number = Value::new_number(text).unwrap();
        assert_eq!(
            built
                .as_number()
                .unwrap()
                .compare(source_number.as_number().unwrap()),
            0,
            "{text}"
        );
        let input = env.prepare_input([("x", built)]).unwrap();
        let outcome = program.evaluate_with_context(Some(&input), &ctx).unwrap();
        match expected {
            Some(text) => {
                let EvaluationOutcome::Value(v) = outcome else {
                    panic!("{outcome:?}");
                };
                assert_eq!(v.to_json(usize::MAX).unwrap(), text.as_bytes());
            }
            None => assert!(
                matches!(outcome, EvaluationOutcome::Invalid {error,..} if error.code=="SUBSET_UNSUPPORTED")
            ),
        }
    }
    for text in [
        "0",
        "4",
        "-4",
        "9223372036854775808",
        "-9223372036854775809",
    ] {
        let input = env
            .prepare_input([("x", Value::new_number(text).unwrap())])
            .unwrap();
        let outcome = program.evaluate_with_context(Some(&input), &ctx).unwrap();
        assert!(
            matches!(outcome, EvaluationOutcome::Value(Value::Null)),
            "{text}: {outcome:?}"
        );
    }
}

#[test]
fn bounded_numeric_order_follows_actual_relational_callers() {
    use crate::{Environment, Number};
    let environment = Environment::new(["x", "y"]).unwrap();
    let from = |digits: &str, exponent: i64, sign: bool| {
        let words = crate::plain_decimal_expectations::coefficient_words(digits.bytes());
        assert_ne!(words[3], 0);
        Value::Number(Number::from_fixed(
            &mut crate::number::WideSlots::default(),
            feelite_decnum::Uint256(words),
            exponent,
            sign,
        ))
    };
    let whole = "9".repeat(37);
    let x = format!("{whole}{}", "0".repeat(38));
    let y = format!("{whole}1{}", "0".repeat(37));
    for (negative, less) in [(false, true), (true, false)] {
        let input = environment
            .prepare_input([
                ("x", from(&x, -38, negative)),
                ("y", from(&y, -38, negative)),
            ])
            .unwrap();
        for (expression, expected) in [
            ("x < y", less),
            ("x <= y", less),
            ("x > y", !less),
            ("x >= y", !less),
            ("x = y", false),
            ("x = x", true),
            ("[x,x] = [x,y]", false),
            ("[x,x] != [x,y]", true),
            ("list contains([x], y)", false),
            ("list contains([x], x)", true),
        ] {
            let p = environment.compile(expression).unwrap();
            assert!(
                matches!(p.evaluate_prepared_value(&input),Ok(Value::Boolean(value)) if value == expected),
                "{expression}"
            );
        }
    }
}

#[test]
fn comparison_orders_different_coefficient_widths_exactly() {
    // All compared values are multiples of 2^127; cancel it in the oracle.
    let source = "{b:(2**126)*2,a:2*b,y:10*b,r:[a >= y,y > a,a > b]}.r";
    let expected = [2 >= 10, 10 > 2, 2 > 1];
    let got = crate::compile(source).unwrap().evaluate_value().unwrap();
    let Value::List(items) = got else {
        panic!("expected a list of comparison results: {got:?}");
    };
    assert_eq!(items.as_slice().len(), expected.len());
    for (actual, expected) in items.as_slice().iter().zip(expected) {
        assert!(
            matches!(actual, Value::Boolean(v) if *v == expected),
            "{actual:?}"
        );
    }
}

#[test]
fn four_word_intermediate_values_reach_integer_consumers() {
    let g = "(4*(10**37)*(10**37)*10)";
    let x = format!("(stddev([0,{g},2*{g}])-1)");
    for (name, want) in [("odd", true), ("even", false)] {
        let got = crate::compile(&format!("{name}({x})"))
            .unwrap()
            .evaluate_value();
        assert!(matches!(got, Ok(Value::Boolean(v)) if v == want), "{got:?}");
    }
    let got = crate::compile(&format!("[10,20,30][{x}]"))
        .unwrap()
        .evaluate_value();
    assert!(matches!(got, Ok(Value::Null)), "{got:?}");
    for expr in [
        format!("remove([10,20,30],{x})"),
        format!("substring(\"a가😀bc\",{x})"),
    ] {
        let got = crate::compile(&expr).unwrap().evaluate_value();
        assert!(
            matches!(&got, Err(crate::ValueEvaluationError::Diagnostic(d)) if d.code == "INVALID_ARGUMENT"),
            "{expr}: {got:?}"
        );
    }
}

#[test]
fn numeric_comparison_orders_final_and_intermediate_coefficients_exactly() {
    let source = "{a:2**126 * 2**126,b:a - 1,r:[a > b,b < a,a >= b,b <= a,a != b,a = b + 1,-a < -b,b in [a,b],list contains([a,b], b)]}.r";
    let value = crate::compile(source).unwrap().evaluate_value().unwrap();
    let Value::List(items) = value else {
        panic!("expected boolean comparison results");
    };
    assert_eq!(items.as_slice().len(), 9);
    assert!(
        items
            .as_slice()
            .iter()
            .all(|item| item.as_bool() == Some(true))
    );

    let source = "{a:2**126 * 2**126,b:a - 1,f:function(x,y) x > y,r:f(a,b)}.r";
    let value = crate::compile(source).unwrap().evaluate_value().unwrap();
    assert_eq!(value.as_bool(), Some(true));
}

// A nested function cannot be converted to text.
#[test]
fn nested_function_is_rejected_before_string_or_wire_rendering() {
    let span = source_span("null");
    let nested = Value::new_list(vec![
        Value::new_list(vec![Value::source_function()]).unwrap(),
    ])
    .unwrap();
    let context = EvaluationContext::new();
    let mut state = Evaluation::with_context(
        None,
        feelite_decnum::DecimalScale::DEFAULT,
        &context,
        WideSlots::default(),
        crate::EvaluationLimits::default(),
    );
    let value = super::builtin_collection::concatenate(
        &mut state,
        span,
        "concatenate",
        std::slice::from_ref(&nested),
    )
    .unwrap_or_else(|failure| panic!("{}", failure.into_diagnostic()));
    let failure = super::conversion::render_string(std::slice::from_ref(&value), span, &mut state)
        .expect_err("nested functions cannot be rendered");
    assert_eq!(failure.into_diagnostic().code, "TYPE_MISMATCH");
    assert_eq!(
        value.to_json(usize::MAX),
        Err(crate::JsonError::UnsupportedType)
    );
    assert_eq!(
        value.to_tagged_json(usize::MAX),
        Err(crate::JsonError::UnsupportedType)
    );
}

// Integer projection must reject fractional values. A negative integer
// outside the i64 range cannot be used as a list position.
#[test]
fn index_projection_preserves_the_original_signed_input_domain() {
    use feelite_decnum::Uint256;

    let span = source_span("0");
    let integer = |v| numeric::integer_argument(span, "sublist", &v);
    let number = |words, exponent, negative| {
        Value::Number(Number::from_fixed(
            &mut crate::number::WideSlots::default(),
            Uint256(words),
            exponent,
            negative,
        ))
    };
    for (value, expected) in [
        (Value::Null, None),
        (number([0, 0, 0, 1], 0, true), None),
        (number([1 << 63, 0, 0, 0], 0, true), Some(i64::MIN)),
        (Value::new_number("-3.000").unwrap(), Some(-3)),
    ] {
        assert_eq!(
            integer(value)
                .map_err(FailureDiagnostic::into_diagnostic)
                .unwrap(),
            expected
        );
    }
    let fractional = integer(number([0, 0, 0, 1], -1, false))
        .map_err(FailureDiagnostic::into_diagnostic)
        .expect_err("2^192 / 10 is not an integer");
    assert_eq!(fractional.code, "SUBSET_UNSUPPORTED");
    assert!(matches!(
        crate::compile("sublist([1],null)").unwrap().evaluate(),
        Ok(crate::EvaluationOutcome::Value(Value::Null))
    ));
}

pub(super) fn source_span(source: &str) -> Span {
    Span {
        start: 0,
        end: source.len(),
        line: 1,
        column: 1,
    }
}
