// SPDX-License-Identifier: Apache-2.0
use super::plain_numeric_assert;
#[path = "../support/evaluation_outcomes.rs"]
mod evaluation_outcomes;
#[path = "../support/rounded_slash.rs"]
mod rounded_slash;
use feelite::{Environment, EvaluationOutcome, Value};
use rounded_slash::compile_rounded as compile;

const BIND_WIDE: &str = "{t:0.00000000000000000000000000000000000001, q:1/(3*t*t), r:";

fn number(value: &Value) -> String {
    value.as_number().unwrap().to_decimal_text().unwrap()
}

// Check the normalized rounded coefficient at its producer; a failed intermediate cannot reach
// a scalar or aggregate consumer.
#[test]
fn oversized_rounded_quotient_is_rejected_before_any_consumer() {
    for expr in [
        "abs(q)>0",
        "min([q,q])>0",
        "max([q,q])>0",
        "-q<0",
        "(q+0)>0",
        "sum([q])>0",
        "product([q])>0",
        "median([q,q,q])>0",
        "min([q,1])",
    ] {
        let source = format!("{BIND_WIDE}{expr}}}.r");
        let program = compile(&source).unwrap();
        let EvaluationOutcome::NullWithError(d) = program.evaluate().unwrap() else {
            panic!("{expr}: expected coefficient overflow before the consumer");
        };
        assert_eq!(d.code, "NUMBER_OVERFLOW", "{expr}");
        assert_eq!(d.operation.as_ref(), "/", "{expr}");
        assert_eq!(d.cause.as_ref(), "DMN-1.6/numeric-semantics", "{expr}");
        assert_eq!(&source[d.span.start..d.span.end], "1/(3*t*t)", "{expr}");
        assert!(
            matches!(program.evaluate_value(), Err(feelite::ValueEvaluationError::Diagnostic(observed)) if observed == d),
            "{expr}"
        );
    }
    let selected = compile("min([2/3,1])").unwrap();
    assert_eq!(
        number(&selected.evaluate_value().unwrap()),
        "0.6666666666666666667"
    );
}

// Exact multiplication keeps all internal digits and final unsupported precision is a semantic range error.
#[test]
fn exact_multiply_preserves_the_raw_value_without_implicitly_rounding_at_publication() {
    use feelite_decnum::fixed_exact::{FixedExactDecimal, FixedExactOperation, exact_arithmetic};
    let multiply = |a: FixedExactDecimal, b: FixedExactDecimal| {
        exact_arithmetic(
            FixedExactOperation::Multiply,
            a.as_operand(),
            b.as_operand(),
        )
        .unwrap()
        .into_fixed()
    };
    let raw_expected =
        "0.1975308641975308642370370370370370370400000000000000000000987654320987654321";
    let raw_factor = plain_numeric_assert::raw_number("0.6666666666666666667");
    let input = feelite::Number::exact_operand;
    let right = input(&raw_factor);
    let mut product = multiply(right, right);
    for _ in 0..2 {
        product = multiply(product, right);
    }
    let product = multiply(product, input(&plain_numeric_assert::raw_number("1")));
    let product = Value::Number(feelite::Number::from_fixed(
        &mut crate::number::WideSlots::default(),
        product.coefficient,
        product.exponent,
        product.negative,
    ));
    plain_numeric_assert::check(
        &product,
        raw_expected,
        Err(feelite::NumberFormatError::FractionalPrecision),
        "internal product",
    );

    let source = "((2/3)*(2/3)*(2/3)*(2/3))*1.00";
    let feelite::ValueEvaluationError::Diagnostic(error) =
        compile(source).unwrap().evaluate_value().unwrap_err()
    else {
        panic!("expected a semantic error")
    };
    assert_eq!(
        (error.code.as_ref(), error.operation.as_ref()),
        ("NUMBER_OVERFLOW", "*")
    );
}

// Emitted number text has one canonical representation.
#[test]
fn exported_json_matches_canonical_bytes_and_round_trips() {
    for (source, base, power) in [
        ("1+(3.00**31)", 3_u128, 31),
        ("1+(2.00**40)", 2, 40),
        ("1+(10.000000000**29)", 10, 29),
    ] {
        let value = compile(source).unwrap().evaluate_value().unwrap();
        let expected = (base.pow(power) + 1).to_string();
        let expected_tagged = format!(r#"["feelite/v1",["number","{expected}"]]"#);
        let plain = value.to_json(usize::MAX).unwrap();
        let tagged = value.to_tagged_json(usize::MAX).unwrap();
        assert_eq!(plain, expected.as_bytes(), "{source}: standard");
        assert_eq!(tagged, expected_tagged.as_bytes(), "{source}: tagged");
        plain_numeric_assert::equal_exact(&Value::from_json(&plain).unwrap(), &expected, source);
        plain_numeric_assert::equal_exact(
            &Value::from_tagged_json(&tagged).unwrap(),
            &expected,
            source,
        );
    }
}

// The fixed 41-byte input ceiling rejects even zero padding.
#[test]
fn json_numeric_input_rejects_over_41_bytes_even_when_padding_is_zero() {
    for (base, power, trailing) in [(3_u128, 31, 62), (2, 40, 80), (10, 29, 261)] {
        let expected = (base.pow(power) + 1).to_string();
        let overlong = format!("{expected}.{}", "0".repeat(trailing));
        assert!(overlong.len() > 41);
        assert!(matches!(
            Value::from_json(overlong.as_bytes()),
            Err(feelite::JsonError::InvalidValue)
        ));
        let full_tagged = format!(r#"["feelite/v1",["number","{overlong}"]]"#);
        assert!(matches!(
            Value::from_tagged_json(full_tagged.as_bytes()),
            Err(feelite::JsonError::InvalidValue)
        ));
    }
}

// Width is the normalized logical coefficient; 2^256 itself cannot be stored.
#[test]
fn exact_division_and_modulo_check_the_coefficient_not_its_cohort() {
    let digits76 = "9".repeat(76);
    const MAX_256: &str =
        "115792089237316195423570985008687907853269984665640564039457584007913129639935";
    const ABOVE_256: &str =
        "115792089237316195423570985008687907853269984665640564039457584007913129639937";
    let env = Environment::new(["x"]).unwrap();
    for zeros in [0, 74, 111] {
        let suffix = "0".repeat(zeros);
        let over = format!("0.{ABOVE_256}{suffix}");
        let over_tagged = format!(r#"["feelite/v1",["number","{over}"]]"#);
        for result in [
            Value::from_json(over.as_bytes()),
            Value::from_tagged_json(over_tagged.as_bytes()),
        ] {
            assert!(
                matches!(result, Err(feelite::JsonError::InvalidValue)),
                "{over}"
            );
        }
        for digits in ["5", digits76.as_str(), MAX_256] {
            let plain = format!("0.{digits}{suffix}");
            let quotient = format!("0.{digits}");
            if digits == MAX_256 {
                let raw = plain_numeric_assert::raw_number(&quotient);
                let one = plain_numeric_assert::raw_number("1");
                plain_numeric_assert::check_json(
                    &raw_exact_quotient(&raw, &one),
                    &quotient,
                    Err(feelite::NumberFormatError::FractionalPrecision),
                    "256-bit quotient by one",
                );
                assert!(Value::new_number(&quotient).is_err());

                let expression = plain_numeric_assert::exact_expression(&plain);
                let feelite::ValueEvaluationError::Diagnostic(error) =
                    compile(&expression).unwrap().evaluate_value().unwrap_err()
                else {
                    panic!("expected a semantic error")
                };
                assert_eq!(error.code, "NUMBER_OVERFLOW");
                continue;
            }
            if digits == digits76 {
                let input = plain_numeric_assert::exact_expression(&plain);
                for (op, source) in [
                    ("div", format!("div(({input}),0.2)")),
                    ("modulo", format!("modulo(-({input}),3)")),
                ] {
                    let p = compile(&source).unwrap();
                    let EvaluationOutcome::NullWithError(d) = p.evaluate().unwrap() else {
                        panic!("{source}/{zeros}: normalized result exceeds 76 digits");
                    };
                    assert_eq!(d.code, "NUMBER_OVERFLOW");
                    assert_eq!(d.operation.as_ref(), op);
                }
                for (expression, expected) in [
                    (format!("div(({input}),({input}))"), "1"),
                    (format!("modulo(({input}),({input}))"), "0"),
                ] {
                    let actual = compile(&expression).unwrap().evaluate_value().unwrap();
                    plain_numeric_assert::equal_exact(&actual, expected, &expression);
                }
                continue;
            }
            let x = plain_numeric_assert::number_from_arithmetic(&plain);
            let input = env.prepare_input([("x", x)]).unwrap();
            for (expression, expected) in [
                ("div(x,1)", quotient.as_str()),
                ("div(x,x)", "1"),
                ("modulo(x,1)", quotient.as_str()),
                ("modulo(div(x,1),1)", quotient.as_str()),
                ("modulo(x,x)", "0"),
            ] {
                for source in [expression.to_owned(), format!("{{r:{expression}}}.r")] {
                    let result = env
                        .compile(&source)
                        .unwrap()
                        .evaluate_prepared(&input)
                        .unwrap();
                    let EvaluationOutcome::Value(result) = result else {
                        panic!("{source}/{zeros}: {result:?}")
                    };
                    plain_numeric_assert::check_json(
                        &result,
                        expected,
                        Ok(expected),
                        &format!("{source}/{zeros}"),
                    );
                }
            }
        }
    }

    const TEN_38: &str = "10**37*10";
    for y in [
        "1".into(),
        "1.0".into(),
        format!("({0} * {0})", format_args!("1.{}", "0".repeat(37))),
        format!("({0} * {0} * {0})", format_args!("1.{}", "0".repeat(37))),
    ] {
        let inline = format!("modulo(({TEN_38}-1)*({TEN_38}+1),{y})");
        let nested = format!("{{a:{TEN_38},x:(a-1)*(a+1),r:modulo(x,{y})}}.r");
        for expr in [inline, nested] {
            assert_eq!(
                number(&compile(&expr).unwrap().evaluate_value().unwrap()),
                "0",
                "{expr}"
            );
        }
    }
    let expr = format!("{{a:{TEN_38},x:a*a,r:modulo(x,1)}}.r");
    assert_eq!(
        match compile(&expr).unwrap().evaluate_value() {
            Err(feelite::ValueEvaluationError::Diagnostic(d)) => d.code,
            other => panic!("expected a semantic error, got {other:?}"),
        },
        "NUMBER_OVERFLOW"
    );
}

#[test]
fn div_returns_the_exact_quotient_without_rounding() {
    for (source, expected) in [
        ("div(0.500,1)", "0.5"),
        ("div(0.500,1.00)", "0.5"),
        ("div(0.500,4.00)", "0.125"),
        ("div(1,8.00)", "0.125"),
        ("div(120.00,0.03)", "4000"),
        ("div(0.000,1)", "0"),
    ] {
        assert_eq!(
            number(&compile(source).unwrap().evaluate_value().unwrap()),
            expected,
            "{source}"
        );
    }

    let digits = "115792089237316195423570985008687907853269984665640564039457584007913129639935";
    let (integer, fraction) = digits.split_at(digits.len() - 44);
    let text = format!("{integer}.{fraction}");
    let x = plain_numeric_assert::raw_number(&text);
    let result = raw_exact_quotient(&x, &plain_numeric_assert::raw_number("1.00"));
    plain_numeric_assert::check_json(
        &result,
        &text,
        Err(feelite::NumberFormatError::FractionalPrecision),
        "256-bit kernel division by one",
    );
    assert!(
        Value::new_number(&text).is_err(),
        "the kernel value is outside the public number domain"
    );
}

#[test]
fn exact_division_preserves_values_with_padded_operands() {
    let env = Environment::new(["x"]).unwrap();
    let program = env.compile("div(x,1)").unwrap();
    for zeros in [74, 111] {
        let padded = format!("0.5{}", "0".repeat(zeros));
        let x = plain_numeric_assert::number_from_arithmetic(&padded);
        let input = env.prepare_input([("x", x)]).unwrap();
        evaluation_outcomes::assert_value(&program, Some(&input), |actual| {
            assert_eq!(number(actual), "0.5");
        });
    }
}

fn raw_exact_quotient(left: &feelite::Number, right: &feelite::Number) -> Value {
    use feelite_decnum::fixed_division::{CompactDivisionKind, divide_fixed};
    let result = divide_fixed(
        left.exact_operand_ref(),
        right.exact_operand_ref(),
        CompactDivisionKind::Exact,
    )
    .unwrap()
    .into_fixed();
    Value::Number(feelite::Number::from_fixed(
        &mut crate::number::WideSlots::default(),
        result.coefficient,
        result.exponent,
        result.negative,
    ))
}
