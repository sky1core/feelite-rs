// SPDX-License-Identifier: Apache-2.0
use super::plain_numeric_assert;
#[path = "../support/rounded_slash.rs"]
mod rounded_slash;
use feelite::Value;
use rounded_slash::compile_rounded as compile;
// Scalar filter receivers and exponent notation are unsupported. Compilation also limits
// expression depth.
#[test]
fn refuses_out_of_slice_and_excess_nesting() {
    let feelite::ValueEvaluationError::Diagnostic(filtered) = compile("1// trivia\n[2]")
        .unwrap()
        .evaluate_value()
        .err()
        .unwrap()
    else {
        panic!("expected a semantic error")
    };
    assert_eq!(
        (
            filtered.code.as_ref(),
            filtered.operation.as_ref(),
            filtered.span.start,
            filtered.span.end
        ),
        ("SUBSET_UNSUPPORTED", "[", 0, 1)
    );
    let disallowed_numeric_suffix = "1e2\u{300}";
    assert!(matches!(
        compile(disallowed_numeric_suffix),
        Err(e) if e.code == "SYNTAX_ERROR"
    ));
    let unary = format!("{}1", "-".repeat(160));
    let sum = (0..160).map(|_| "1").collect::<Vec<_>>().join("+");
    for source in [unary, sum] {
        assert!(matches!(compile(&source), Err(e) if e.code == "COMPILE_LIMIT"));
    }
}

#[test]
fn reports_intermediate_overflow_before_a_third_fraction_can_be_published() {
    let fraction = ".99999999999999999999999999999999999999";
    let square = format!("{fraction}*{fraction}");
    let admits_internal_square = format!("div(({square}),({square}))");
    let actual = compile(&admits_internal_square)
        .unwrap()
        .evaluate_value()
        .unwrap();
    plain_numeric_assert::equal_exact(&actual, "1", &admits_internal_square);
    let cube = format!("{square}*{fraction}");
    let result = compile(&cube).unwrap().evaluate_value();
    assert!(
        matches!(result, Err(feelite::ValueEvaluationError::Diagnostic(e)) if e.code == "NUMBER_OVERFLOW" && e.operation.as_ref() == "*")
    );
}

#[test]
fn negative_scale_oversized_denominator_rounds_without_coefficient_overflow() {
    let a = format!("{}.{}", "9".repeat(10), "9".repeat(28));
    let b = format!("{}.{}", "9".repeat(8), "9".repeat(30));
    let divisor = format!("12{}3", "0".repeat(35));
    let source = format!("({a} * {b}) / {divisor}");
    let Value::Number(result) = compile(&source).unwrap().evaluate_value().unwrap() else {
        panic!("expected a numeric result");
    };
    assert_eq!(result.to_decimal_text().unwrap(), "0.0000000000000000001");
}
