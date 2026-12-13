// SPDX-License-Identifier: Apache-2.0
#[path = "support/evaluation_outcomes.rs"]
mod evaluation_outcomes;
#[path = "../../decnum/src/test_support/general_decimal.rs"]
mod general_decimal;
#[path = "support/rounded_slash.rs"]
mod rounded_slash;
use feelite::{EvaluationOutcome, Value};
use rounded_slash::compile_rounded as compile;

fn exact_number(source: &str) -> String {
    let outcome = compile(source).unwrap().evaluate().unwrap();
    let EvaluationOutcome::Value(Value::Number(number)) = outcome else {
        panic!("{source}: {outcome:?}");
    };
    number.to_decimal_text(4096).unwrap()
}

// Internal values are not public-range-checked until publication (except exp and power).
#[test]
fn rounding_operators_leave_intermediate_magnitude_to_final_publication() {
    let m = "9".repeat(38);
    for source in [
        format!("({m}/0.1)/10"),
        format!("divround({m},0.5)/2"),
        format!("decimal({m}*2,0)/2"),
        format!("floor({m}*2,0)/2"),
        format!("round up({m}*2,0)/2"),
        format!("sqrt({m}*{m}*4)/2"),
        format!("stddev([0,{m}*2,{m}*4])/2"),
    ] {
        assert_eq!(exact_number(&source), m, "{source}");
    }

    // By (sqrt(4m²+1)−2m)(sqrt(4m²+1)+2m) = 1, the exact
    // residual lies strictly between 0 and one quantum q = 10^-19.
    // The GENERAL root therefore has residual n*q for n ∈ {−1,0,1,2}.
    // DivRound by two maps those four ticks to {0,0,0,1} by half-even.
    let root = format!("sqrt(({m}*{m}*4)+1)");
    let source = format!("{{r:{root}, pair:[r-2*{m}, r/2-{m}]}}.pair");
    let value = compile(&source).unwrap().evaluate_value().unwrap();
    let text = String::from_utf8(value.to_json().unwrap()).unwrap();
    assert!(
        [
            "[-0.0000000000000000001,0]",
            "[0,0]",
            "[0.0000000000000000001,0]",
            "[0.0000000000000000002,0.0000000000000000001]",
        ]
        .contains(&text.as_str()),
        "{source}: {text}"
    );
    // The uncancelled half is m for the first three ticks. For the last
    // it is m + q, which exceeds the 38-significant-digit public limit.
    let halved = format!("{root}/2");
    match compile(&halved).unwrap().evaluate().unwrap() {
        EvaluationOutcome::NullWithError(d) if text.ends_with(",0.0000000000000000001]") => {
            assert_eq!(d.code, "NUMBER_OVERFLOW", "{halved}");
            assert_eq!(d.operation.as_ref(), "/", "{halved}");
        }
        EvaluationOutcome::Value(Value::Number(number)) if text.ends_with(",0]") => {
            assert_eq!(number.to_decimal_text(4096).unwrap(), m, "{halved}");
        }
        other => panic!("{halved} after {text}: {other:?}"),
    }
    let source = format!("sqrt(({m}*{m}*4)+1)");
    assert!(matches!(
        compile(&source).unwrap().evaluate().unwrap(),
        EvaluationOutcome::NullWithError(d) if d.code == "NUMBER_OVERFLOW" && d.operation.as_ref() == "sqrt"
    ));
}

// The exp and power operations enforce the public magnitude at operation time.
#[test]
fn intermediate_power_and_exp_keep_their_explicit_magnitude_exceptions() {
    for (source, operation) in [("10**38/10", "**"), ("exp(90)/10", "exp")] {
        assert!(matches!(
            compile(source).unwrap().evaluate().unwrap(),
            EvaluationOutcome::NullWithError(d)
                if d.code == "NUMBER_OVERFLOW" && d.operation.as_ref() == operation
        ));
    }
}

// Standard deviation can succeed or hit a resource limit. Its internal variance has no public magnitude cap.
#[test]
fn exact_stddev_internal_variance_preserves_value() {
    let maximum = (10u128.pow(38) - 1).to_string();
    let source = format!("stddev([0,{maximum}*2,{maximum}*4])/2");
    let program = compile(&source).unwrap();
    // For [0, 2m, 4m], sample variance is (4m^2 + 0 + 4m^2)/2;
    // the exact sample deviation is 2m, and the consumer divides by two.
    evaluation_outcomes::assert_value(&program, None, |value| {
        assert_eq!(
            value.as_number().unwrap().to_decimal_text(78).unwrap(),
            maximum
        );
    });
}

// Actual work may be denied; a large internal alignment alone is not storage overflow.
#[test]
fn stddev_matches_general_reference_after_wide_internal_alignment() {
    // Repeated exact squaring of 10^-20 yields 10^-20480: a one-word
    // stored coefficient, but more than 1024 words when 1 is aligned
    // at the same radix. No out-of-range intermediate is published.
    let mut source = format!("{{x0:0.{}1", "0".repeat(19));
    for i in 1..=10 {
        source.push_str(&format!(", x{i}:x{}*x{}", i - 1, i - 1));
    }
    source.push_str(", result:stddev([1,x10])}.result");
    let program = compile(&source).unwrap();
    let outcome = program.evaluate().unwrap();
    // The standard deviation of [1,t] is (1-t)/sqrt(2). At this
    // reference precision t=10^-20480 cannot affect its displayed prefix.
    let EvaluationOutcome::Value(Value::Number(result)) = outcome else {
        panic!("{outcome:?}");
    };
    general_decimal::assert_general(
        &result.to_decimal_text(78).unwrap(),
        "0.707106781186547524400844362104849039284835937688474036588339868995366",
        19,
        &source,
    );
}

#[test]
fn stddev_keeps_squared_exponents_wider_than_stored_number_exponents() {
    // x = 10^(-20*2^58) fits the internal i64 stored exponent, but its
    // square does not. Neither variance nor its square is published.
    let mut prefix = format!("{{x0:0.{}1", "0".repeat(19));
    for i in 1..=58 {
        prefix.push_str(&format!(", x{i}:x{}*x{}", i - 1, i - 1));
    }
    // Equal samples give exact zero. For [x,2x], the positive deviation
    // is x/sqrt(2), smaller than 10^-100 and therefore zero at reference precision.
    for scale in [0, 19, 38] {
        let env = feelite::Environment::from_declarations_with_automatic_rounding_scale([], scale)
            .unwrap();
        for second in ["x58", "2*x58"] {
            let source = format!("{prefix}, result:stddev([x58,{second}])}}.result");
            let outcome = env.compile(&source).unwrap().evaluate().unwrap();
            let EvaluationOutcome::Value(Value::Number(value)) = outcome else {
                panic!("{outcome:?}");
            };
            let actual = value.to_decimal_text(78).unwrap();
            if second == "x58" {
                assert_eq!(actual, "0");
            } else {
                assert!(!actual.starts_with('-'), "{source}: {actual}");
                general_decimal::assert_general(
                    &actual,
                    "0.000000000000000000000000000000000000000000000000",
                    scale as u32,
                    &source,
                );
            }
        }
    }
}

#[test]
fn stddev_recovers_exact_large_root_before_the_parent_operation() {
    let mut source = format!("{{x0:1{}", "0".repeat(20));
    for i in 1..=58 {
        source.push_str(&format!(", x{i}:x{}*x{}", i - 1, i - 1));
    }
    // [0,x,2x] has exact sample standard deviation x. The enclosing
    // division returns one; it is the only value published.
    source.push_str(", result:stddev([0,x58,2*x58])/x58}.result");
    assert_eq!(exact_number(&source), "1");
}

// Equivalent numeric cohorts must return the same value.
#[test]
fn mean_and_even_median_preserve_values_across_decimal_cohorts() {
    for name in ["mean", "median"] {
        for text in [
            "1".to_owned(),
            "1.0".to_owned(),
            format!("1.{}", "0".repeat(37)),
        ] {
            assert_eq!(exact_number(&format!("{name}([{text},3])")), "2");
        }
    }
}
