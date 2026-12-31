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
    number.to_decimal_text().unwrap()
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
        format!("sqrt({m}*{m}*0.01)*10"),
        format!("stddev([0,{m}*2,{m}*4])/2"),
    ] {
        assert_eq!(exact_number(&source), m, "{source}");
    }

    let a = format!("7{}", "0".repeat(36));
    let m = format!("{a}.1");
    let root = format!("sqrt(4*{a}*{a}+0.8*{a}+1)");
    let source = format!("{{r:{root}, pair:[r-2*{m}, r/2-{m}]}}.pair");
    let value = compile(&source).unwrap().evaluate_value().unwrap();
    let text = String::from_utf8(value.to_json(usize::MAX).unwrap()).unwrap();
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
            assert_eq!(number.to_decimal_text().unwrap(), m, "{halved}");
        }
        other => panic!("{halved} after {text}: {other:?}"),
    }
    let source = root;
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
            value.as_number().unwrap().to_decimal_text().unwrap(),
            maximum
        );
    });
}

// Actual work may be denied; a large internal alignment alone is not storage overflow.
#[test]
fn stddev_matches_general_reference_after_wide_internal_alignment() {
    let source = format!(
        "{{q:0.{}1,x:q*q,result:stddev([1,x])}}.result",
        "0".repeat(37)
    );
    let program = compile(&source).unwrap();
    let outcome = program.evaluate().unwrap();
    // The standard deviation of [1,t] is (1-t)/sqrt(2). At this
    // reference precision t=10^-76 cannot affect its displayed prefix.
    let EvaluationOutcome::Value(Value::Number(result)) = outcome else {
        panic!("{outcome:?}");
    };
    general_decimal::assert_general(
        &result.to_decimal_text().unwrap(),
        "0.707106781186547524400844362104849039284835937688474036588339868995366",
        19,
        &source,
    );
}

#[test]
fn stddev_keeps_squared_exponents_wider_than_stored_number_exponents() {
    let prefix = format!("{{q:0.{}1,x:q*q", "0".repeat(37));
    for scale in [0, 19, 38] {
        let env = feelite::Environment::from_declarations_with_automatic_rounding_scale([], scale)
            .unwrap();
        for second in ["x", "2*x"] {
            let source = format!("{prefix}, result:stddev([x,{second}])}}.result");
            let outcome = env.compile(&source).unwrap().evaluate().unwrap();
            let EvaluationOutcome::Value(Value::Number(value)) = outcome else {
                panic!("{outcome:?}");
            };
            let actual = value.to_decimal_text().unwrap();
            if second == "x" {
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
    let source = "{x:4*10**37*10**37*10, result:stddev([0,x,2*x])/x}.result";
    assert_eq!(exact_number(source), "1");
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
