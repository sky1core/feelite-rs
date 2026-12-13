// SPDX-License-Identifier: Apache-2.0

use feelite::{Environment, EvaluationOutcome, Value};

fn with_repeated_square(squarings: usize, body: &str) -> String {
    let mut source = String::from("{a0:0.1");
    for i in 1..=squarings {
        let prior = i - 1;
        source.push_str(&format!(",a{i}:a{prior}*a{prior}"));
    }
    source.push_str(&format!(
        ",result:{}}}.result",
        body.replace("tiny", &format!("a{squarings}"))
    ));
    source
}

// Automatic scaling applies to the aligned result.
#[test]
fn moderately_wide_mean_and_median_preserve_rounding() {
    for operation in ["mean", "median"] {
        let expression = format!("{operation}([tiny,1])");
        let source = with_repeated_square(12, &expression);
        let program = feelite::compile(&source).unwrap();
        let value = program.evaluate().unwrap();
        assert!(
            matches!(value, EvaluationOutcome::Value(Value::Number(number))
            if number.to_decimal_text(41).unwrap() == "0.5"),
            "{source}"
        );
    }
}

#[test]
fn small_and_moderately_wide_numeric_lists_preserve_results() {
    for (source, expected) in [
        ("sum([1,2,3,4])", "10"),
        ("mean([1,2,3,4])", "2.5"),
        ("median([1,2,3,4])", "2.5"),
        ("stddev([1,2,3])", "1"),
    ] {
        let result = feelite::compile(source).unwrap().evaluate();
        assert!(
            matches!(result, Ok(EvaluationOutcome::Value(Value::Number(number)))
            if number.to_decimal_text(41).unwrap() == expected),
            "{source}"
        );
    }
    let source = with_repeated_square(12, "mean([tiny,1])");
    let value = feelite::compile(&source).unwrap().evaluate_value().unwrap();
    assert_eq!(
        value.as_number().unwrap().to_decimal_text(41).unwrap(),
        "0.5"
    );
    let source = with_repeated_square(12, "stddev([tiny,1])");
    assert!(matches!(
        feelite::compile(&source).unwrap().evaluate(),
        Ok(EvaluationOutcome::Value(Value::Number(_)))
    ));
}

#[test]
fn large_decimal_lists_preserve_aggregate_results() {
    for (operation, expected) in [
        ("sum", "50505050"),
        ("mean", "5050.505"),
        ("median", "5050.505"),
    ] {
        let source = format!("{operation}(for i in 1..10000 return i * 1.01)");
        let value = feelite::compile(&source).unwrap().evaluate_value().unwrap();
        assert_eq!(
            value.as_number().unwrap().to_decimal_text(41).unwrap(),
            expected,
            "{source}"
        );
    }
    let source = "stddev(for i in 1..25000 return i * 1.01)";
    assert!(matches!(
        feelite::compile(source).unwrap().evaluate(),
        Ok(EvaluationOutcome::Value(Value::Number(_)))
    ));
}

#[test]
fn sum_starts_with_an_actual_operand_including_after_exact_cancellation() {
    let env = Environment::from_declarations([]).unwrap();
    let extreme = format!("0.{}1", "0".repeat(37));
    for x in [
        "0",
        "1",
        "-1",
        "99999999999999999999999999999999999999",
        "-99999999999999999999999999999999999999",
        &extreme,
    ] {
        for source in [
            format!("{{x:{x}, result:sum([x])-x}}.result"),
            format!("{{x:{x}, result:sum([x,-x,x])-x}}.result"),
        ] {
            let outcome = env.compile(&source).unwrap().evaluate().unwrap();
            let EvaluationOutcome::Value(Value::Number(result)) = outcome else {
                panic!("{outcome:?}");
            };
            assert_eq!(result.to_decimal_text(78).unwrap(), "0", "{source}");
        }
    }
}

#[test]
fn mean_quantizes_at_the_internal_minimum_stored_exponent() {
    let env = Environment::from_declarations([]).unwrap();
    // The exact quotient is 5×10^(MIN−1), but mean applies the automatic
    // scale before packing it.
    let input = with_repeated_square(63, "mean([tiny,0])");
    let outcome = env.compile(&input).unwrap().evaluate().unwrap();
    let EvaluationOutcome::Value(Value::Number(result)) = outcome else {
        panic!("{outcome:?}");
    };
    assert_eq!(result.to_decimal_text(78).unwrap(), "0");
}

// After exact cancellation the surviving terms have the same exponent; the removed exponent gap
// is not aligned.
#[test]
fn mean_aligns_only_bands_that_survive_exact_cancellation() {
    let input = with_repeated_square(63, "mean([tiny,-tiny,1,1])");
    let result = feelite::compile(&input).unwrap().evaluate_value().unwrap();
    assert_eq!(
        result.as_number().unwrap().to_decimal_text(41).unwrap(),
        "0.5"
    );
}

#[test]
fn mean_at_the_public_minimum_quantum_rounds_once() {
    let env = Environment::from_declarations([]).unwrap();
    // At scale 19, half of one quantum rounds to even zero; one full quantum stays unchanged.
    let quantum = format!("0.{}1", "0".repeat(18));
    for (input, expected) in [
        (format!("mean([{quantum},0])"), "0"),
        (format!("mean([{quantum},{quantum}])"), quantum.as_str()),
    ] {
        let outcome = env.compile(&input).unwrap().evaluate().unwrap();
        let EvaluationOutcome::Value(Value::Number(result)) = outcome else {
            panic!("{outcome:?}");
        };
        assert_eq!(result.to_decimal_text(78).unwrap(), expected);
    }
}
