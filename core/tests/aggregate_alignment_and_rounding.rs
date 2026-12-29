// SPDX-License-Identifier: Apache-2.0

use feelite::{Environment, EvaluationOutcome, Value};

fn with_minimum(body: &str) -> String {
    let q = format!("0.{}1", "0".repeat(37));
    format!("{{q:{q},tiny:q*q,result:{body}}}.result")
}

// Automatic scaling applies to the aligned result.
#[test]
fn moderately_wide_mean_and_median_preserve_rounding() {
    for operation in ["mean", "median"] {
        let expression = format!("{operation}([tiny,1])");
        let source = with_minimum(&expression);
        let program = feelite::compile(&source).unwrap();
        let value = program.evaluate().unwrap();
        assert!(
            matches!(value, EvaluationOutcome::Value(Value::Number(number))
            if number.to_decimal_text().unwrap() == "0.5"),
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
            if number.to_decimal_text().unwrap() == expected),
            "{source}"
        );
    }
    let source = with_minimum("mean([tiny,1])");
    let value = feelite::compile(&source).unwrap().evaluate_value().unwrap();
    assert_eq!(value.as_number().unwrap().to_decimal_text().unwrap(), "0.5");
    let source = with_minimum("stddev([tiny,1])");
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
            value.as_number().unwrap().to_decimal_text().unwrap(),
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
            assert_eq!(result.to_decimal_text().unwrap(), "0", "{source}");
        }
    }
}

#[test]
fn mean_quantizes_at_the_internal_minimum_stored_exponent() {
    let env = Environment::from_declarations([]).unwrap();
    // The exact quotient is 5×10^(MIN−1), but mean applies the automatic
    // scale before packing it.
    let input = with_minimum("mean([tiny,0])");
    let outcome = env.compile(&input).unwrap().evaluate().unwrap();
    let EvaluationOutcome::Value(Value::Number(result)) = outcome else {
        panic!("{outcome:?}");
    };
    assert_eq!(result.to_decimal_text().unwrap(), "0");
}

// After exact cancellation the surviving terms have the same exponent; the removed exponent gap
// is not aligned.
#[test]
fn mean_aligns_only_bands_that_survive_exact_cancellation() {
    let input = with_minimum("mean([tiny,-tiny,1,1])");
    let result = feelite::compile(&input).unwrap().evaluate_value().unwrap();
    assert_eq!(
        result.as_number().unwrap().to_decimal_text().unwrap(),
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
        assert_eq!(result.to_decimal_text().unwrap(), expected);
    }
}

#[test]
fn median_preserves_exact_order_and_the_middle_input_representation() {
    let env = Environment::from_declarations([]).unwrap();
    for (source, middle, expected) in [
        ("median([5,1,1.0,1.00,-3])", "1.0", "1"),
        ("median([1,0,-0.00,0.0,-1])", "-0.00", "0"),
        ("median([2.25,-3.0,0.125])", "0.125", "0.125"),
    ] {
        let result = env.compile(source).unwrap().evaluate_value().unwrap();
        let input = env.compile(middle).unwrap().evaluate_value().unwrap();
        let number = result.as_number().unwrap();
        assert_eq!(number.to_decimal_text().unwrap(), expected, "{source}");
        assert_eq!(
            format!("{number:?}"),
            format!("{:?}", input.as_number().unwrap()),
            "{source}"
        );
    }
    let result = env
        .compile("median([-7.25,-1.25,0.5,4])")
        .unwrap()
        .evaluate_value()
        .unwrap();
    assert_eq!(
        result.as_number().unwrap().to_decimal_text().unwrap(),
        "-0.375"
    );
}

#[test]
fn even_median_rounds_at_signed_sum_boundaries() {
    let env = Environment::from_declarations_with_automatic_rounding_scale([], 0).unwrap();
    for bit in [62, 126] {
        let half = 1i128 << bit;
        for (a, b, expected) in [(half - 1, half, half), (-half, -half, -half)] {
            let source = format!("median([{a},{b}])");
            let value = env.compile(&source).unwrap().evaluate_value().unwrap();
            assert_eq!(
                value.as_number().unwrap().to_decimal_text().unwrap(),
                expected.to_string(),
                "{source}"
            );
        }
    }
}

#[test]
fn median_orders_values_with_coefficients_wider_than_128_bits() {
    for (list, expected) in [("[1,wide,3]", "3"), ("[wide,1,5,3]", "4")] {
        let source = format!(
            "{{wide:100000000000000000001 * 100000000000000000001,result:median({list})}}.result"
        );
        let value = feelite::compile(&source).unwrap().evaluate_value().unwrap();
        assert_eq!(
            value.as_number().unwrap().to_decimal_text().unwrap(),
            expected,
            "{source}"
        );
    }
}

#[test]
fn wide_median_preserves_input_order_for_equal_values_across_large_exponent_gaps() {
    let power = format!("1{}", "0".repeat(37));
    let tiny = format!("0.{}1", "0".repeat(37));
    let tied = "1,1.0,1.00,".repeat(5) + "1,1.0";
    let source = format!("median([{power} * {power},{tiny},{tied}])");
    let result = feelite::compile(&source).unwrap().evaluate_value().unwrap();
    let expected = Value::new_number("1.00").unwrap();
    assert_eq!(
        format!("{:?}", result.as_number().unwrap()),
        format!("{:?}", expected.as_number().unwrap())
    );
}
