// SPDX-License-Identifier: Apache-2.0

use feelite::{
    EvaluationContext, EvaluationOptions, EvaluationOutcome, EvaluationStop, RuntimeFailure, Value,
    compile,
};
use std::collections::BTreeMap;

fn integer(value: &Value) -> i64 {
    value
        .as_number()
        .unwrap()
        .to_decimal_text(128)
        .unwrap()
        .parse()
        .unwrap()
}

fn source(values: &[i64]) -> String {
    format!(
        "[{}]",
        values
            .iter()
            .map(i64::to_string)
            .collect::<Vec<_>>()
            .join(",")
    )
}

#[test]
fn median_and_mode_follow_mathematical_rank_and_frequency() {
    for length in 1..=65 {
        let values: Vec<i64> = (0..length)
            .map(|i| ((i * 7 + length * 3) % 19) as i64 - 9)
            .collect();
        let list = source(&values);
        let mut ranked = values.clone();
        ranked.sort();
        let twice_median = if length % 2 == 1 {
            2 * ranked[length / 2]
        } else {
            ranked[length / 2 - 1] + ranked[length / 2]
        };
        let actual = compile(&format!("median({list}) * 2"))
            .unwrap()
            .evaluate_value()
            .unwrap();
        assert_eq!(integer(&actual), twice_median, "length {length}");

        let mut frequencies = BTreeMap::<i64, usize>::new();
        for value in values {
            *frequencies.entry(value).or_default() += 1;
        }
        let maximum = frequencies.values().copied().max().unwrap();
        let expected: Vec<_> = frequencies
            .into_iter()
            .filter_map(|(value, count)| (count == maximum).then_some(value))
            .collect();
        let actual = compile(&format!("mode({list})"))
            .unwrap()
            .evaluate_value()
            .unwrap();
        let actual: Vec<_> = actual.as_list().unwrap().iter().map(integer).collect();
        assert_eq!(actual, expected, "length {length}");
    }
}

#[test]
fn equal_numeric_representations_have_equal_numeric_results() {
    for (expression, expected) in [
        ("string(mode([1.00,1,1.0])[1])", "1"),
        ("string(mode([1,1.00,1.0])[1])", "1"),
        ("string(median([1.00,1,1.0]))", "1"),
        ("string(median([1,1.00,1.0]))", "1"),
    ] {
        let actual = compile(expression).unwrap().evaluate_value().unwrap();
        let Value::String(actual) = actual else {
            panic!("expected string: {expression}")
        };
        assert_eq!(actual.as_ref(), expected, "{expression}");
    }

    // DMN Table 76 specifies all values with the greatest frequency, in ascending order.
    // Equivalent decimal spellings render alike.
    for (source, expected) in [
        ("mode([2,1,0])", "[0,1,2]"),
        ("mode([2.0,1,2.00,0])", "[2]"),
        ("mode([2.00,1,2.0,0])", "[2]"),
        ("mode([2.0,1,2.00,1.00,0])", "[1,2]"),
    ] {
        let value = compile(source).unwrap().evaluate_value().unwrap();
        assert_eq!(value.to_json().unwrap(), expected.as_bytes(), "{source}");
    }

    // Equal numbers keep input order, so the result is the first one. Debug shows the exponent.
    let debug = |source: &str| {
        let value = compile(source).unwrap().evaluate_value().unwrap();
        format!("{value:?}")
    };
    assert_ne!(debug("2.0"), debug("2"));
    // Mode preserves the representation of the first member of each equal group.
    for (source, first) in [
        ("mode([2.0,2,1])[1]", "2.0"),
        ("mode([2,2.0,1])[1]", "2"),
        ("mode([3.0,3.00,2.0,2.00,1])[1]", "2.0"),
        ("mode([3.0,3.00,2.0,2.00,1])[2]", "3.0"),
        ("mode([1.00,-1.0,-1,1,1,-1,5,6,7,8,9,10,11,12])[1]", "-1.0"),
        ("mode([1.00,-1.0,-1,1,1,-1,5,6,7,8,9,10,11,12])[2]", "1.00"),
    ] {
        assert_eq!(debug(source), debug(first), "{source}");
    }
}

#[test]
fn string_extrema_ties_keep_the_first_item_in_input_order() {
    for (list, expected) in [
        (r#"["a", "a\u0000", "a\u0000\u0000"]"#, "a"),
        (r#"["a\u0000\u0000", "a\u0000", "a"]"#, "a\0\0"),
        (r#"["a\u0000", "a", "a\u0000\u0000"]"#, "a\0"),
    ] {
        for name in ["min", "max"] {
            let expression = format!("{name}({list})");
            let value = compile(&expression).unwrap().evaluate_value().unwrap();
            let Value::String(actual) = value else {
                panic!("expected string: {expression}")
            };
            assert_eq!(actual.as_ref(), expected, "{expression}");
        }
    }
}

#[test]
fn cancellation_prevents_a_value_and_does_not_change_the_program() {
    let program = compile("mode([3,2,1,3,2,1])").unwrap();
    let (context, cancel) = EvaluationContext::cancellable();
    cancel.cancel();
    assert!(matches!(
        program.evaluate_with_options(None, &context, EvaluationOptions::default()),
        Err(RuntimeFailure::Stopped(EvaluationStop::Cancelled)),
    ));
    let EvaluationOutcome::Value(value) = program.evaluate().unwrap() else {
        panic!("expected value")
    };
    let result: Vec<_> = value.as_list().unwrap().iter().map(integer).collect();
    assert_eq!(result, vec![1, 2, 3]);
}
