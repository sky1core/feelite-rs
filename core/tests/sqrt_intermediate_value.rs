// SPDX-License-Identifier: Apache-2.0
#[path = "../../decnum/src/test_support/general_decimal.rs"]
mod general_decimal;
use feelite::{Environment, EvaluationOutcome, Value, compile};

const SQUARE: &str = "1267650600228229401496703205376";
const ROOT: &str = "1125899906842624";

// More than 41 bytes or 38 written fractional places is invalid numeric
// input even when the excess digits are zeros.
#[test]
fn exact_sqrt_on_normalized_power_agrees_across_input_routes() {
    let full_square = format!("{SQUARE}.{}", "0".repeat(200));
    let expected = ROOT.to_owned();
    let tagged = format!(r#"["feelite/v1",["number","{full_square}"]]"#);
    let env = Environment::new(["x"]).unwrap();
    let program = env.compile("sqrt(x)").unwrap();
    let inline = compile("sqrt(2.00 ** 100)").unwrap();
    let prior = compile("{x: 2.00 ** 100, y: sqrt(x)}.y").unwrap();
    assert!(matches!(
        Value::from_json(full_square.as_bytes()),
        Err(feelite::JsonError::InvalidValue)
    ));
    assert!(matches!(
        Value::from_tagged_json(tagged.as_bytes()),
        Err(feelite::JsonError::InvalidValue)
    ));
    let produced = compile("2.00 ** 100").unwrap().evaluate_value().unwrap();
    let evaluate = |value| {
        let input = env.prepare_input([("x", value)]).unwrap();
        program.evaluate_prepared_value(&input).unwrap()
    };

    let mut failures = Vec::new();
    for (lane, actual) in [
        ("inline", inline.evaluate_value().unwrap()),
        ("prior-entry", prior.evaluate_value().unwrap()),
        ("prepared arithmetic number", evaluate(produced)),
    ] {
        let number = actual.as_number().unwrap();
        let observations = [
            number.to_decimal_text(256).unwrap(),
            String::from_utf8(actual.to_json().unwrap()).unwrap(),
            String::from_utf8(actual.to_tagged_json().unwrap()).unwrap(),
        ];
        let expected_tagged = format!(r#"["feelite/v1",["number","{expected}"]]"#);
        for (channel, (actual, expected)) in observations
            .iter()
            .zip([&expected, &expected, &expected_tagged])
            .enumerate()
        {
            if actual != expected {
                failures.push(format!(
                    "{lane} channel {channel}: {actual:?} != {expected:?}"
                ));
            }
        }
    }
    assert!(failures.is_empty(), "{}", failures.join("\n"));
}

// A negative radicand produces a semantic domain error in Strict mode.
#[test]
fn sqrt_preserves_rounding_zero_and_negative_behavior() {
    for (source, expected) in [
        ("sqrt(0.000)", "0"),
        ("sqrt(4.00)", "2"),
        ("sqrt(0.00000000000000000001*0.00000000000000000001)", "0"),
    ] {
        let value = compile(source).unwrap().evaluate_value().unwrap();
        let number = value.as_number().unwrap();
        assert_eq!(number.to_decimal_text(256).unwrap(), expected, "{source}");
    }
    let result = compile("sqrt(-(2.00 ** 100))").unwrap().evaluate().unwrap();
    let EvaluationOutcome::NullWithError(diagnostic) = result else {
        panic!("negative sqrt did not produce null + diagnostic: {result:?}");
    };
    assert_eq!(diagnostic.code, "INVALID_ARGUMENT");
    assert_eq!(diagnostic.operation.as_ref(), "sqrt");
}

#[test]
fn sqrt_intermediate_results_follow_general_accuracy() {
    // Decimal square roots of 2 and the exact integer 3^69, at precision 220.
    for (source, reference) in [
        (
            "sqrt(2.0)",
            "1.414213562373095048801688724209698078569671875376948073176679737990732",
        ),
        (
            "sqrt(3.00**69)",
            "28885726030880382.456342958249435535119419592196328228581663561713254777562251593069608",
        ),
    ] {
        let result = compile(source).unwrap().evaluate_value().unwrap();
        general_decimal::assert_general(
            &result.as_number().unwrap().to_decimal_text(256).unwrap(),
            reference,
            19,
            source,
        );
    }
}

// The scale-38 rounded root of 10^111 still exceeds 256 coefficient bits
// after removing trailing zeros.
#[test]
fn sqrt_rejects_inexact_coefficient_beyond_256_bits_before_its_consumer() {
    use feelite::{DivisionMode, Environment, EvaluationOutcome};

    let env = Environment::from_declarations_with_division([], DivisionMode::DivRound, 38).unwrap();
    // sqrt(10^(111+2*38)) bounds the ticks. The GENERAL candidates have
    // normalized widths 308–311 bits, all too wide to store.
    let root = "sqrt((10**37)*(10**37)*(10**37))";
    let expr = format!("divround({root}, (10**37)*(10**19))");
    let program = env.compile(&expr).unwrap();
    let outcome = program.evaluate().unwrap();
    let EvaluationOutcome::NullWithError(error) = outcome else {
        panic!("expected source sqrt to reject its overwide inexact result: {outcome:?}");
    };
    assert_eq!(error.code, "NUMBER_OVERFLOW");
    assert_eq!(error.operation.as_ref(), "sqrt");
    assert_eq!((error.span.start, error.span.end), (9, 9 + root.len()));
}
