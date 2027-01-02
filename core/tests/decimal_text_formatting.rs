// SPDX-License-Identifier: Apache-2.0
#[path = "support/plain_numeric_assert.rs"]
mod plain_numeric_assert;
use feelite::{EvaluationOutcome, Value, compile};

fn assert_decimal_text(value: &Value, expected: &str) {
    assert_eq!(
        value.as_number().unwrap().to_decimal_text().unwrap(),
        expected
    );
}

#[test]
fn decimal_text_preserves_sign_point_and_zero_padding() {
    for (source, expected) in [
        ("0", "0"),
        ("-12.3400", "-12.34"),
        ("0.00000123", "0.00000123"),
        ("0.000000123", "0.000000123"),
        ("floor(103.1,-1)", "100"),
        ("-0.00000000000123", "-0.00000000000123"),
        ("(2.00**100) + 1", ""),
    ] {
        let value = compile(source).unwrap().evaluate_value().unwrap();
        if expected.is_empty() {
            let expected = ((1_u128 << 100) + 1).to_string();
            assert_decimal_text(&value, &expected);
        } else {
            assert_decimal_text(&value, expected);
        }
    }
}

#[test]
fn decimal_text_renders_the_normalized_value() {
    let text = format!("0.5{}", "0".repeat(74));
    let value = plain_numeric_assert::number_from_arithmetic(&text);
    assert_decimal_text(&value, "0.5");
    let least = Value::new_number(&format!("-0.{}1", "0".repeat(37))).unwrap();
    assert_decimal_text(&least, &format!("-0.{}1", "0".repeat(37)));
}

// The host formatter, FEEL string conversion, and both JSON encoders use the same decimal spelling.
#[test]
fn public_decimal_emitters_use_plain_spelling() {
    for (source, expected) in [
        (
            "0.00000000000000000000000000000000000001",
            "0.00000000000000000000000000000000000001",
        ),
        ("-0.00000012300", "-0.000000123"),
        ("12500", "12500"),
        ("6.0000", "6"),
        ("-1000.0020300", "-1000.00203"),
        (
            "-0.99999999999999999999999999999999999999",
            "-0.99999999999999999999999999999999999999",
        ),
        (
            "99999999999999999999999999999999999999",
            "99999999999999999999999999999999999999",
        ),
        (
            "1234567890123456789.0000000000000000001",
            "1234567890123456789.0000000000000000001",
        ),
    ] {
        let value = compile(source).unwrap().evaluate_value().unwrap();
        assert_decimal_text(&value, expected);

        let program = compile(&format!("string({source})")).unwrap();
        assert_eq!(program.evaluate_value().unwrap().as_str(), Some(expected));

        let tagged = format!(r#"["feelite/v1",["number","{expected}"]]"#);
        for (tagged_output, bytes) in [(false, expected), (true, tagged.as_str())] {
            let output = if tagged_output {
                value.to_tagged_json(usize::MAX)
            } else {
                value.to_json(usize::MAX)
            };
            assert_eq!(
                output.unwrap(),
                bytes.as_bytes(),
                "{source}, tagged={tagged_output}"
            );
        }
    }
}

// Numeric domain overflow is independent of text formatting.
#[test]
fn string_number_preserves_numeric_domain_boundaries() {
    let subquantum = format!("0.{}1", "0".repeat(36));
    for (inner, expected) in [
        ("10**30 * 10**20".to_owned(), "NUMBER_OVERFLOW"),
        ("10**37 * 10".to_owned(), "NUMBER_OVERFLOW"),
        (
            format!("7 * {subquantum} * {subquantum} * 0.01"),
            "NUMBER_OVERFLOW",
        ),
        (format!("0.{}1 * 0.9", "0".repeat(37)), "NUMBER_OVERFLOW"),
        (format!("1 + 0.{}1", "0".repeat(37)), "NUMBER_OVERFLOW"),
        (format!("0.{}1 * 1.1", "0".repeat(37)), "NUMBER_OVERFLOW"),
    ] {
        let source = format!("string({inner})");
        let actual = compile(&source).unwrap().evaluate();
        assert!(
            matches!(&actual, Ok(EvaluationOutcome::NullWithError(d)) if d.code == expected && d.operation.as_ref() == "string"),
            "{source}: expected {expected}, got {actual:?}"
        );
    }
    let minimum = format!("0.{}1", "0".repeat(37));
    let above_minimum = format!("0.{}2", "0".repeat(37));
    let below_maximum = "9".repeat(38);
    for text in [minimum, above_minimum, below_maximum] {
        let program = compile(&format!("string({text})")).unwrap();
        assert_eq!(
            program.evaluate_value().unwrap().as_str(),
            Some(text.as_str())
        );
    }
}
