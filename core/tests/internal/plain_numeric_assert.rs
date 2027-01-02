// SPDX-License-Identifier: Apache-2.0
#![allow(dead_code)]

#[path = "../support/plain_numeric_assert.rs"]
mod common;

pub use common::*;
use feelite::{NumberFormatError, Value};

pub(crate) use crate::plain_decimal_expectations::raw_number;
use crate::plain_decimal_expectations::raw_numeric_text as observed_decimal;

fn canonical_decimal(text: &str) -> (bool, &str, &str) {
    let (negative, digits) = text.strip_prefix('-').map_or((false, text), |d| (true, d));
    let (whole, fraction) = digits.split_once('.').unwrap_or((digits, ""));
    let whole = whole.trim_start_matches('0');
    let fraction = fraction.trim_end_matches('0');
    (
        negative && !(whole.is_empty() && fraction.is_empty()),
        whole,
        fraction,
    )
}

pub fn equal_exact(value: &Value, expected_text: &str, label: &str) {
    let actual = observed_decimal(value.as_number().expect("numeric result"));
    assert_eq!(
        canonical_decimal(&actual),
        canonical_decimal(expected_text),
        "{label}"
    );
}

pub fn check(
    value: &Value,
    expected_text: &str,
    expected_display: Result<&str, NumberFormatError>,
    label: &str,
) {
    equal_exact(value, expected_text, label);
    let rendered = value.as_number().unwrap().to_decimal_text();
    assert_eq!(
        rendered.as_deref().map_err(|e| *e),
        expected_display,
        "{label}"
    );
}

// A public numeric payload must fit the public range without implicit rounding.
pub fn check_json(
    value: &Value,
    expected_text: &str,
    expected_display: Result<&str, NumberFormatError>,
    label: &str,
) {
    use feelite::JsonError;
    check(value, expected_text, expected_display, label);
    match expected_display {
        Ok(canonical) => {
            let standard = value.to_json(usize::MAX).unwrap();
            assert_eq!(standard, canonical.as_bytes(), "{label}");
            equal_exact(&Value::from_json(&standard).unwrap(), expected_text, label);

            let tagged = value.to_tagged_json(usize::MAX).unwrap();
            let envelope = format!(r#"["feelite/v1",["number","{canonical}"]]"#);
            assert_eq!(tagged, envelope.as_bytes(), "{label}");
            equal_exact(
                &Value::from_tagged_json(&tagged).unwrap(),
                expected_text,
                label,
            );
        }
        Err(_) => {
            let code = "NUMBER_OVERFLOW";
            for result in [value.to_json(usize::MAX), value.to_tagged_json(usize::MAX)] {
                assert!(
                    matches!(&result, Err(JsonError::InvalidNumber(d)) if d.code == code),
                    "{label}: {result:?}"
                );
            }
        }
    }
}

#[test]
fn independent_oracle_detects_wrong_arithmetic_and_numeric_equality() {
    fn evaluate(source: &str) -> Value {
        feelite::compile(source).unwrap().evaluate_value().unwrap()
    }
    equal_exact(&evaluate("1 + 2"), "3", "sum");
    assert_eq!(evaluate("1 = 2").as_bool(), Some(false));
    assert_eq!(evaluate("1.00 = 1").as_bool(), Some(true));
}

#[test]
fn independent_oracle_separates_raw_value_from_public_precision() {
    let padded = "12345678901234567890123456789012345678.0";
    check(
        &Value::Number(raw_number(padded)),
        padded,
        Ok("12345678901234567890123456789012345678"),
        "removable padding",
    );
    let overprecision = "12345678901234567890123456789012345678.1";
    check(
        &Value::Number(raw_number(overprecision)),
        overprecision,
        Err(NumberFormatError::Precision),
        "39 significant digits",
    );
    // 10^-39 is below the minimum magnitude; 1 + 10^-39 is in magnitude range but its
    // fractional part cannot be displayed.
    for (text, error) in [
        (
            format!("0.{}1", "0".repeat(38)),
            NumberFormatError::Overflow,
        ),
        (
            format!("1.{}1", "0".repeat(38)),
            NumberFormatError::FractionalPrecision,
        ),
    ] {
        check(
            &Value::Number(raw_number(&text)),
            &text,
            Err(error),
            "public range and precision boundaries",
        );
    }
}
