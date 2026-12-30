// SPDX-License-Identifier: Apache-2.0
use super::plain_numeric_assert;
use feelite::{JsonError, Number, Value};

const MAX: &str = "11.5792089237316195423570985008687907853269984665640564039457584007913129639935";
const ABOVE: &str =
    "11.5792089237316195423570985008687907853269984665640564039457584007913129639936";

#[test]
fn full_256_bit_coefficient_is_a_raw_value_not_public_decimal_text() {
    for negative in [false, true] {
        let number = Number::from_fixed(
            &mut crate::number::WideSlots::default(),
            feelite_decnum::Uint256([u64::MAX; 4]),
            -76,
            negative,
        );
        assert_eq!(number.exact_operand().coefficient_bit_len(), 256);
        let value = Value::Number(number);
        let expected = if negative {
            format!("-{MAX}")
        } else {
            MAX.to_string()
        };
        plain_numeric_assert::check(
            &value,
            &expected,
            Err(feelite::NumberFormatError::FractionalPrecision),
            "256-bit raw coefficient",
        );
    }
}

// The public decimal domain applies to JSON numbers and other external input forms.
#[test]
fn json_rejects_numbers_outside_the_public_domain() {
    for text in [MAX.to_owned(), ABOVE.to_owned(), format!("-{ABOVE}")] {
        let tagged = format!(r#"["feelite/v1",["number","{text}"]]"#);
        for actual in [
            Value::from_json(text.as_bytes()),
            Value::from_tagged_json(tagged.as_bytes()),
        ] {
            assert!(
                matches!(actual, Err(JsonError::InvalidValue)),
                "{text}: {actual:?}"
            );
        }
    }
}
