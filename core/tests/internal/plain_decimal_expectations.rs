// SPDX-License-Identifier: Apache-2.0
use crate::NumberFormatError;

pub(super) fn coefficient_words(digits: impl IntoIterator<Item = u8>) -> [u64; 4] {
    let mut words = [0u64; 4];
    for digit in digits {
        assert!(digit.is_ascii_digit());
        let mut carry = u128::from(digit - b'0');
        for word in &mut words {
            let value = u128::from(*word) * 10 + carry;
            *word = value as u64;
            carry = value >> 64;
        }
        assert_eq!(carry, 0, "test coefficient exceeds 256 bits");
    }
    words
}

pub(super) fn raw_number(text: &str) -> crate::Number {
    let (negative, unsigned) = text.strip_prefix('-').map_or((false, text), |s| (true, s));
    let (whole, fraction) = unsigned.split_once('.').unwrap_or((unsigned, ""));
    let words = coefficient_words(whole.bytes().chain(fraction.bytes()));
    crate::Number::from_fixed(
        &mut crate::number::WideSlots::default(),
        feelite_decnum::Uint256(words),
        -i64::try_from(fraction.len()).unwrap(),
        negative,
    )
}

pub(super) fn internal_decimal(text: &str) -> crate::Value {
    crate::Value::Number(raw_number(text))
}

// Decode little-endian coefficient words with base-10 arithmetic, without
// invoking the evaluator, numeric comparison, or any product formatter.
pub(super) fn raw_numeric_text(number: &crate::Number) -> String {
    let number = number.exact_operand();
    let mut digits = vec![0u8];
    let words = number.coefficient.0;
    for &word in words.iter().rev() {
        for bit in (0..64).rev() {
            let mut carry = ((word >> bit) & 1) as u8;
            for digit in &mut digits {
                let value = *digit * 2 + carry;
                *digit = value % 10;
                carry = value / 10;
            }
            if carry != 0 {
                digits.push(carry);
            }
        }
    }
    if digits == [0] {
        return String::from("0");
    }

    let exponent = number.exponent();
    let mut text = String::new();
    if number.negative() {
        text.push('-');
    }
    if exponent < 0 && exponent.unsigned_abs() >= digits.len() as u64 {
        text.push_str("0.");
        for _ in digits.len() as u64..exponent.unsigned_abs() {
            text.push('0');
        }
    }
    for (i, digit) in digits.into_iter().enumerate().rev() {
        if exponent < 0 && i as u64 + 1 == exponent.unsigned_abs() && !text.contains('.') {
            text.push('.');
        }
        text.push(char::from(b'0' + digit));
    }
    for _ in 0..exponent {
        text.push('0');
    }
    text
}

// Public output cannot serialize a nonzero out-of-range value, even if byte room is sufficient.
#[test]
fn numeric_text_exports_report_domain_errors_before_formatting() {
    use crate::{JsonError, Number, Value};

    for (coefficient, exponent, error, code) in [
        (1, 38, NumberFormatError::Overflow, "NUMBER_OVERFLOW"),
        (1, -39, NumberFormatError::Overflow, "NUMBER_OVERFLOW"),
        (
            11,
            -39,
            NumberFormatError::FractionalPrecision,
            "NUMBER_OVERFLOW",
        ),
    ] {
        let n = Number::from_fixed(
            &mut crate::number::WideSlots::default(),
            feelite_decnum::Uint256([coefficient, 0, 0, 0]),
            exponent,
            false,
        );
        assert_eq!(n.to_decimal_text(), Err(error));
        let value = Value::Number(n);
        for result in [value.to_json(usize::MAX), value.to_tagged_json(usize::MAX)] {
            assert!(
                matches!(&result, Err(JsonError::InvalidNumber(d)) if d.code == code),
                "{result:?}"
            );
        }
    }
    let value = internal_decimal("1.23456789012345678901234567890123456789");
    assert_eq!(
        value.as_number().unwrap().to_decimal_text(),
        Err(NumberFormatError::Precision)
    );
    for result in [value.to_json(usize::MAX), value.to_tagged_json(usize::MAX)] {
        assert!(
            matches!(&result, Err(JsonError::InvalidNumber(d)) if d.code == "NUMBER_OVERFLOW"),
            "{result:?}"
        );
    }
}

#[test]
fn nonzero_decimal_bytes_cover_every_public_layout_and_storage_padding() {
    use crate::Number;
    use feelite_decnum::Uint256;

    let prefix = "1012345678901234567890123456789012345";
    for width in 1..=38 {
        let digits = format!("{}1", &prefix[..width - 1]);
        let coefficient = digits.parse::<u128>().unwrap();
        for padding in 0..=78 - width {
            let words = Uint256(coefficient_words(
                digits.bytes().chain(std::iter::repeat_n(b'0', padding)),
            ));
            for exponent in -38i64..=38 - width as i64 {
                let power = 10u128.pow(exponent.unsigned_abs() as u32);
                let magnitude = if exponent >= 0 {
                    (coefficient * power).to_string()
                } else {
                    let places = (-exponent) as usize;
                    format!("{}.{:0places$}", coefficient / power, coefficient % power)
                };
                for negative in [false, true] {
                    let number = Number::from_fixed(
                        &mut crate::number::WideSlots::default(),
                        words,
                        exponent - padding as i64,
                        negative,
                    );
                    let sign = if negative { "-" } else { "" };
                    let expected = format!("{sign}{magnitude}");
                    assert_eq!(
                        number.to_decimal_text().unwrap().as_bytes(),
                        expected.as_bytes(),
                        "digits={digits}, exponent={exponent}, padding={padding}, negative={negative}"
                    );
                }
            }
        }
    }
}
