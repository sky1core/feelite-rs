// SPDX-License-Identifier: Apache-2.0
use crate::{Diagnostic, Number, Span};
use feelite_decnum::Uint256;

pub(crate) const DECIMAL_CAUSE: &str = "DMN-1.6/numeric-semantics";

#[derive(Clone, Copy)]
pub(crate) enum LiteralFailure {
    OutsideNumericDomain,
    TooLong,
    TooManyWrittenDigits,
    InvalidText,
    InvalidSeparator(&'static str),
}

impl LiteralFailure {
    pub(crate) fn bare_range_diagnostic(self, text: &str) -> Option<Diagnostic> {
        matches!(self, Self::OutsideNumericDomain).then(|| {
            self.diagnostic(
                Span {
                    start: 0,
                    end: text.len(),
                    line: 1,
                    column: 1,
                },
                text.strip_prefix('-').unwrap_or(text),
            )
        })
    }

    pub(crate) fn diagnostic(self, span: Span, operation: &str) -> Diagnostic {
        match self {
            Self::OutsideNumericDomain => Diagnostic::new(
                span,
                "NUMBER_OVERFLOW",
                crate::number::NUMERIC_RANGE_MESSAGE,
            )
            .at_operation(operation)
            .with_cause(DECIMAL_CAUSE),
            Self::TooLong => {
                Diagnostic::new(span, "INVALID_VALUE", "numeric text exceeds 41 bytes")
                    .at_operation(operation)
            }
            Self::TooManyWrittenDigits => Diagnostic::new(
                span,
                "INVALID_VALUE",
                "numeric text exceeds 38 written digits in the integer or fractional part",
            )
            .at_operation(operation),
            Self::InvalidSeparator(message) => Diagnostic::new(span, "INVALID_ARGUMENT", message)
                .at_operation(operation)
                .with_cause(DECIMAL_CAUSE),
            Self::InvalidText => Diagnostic::new(span, "INVALID_VALUE", "invalid decimal input")
                .at_operation(operation),
        }
    }
}

pub(crate) const MAX_DECIMAL_INPUT_BYTES: usize = 41;

pub(crate) fn check_input_width(raw: &str) -> Result<(), LiteralFailure> {
    if raw.len() > MAX_DECIMAL_INPUT_BYTES {
        return Err(LiteralFailure::TooLong);
    }
    Ok(())
}

pub(crate) enum TextStyle<'a> {
    Bare,
    /// The full source spelling is length-checked, but the unary AST
    /// owns the sign and its precedence. Store the token magnitude.
    SourceToken,
    NumberConversion {
        group: Option<&'a str>,
        decimal: Option<&'a str>,
    },
}

pub(crate) fn digits(raw: &str, style: TextStyle<'_>) -> Result<DecimalDigits, LiteralFailure> {
    check_input_width(raw)?;
    let (group, comma_decimal, store_sign) = match style {
        TextStyle::Bare => (None, false, true),
        TextStyle::SourceToken => (None, false, false),
        TextStyle::NumberConversion { group, decimal } => {
            let group = match group {
                None => None,
                Some(" ") => Some(b' '),
                Some(",") => Some(b','),
                Some(".") => Some(b'.'),
                Some(_) => {
                    return Err(LiteralFailure::InvalidSeparator(
                        "grouping separator accepts only space, comma, period and null",
                    ));
                }
            };
            let decimal = match decimal {
                None => None,
                Some(",") => Some(b','),
                Some(".") => Some(b'.'),
                Some(_) => {
                    return Err(LiteralFailure::InvalidSeparator(
                        "decimal separator accepts only comma, period and null",
                    ));
                }
            };
            if group.is_some() && group == decimal {
                return Err(LiteralFailure::InvalidSeparator(
                    "nonnull grouping and decimal separators cannot be identical",
                ));
            }
            (group, decimal == Some(b','), true)
        }
    };
    let mut digits = [0; DECIMAL_DIGITS];
    let mut negative = false;
    let mut first = true;
    let mut point = false;
    let mut integral = 0;
    let mut fractional = 0;
    let mut significant = 0;
    let mut excess_nonzero = false;
    // The input is at most 41 bytes. Validate the transformed spelling and
    // retain the bounded coefficient in the same pass.
    for byte in raw.bytes() {
        if Some(byte) == group {
            continue;
        }
        match byte {
            b'-' if first => negative = store_sign,
            b'.' | b',' if !point && (byte == b'.' || comma_decimal) => point = true,
            b'0'..=b'9' => {
                if point {
                    fractional += 1;
                } else {
                    integral += 1;
                }
                if significant != 0 || byte != b'0' {
                    if significant < digits.len() {
                        digits[significant] = byte - b'0';
                    } else {
                        excess_nonzero |= byte != b'0';
                    }
                    significant += 1;
                }
            }
            _ => return Err(LiteralFailure::InvalidText),
        }
        first = false;
    }
    if (integral == 0 && fractional == 0) || (point && fractional == 0) {
        return Err(LiteralFailure::InvalidText);
    }
    if integral > DECIMAL_DIGITS || fractional > DECIMAL_DIGITS {
        return Err(LiteralFailure::TooManyWrittenDigits);
    }
    if excess_nonzero {
        return Err(LiteralFailure::OutsideNumericDomain);
    }
    let kept = significant.min(DECIMAL_DIGITS);
    Ok(DecimalDigits {
        digits,
        kept,
        exponent: (significant - kept) as i64 - fractional as i64,
        negative,
    })
}

const DECIMAL_DIGITS: usize = 38;

/// Bounded decimal spelling, with syntax and logical range already checked.
#[derive(Clone, Copy)]
pub(crate) struct DecimalDigits {
    digits: [u8; DECIMAL_DIGITS],
    kept: usize,
    exponent: i64,
    negative: bool,
}

impl DecimalDigits {
    pub(crate) fn into_number(self) -> Number {
        if self.kept == 0 {
            return Number::from_u64(0);
        }
        let coefficient = self.digits[..self.kept]
            .iter()
            .fold(0u128, |value, digit| value * 10 + u128::from(*digit));
        Number::from_parsed_literal(
            Uint256([coefficient as u64, (coefficient >> 64) as u64, 0, 0]),
            self.exponent,
            self.negative,
        )
    }
}

pub(crate) fn parse(raw: &str, style: TextStyle<'_>) -> Result<Number, LiteralFailure> {
    Ok(digits(raw, style)?.into_number())
}
