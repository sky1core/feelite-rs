// SPDX-License-Identifier: Apache-2.0
use feelite_decnum::{Uint256, fixed_exact::FixedExactDecimal};
use std::{error::Error, fmt};

pub(crate) mod decimal_text;
pub(crate) mod literal;
mod render_segments;
pub(crate) use render_segments::DigitDomain;

#[derive(Clone)]
pub struct Number {
    numeric: FixedExactDecimal,
    // Immutable digit-domain metadata, independent of sign and evaluation.
    public_domain: Result<(), render_segments::DigitDomain>,
}

impl fmt::Debug for Number {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let number = self.numeric;
        f.debug_struct("Number")
            .field("negative", &number.negative())
            .field("exponent", &number.exponent())
            .field("coefficient_bits", &number.coefficient_bit_len())
            .finish()
    }
}

impl Number {
    // The caller has checked the value's cached digit-domain result.
    pub(crate) fn render_checked_digits(&self) -> decimal_text::PlainDecimal {
        decimal_text::render_public(self.numeric)
    }

    pub(crate) fn from_i64(value: i64) -> Self {
        Self {
            numeric: FixedExactDecimal::from_i64(value),
            public_domain: Ok(()),
        }
    }

    pub(crate) fn from_u64(value: u64) -> Self {
        Self {
            numeric: FixedExactDecimal::from_u64(value),
            public_domain: Ok(()),
        }
    }

    pub(crate) fn from_fixed(coefficient: Uint256, exponent: i64, negative: bool) -> Self {
        Self::from_exact(FixedExactDecimal::from_parts(
            coefficient,
            exponent,
            negative,
        ))
    }

    pub(crate) fn from_exact(numeric: FixedExactDecimal) -> Self {
        let public_domain = decimal_text::classify_number(numeric.coefficient, numeric.exponent);
        Self {
            numeric,
            public_domain,
        }
    }

    // literal::parse has established both the declared decimal domain and its payload.
    pub(super) fn from_parsed_literal(
        coefficient: feelite_decnum::Uint256,
        exponent: i64,
        negative: bool,
    ) -> Self {
        Self {
            numeric: FixedExactDecimal::from_parts(coefficient, exponent, negative),
            public_domain: Ok(()),
        }
    }

    pub(crate) fn public_domain(&self) -> Result<(), render_segments::DigitDomain> {
        self.public_domain
    }

    pub(crate) fn exact_operand(&self) -> FixedExactDecimal {
        self.numeric
    }

    /// Logical coefficient for operation planning and kernels whose work
    /// depends on digit length. Removes all removable decimal zeros
    /// without allocating or changing the number's stored presentation.
    pub(crate) fn logical_operand(&self) -> FixedExactDecimal {
        self.numeric.without_padding()
    }

    pub(crate) fn compare(&self, other: &Self) -> i8 {
        let parts = |n: FixedExactDecimal| (n.coefficient, n.exponent, n.negative);
        let a = parts(self.numeric);
        let b = parts(other.numeric);
        feelite_decnum::fixed_compare::fixed_parts_order(a, b)
    }
}

impl Number {
    /// Renders the exact value in plain decimal notation within `max_bytes`
    /// and the public decimal limits. Trailing zero padding is not guaranteed.
    pub fn to_decimal_text(&self, max_bytes: usize) -> Result<String, NumberFormatError> {
        let rendered = decimal_text::render_number(self)?;
        // Apply the caller cap to the observed prefix, not to scratch storage.
        if !render_segments::fits_output(0, rendered.as_bytes().len(), max_bytes) {
            return Err(NumberFormatError::OutputTooLarge);
        }
        Ok(rendered.as_str().to_owned())
    }

    pub(crate) fn negated(&self) -> Self {
        let value = self.logical_operand();
        Self {
            numeric: FixedExactDecimal::from_parts(
                value.coefficient,
                value.exponent,
                !value.negative,
            ),
            public_domain: self.public_domain,
        }
    }

    pub(crate) fn absolute(&self) -> Self {
        let value = self.logical_operand();
        Self {
            numeric: FixedExactDecimal::from_parts(value.coefficient, value.exponent, false),
            public_domain: self.public_domain,
        }
    }
}

pub(crate) const LOGICAL_NUMBER_BYTES: usize = 41;
pub(crate) const NUMERIC_RANGE_MESSAGE: &str = "the numeric value is outside the supported range";

impl DigitDomain {
    pub(crate) fn diagnostic_fields(self) -> (&'static str, &'static str) {
        let message = match self {
            Self::Overflow => NUMERIC_RANGE_MESSAGE,
            Self::FractionalPrecision => "numeric value exceeds supported fractional precision",
            Self::Precision => "numeric value exceeds supported significant precision",
        };
        ("NUMBER_OVERFLOW", message)
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum NumberFormatError {
    OutputTooLarge,
    Overflow,
    FractionalPrecision,
    Precision,
}

impl From<DigitDomain> for NumberFormatError {
    fn from(error: DigitDomain) -> Self {
        match error {
            DigitDomain::Overflow => Self::Overflow,
            DigitDomain::FractionalPrecision => Self::FractionalPrecision,
            DigitDomain::Precision => Self::Precision,
        }
    }
}

impl fmt::Display for NumberFormatError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(match self {
            Self::OutputTooLarge => "FEEL number exceeds the text output limit",
            Self::Overflow => NUMERIC_RANGE_MESSAGE,
            Self::FractionalPrecision => "FEEL number exceeds supported fractional precision",
            Self::Precision => "FEEL number exceeds supported significant precision",
        })
    }
}
impl Error for NumberFormatError {}

// Any value of the type: every stored coefficient, exponent and sign,
// including zero with any exponent and sign, and every digit-domain result.
#[cfg(kani)]
impl Number {
    pub(crate) fn arbitrary() -> Self {
        let public_domain = match kani::any::<u8>() % 4 {
            0 => Ok(()),
            1 => Err(DigitDomain::Overflow),
            2 => Err(DigitDomain::FractionalPrecision),
            _ => Err(DigitDomain::Precision),
        };
        Self {
            numeric: FixedExactDecimal {
                coefficient: Uint256(kani::any()),
                exponent: kani::any(),
                negative: kani::any(),
            },
            public_domain,
        }
    }
}

#[cfg(test)]
mod coefficient_domain_tests {

    use super::{Number, Uint256};

    #[test]
    fn debug_keeps_the_stored_exponent_sign_and_bit_width() {
        for (value, expected) in [
            (
                Number::from_fixed(Uint256([0; 4]), i64::MIN, true),
                "Number { negative: false, exponent: 0, coefficient_bits: 0 }",
            ),
            (
                Number::from_fixed(Uint256([u64::MAX; 4]), -40, true),
                "Number { negative: true, exponent: -40, coefficient_bits: 256 }",
            ),
            (
                Number::from_fixed(Uint256([10, 0, 0, 0]), -1, false),
                "Number { negative: false, exponent: -1, coefficient_bits: 4 }",
            ),
        ] {
            assert_eq!(format!("{value:?}"), expected);
        }
    }

    #[test]
    fn fixed_four_word_comparison_preserves_sign_and_virtual_exponent_alignment() {
        let wide = Number::from_fixed(Uint256([0, 0, 1, 0]), 0, false);
        let equal = Number::from_fixed(Uint256([0, 0, 10, 0]), -1, false);
        let larger = Number::from_fixed(Uint256([1, 0, 10, 0]), -1, false);
        assert_eq!(wide.compare(&equal), 0);
        assert_eq!(wide.compare(&larger), -1);
        assert_eq!(wide.negated().compare(&larger.negated()), 1);
        let smaller = Number::from_fixed(Uint256([u64::MAX; 4]), i64::MIN, false);
        // Absolute value undoes negation without rounding a 256-bit magnitude.
        let maximum = Number::from_fixed(Uint256([u64::MAX; 4]), -40, false);
        assert_eq!(maximum.exact_operand().coefficient_bit_len(), 256);
        assert_eq!(maximum.negated().absolute().compare(&maximum), 0);
        let enormous = Number::from_fixed(Uint256([1, 0, 0, 0]), i64::MAX, false);
        assert_eq!(smaller.compare(&enormous), -1);
        assert_eq!(Number::from_i64(i64::MIN).compare(&Number::from_u64(0)), -1);
    }

    // Unary minus changes the sign and preserves the coefficient and exponent.
    #[test]
    fn negation_preserves_coefficient_at_both_storage_exponent_extremes() {
        for (coefficient, exponent) in [
            (Uint256([17, u64::MAX, 0, 0]), i64::MIN),
            (Uint256([17, 0, 1, 0]), i64::MAX),
        ] {
            let number = Number::from_fixed(coefficient, exponent, true);
            let result = number.negated().exact_operand();
            assert_eq!(result.coefficient, coefficient);
            assert_eq!(result.exponent(), exponent);
            assert!(!result.negative());
        }
    }

    #[test]
    fn feel_number_producers_preserve_value_sign() {
        use crate::{Environment, Value, compile};

        fn check(value: &Value, negative: bool, source: &str) {
            let number = value
                .as_number()
                .expect("numeric producer returned a number");
            assert_eq!(number.exact_operand().negative(), negative, "{source}");
        }

        for (source, negative) in [
            ("-1.25", true),
            (r#"number("-1.25")"#, true),
            ("-1.25 + -2.5", true),
            ("1.25 - 2.5", true),
            ("-1.25 * 2.5", true),
            ("-1 / 4", true),
            ("divround(-1, 3)", true),
            ("modulo(1, -3)", true),
            ("(-2) ** 5", true),
            ("2 ** 3", false),
            ("decimal(-1.25, 1)", true),
            ("abs(-1.25)", false),
            ("sqrt(2)", false),
            ("exp(-2)", false),
            ("log(0.5)", true),
            ("sum([-1, -2])", true),
            ("product([-1, 2])", true),
            ("mean([-1, -2])", true),
            ("median([-1, -2])", true),
            ("stddev([-1, 2])", false),
        ] {
            let actual = compile(source)
                .unwrap()
                .evaluate_value()
                .unwrap_or_else(|error| panic!("{source}: {error:?}"));
            check(&actual, negative, source);
        }

        let env = Environment::new(["x"]).unwrap();
        let program = env.compile("x").unwrap();
        for (source, value) in [
            ("host integer", Value::from(-1i64)),
            ("host decimal", Value::new_number("-1.25").unwrap()),
            ("JSON", Value::from_json(b"-1.25").unwrap()),
            (
                "tagged JSON",
                Value::from_tagged_json(br#"["feelite/v1",["number","-1.25"]]"#).unwrap(),
            ),
        ] {
            check(&value, true, source);
            let input = env.prepare_input([("x", value.clone())]).unwrap();
            check(
                &program.evaluate_prepared_value(&input).unwrap(),
                true,
                source,
            );
        }
    }
}
