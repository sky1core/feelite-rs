// SPDX-License-Identifier: Apache-2.0
#[cfg(test)]
use crate::NumberFormatError;

use feelite_decnum::{
    Uint256,
    fixed_decimal_coefficient::{DecimalCoefficient, significant_digit_range},
    fixed_exact::{ExactDecimal, FixedExactDecimal, NarrowDecimal},
};

use super::{Number, NumberStorage, render_segments};

pub(crate) use render_segments::fits_output;
use render_segments::{
    DigitDomain, MAX_PUBLIC_FORMAT_BYTES, PUBLIC_DECIMAL_PLACES, STORED_DECIMAL_PLACES,
};

#[derive(Debug)]
pub(crate) struct PlainDecimal {
    bytes: [u8; MAX_PUBLIC_FORMAT_BYTES],
    len: usize,
}

impl PlainDecimal {
    pub(crate) fn as_bytes(&self) -> &[u8] {
        &self.bytes[..self.len]
    }

    pub(crate) fn as_str(&self) -> &str {
        // The renderer emits only ASCII digits, a sign and a decimal point.
        core::str::from_utf8(self.as_bytes()).expect("plain decimal consists of ASCII")
    }
}

fn classify_digits(
    coefficient: impl DecimalCoefficient,
    digits: i64,
    exponent: i64,
    places: i64,
) -> Result<(), DigitDomain> {
    let point = i128::from(digits) + i128::from(exponent);
    let places = i128::from(places);
    if point > places || point <= -places {
        return Err(DigitDomain::Overflow);
    }
    let fractional_zeros = -places - i128::from(exponent);
    let precision_zeros = i128::from(digits) - places;
    let needed = fractional_zeros.max(precision_zeros);
    if needed > 0 {
        let zeros = i128::from(coefficient.trailing_decimal_zeros(needed as u64));
        if zeros < fractional_zeros {
            return Err(DigitDomain::FractionalPrecision);
        }
        if zeros < precision_zeros {
            return Err(DigitDomain::Precision);
        }
    }
    Ok(())
}

pub(super) fn classify_number(coefficient: Uint256, exponent: i64) -> Result<(), DigitDomain> {
    if coefficient.is_zero() {
        return Ok(());
    }
    classify_digits(
        coefficient,
        coefficient.digits(),
        exponent,
        PUBLIC_DECIMAL_PLACES,
    )
}

#[inline]
fn stored_domain(
    coefficient: impl DecimalCoefficient,
    exponent: i64,
) -> Option<Result<(), DigitDomain>> {
    if coefficient.is_zero() {
        return Some(Ok(()));
    }
    let digits = coefficient.digits();
    let public_domain = classify_digits(coefficient, digits, exponent, PUBLIC_DECIMAL_PLACES);
    if public_domain.is_err()
        && classify_digits(coefficient, digits, exponent, STORED_DECIMAL_PLACES).is_err()
    {
        return None;
    }
    Some(public_domain)
}

#[inline(always)]
pub(crate) fn stored_number(numeric: FixedExactDecimal) -> Option<NumberStorage> {
    let public_domain = stored_domain(numeric.coefficient, numeric.exponent)?;
    Some(NumberStorage::select(numeric, public_domain))
}

#[inline]
pub(crate) fn stored_narrow_number(numeric: NarrowDecimal) -> Option<NumberStorage> {
    let public_domain = stored_domain(numeric.coefficient, numeric.exponent)?;
    Some(NumberStorage::select(
        ExactDecimal::Narrow(numeric).into_fixed(),
        public_domain,
    ))
}

#[test]
fn stored_narrow_zero_preserves_exponents_outside_i32() {
    for exponent in [i64::MIN, i64::MAX] {
        let storage = stored_narrow_number(NarrowDecimal {
            coefficient: 0,
            exponent,
            negative: true,
        })
        .unwrap();
        let number = storage.place(&mut super::WideSlots::default());
        assert_eq!(number.public_domain(), Ok(()));
        assert_eq!(number.to_decimal_text().unwrap(), "0");
        let numeric = number.exact_operand();
        assert_eq!(numeric.coefficient, Uint256([0; 4]));
        assert_eq!(numeric.exponent, exponent);
        assert!(numeric.negative);
    }
}

pub(crate) fn render_number(n: &Number) -> Result<PlainDecimal, DigitDomain> {
    n.public_domain()?;
    // Validation bounds the adjusted exponent to -38..=37 and guarantees
    // that trimming zeros raises any lower stored exponent to at least -38.
    // These bounds keep the exact rendering in the fixed output array.
    Ok(n.render_checked_digits())
}

pub(super) fn render_public(number: FixedExactDecimal) -> PlainDecimal {
    if number.is_zero() {
        let mut bytes = [0; MAX_PUBLIC_FORMAT_BYTES];
        bytes[0] = b'0';
        return PlainDecimal { bytes, len: 1 };
    }
    let FixedExactDecimal {
        coefficient,
        exponent,
        negative,
    } = number;
    let mut rendered = PlainDecimal {
        bytes: [0; MAX_PUBLIC_FORMAT_BYTES],
        len: 0,
    };
    let mut buffer = [0; MAX_PUBLIC_FORMAT_BYTES];
    let significant = significant_digit_range(coefficient, &mut buffer);
    let exp = exponent + (buffer.len() - significant.end) as i64;
    let digits = &buffer[significant];
    let adjusted = digits.len() as i128 + exp as i128 - 1;
    let end_position = exp.min(0) as i128;
    let mut index = 0;
    if negative {
        rendered.bytes[index] = b'-';
        index += 1;
    }
    for position in (end_position..=adjusted.max(0)).rev() {
        if position == -1 {
            rendered.bytes[index] = b'.';
            index += 1;
        }
        let digit = usize::try_from(adjusted - position)
            .ok()
            .and_then(|i| digits.get(i).copied())
            .unwrap_or(b'0');
        rendered.bytes[index] = digit;
        index += 1;
    }
    rendered.len = index;
    rendered
}

#[cfg(test)]
#[test]
fn modulo_producer_stores_bounded_coefficient_and_keeps_visible_value() {
    let env = crate::Environment::new(["x"]).unwrap();
    let spelling = format!("-0.5{}", "0".repeat(75));
    let input = env
        .prepare_input([(
            "x",
            crate::plain_decimal_expectations::internal_decimal(&spelling),
        )])
        .unwrap();
    let value = env
        .compile("modulo(x, 1)")
        .unwrap()
        .evaluate_prepared_value(&input)
        .unwrap();
    let number = value.as_number().unwrap();
    // -1/2 - floor(-1/2) is exactly +1/2; storage padding has no value.
    assert_eq!(number.to_decimal_text().unwrap(), "0.5");
    assert!(matches!(
        env.compile("modulo(x, 1) = 0.5")
            .unwrap()
            .evaluate_prepared_value(&input)
            .unwrap(),
        crate::Value::Boolean(true)
    ));
}

#[cfg(test)]
// capacity counts the canonical payload, not its base-10 cohort
// padding.
#[test]
fn fixed_plain_formatter_normalizes_padding_before_size_check() {
    let magnitude = 10u128.pow(38) - 1;
    let padded = format!("{magnitude}{}", "0".repeat(38));
    let words = crate::plain_decimal_expectations::coefficient_words(padded.bytes());
    let number = Number::from_fixed(
        &mut crate::number::WideSlots::default(),
        feelite_decnum::Uint256(words),
        -38,
        true,
    );
    // ((10^38 - 1) * 10^38) * 10^-38 is the 38-digit integer.
    let expected = format!("-{magnitude}");
    let rendered = render_number(&number).unwrap();
    assert_eq!(rendered.as_bytes(), expected.as_bytes());
    assert_eq!(rendered.as_bytes().len(), 39);
    assert_eq!(number.to_decimal_text().unwrap(), expected);

    // The smallest negative public magnitude still retains all 38 places.
    let smallest = Number::from_fixed(
        &mut crate::number::WideSlots::default(),
        feelite_decnum::Uint256([1, 0, 0, 0]),
        -38,
        true,
    );
    let expected = format!("-0.{}1", "0".repeat(37));
    assert_eq!(expected.len(), 41);
    assert_eq!(smallest.to_decimal_text().unwrap(), expected);
}

#[cfg(test)]
// distinguish public magnitude, fractional width and significant width, without
// implicit rounding.
#[test]
fn pure_decimal_classifies_numeric_boundaries() {
    let render = |digits: &str, exponent, negative| {
        let words = crate::plain_decimal_expectations::coefficient_words(digits.bytes());
        let number = Number::from_fixed(
            &mut crate::number::WideSlots::default(),
            feelite_decnum::Uint256(words),
            exponent,
            negative,
        );
        render_number(&number)
    };
    use NumberFormatError::{FractionalPrecision, Overflow, Precision};
    assert_eq!(render("1", 38, false).unwrap_err(), Overflow);
    assert_eq!(render("1", -39, false).unwrap_err(), Overflow);
    assert_eq!(render("11", -39, false).unwrap_err(), FractionalPrecision);
    assert_eq!(render(&"9".repeat(39), -1, false).unwrap_err(), Precision);
    assert_eq!(
        render("10", -39, true).unwrap().as_bytes(),
        format!("-0.{}1", "0".repeat(37)).as_bytes()
    );
    assert_eq!(
        render("1", 37, false).unwrap().as_bytes(),
        format!("1{}", "0".repeat(37)).as_bytes()
    );
}

#[cfg(test)]
#[test]
fn host_decimal_rejects_fraction_outside_public_precision() {
    let coefficient =
        b"152415787532388367504953515625666819427831123554031397676527968299765279684";
    let words = crate::plain_decimal_expectations::coefficient_words(coefficient.iter().copied());
    let number = Number::from_fixed(
        &mut crate::number::WideSlots::default(),
        feelite_decnum::Uint256(words),
        -72,
        false,
    );
    assert_eq!(
        number.to_decimal_text(),
        Err(NumberFormatError::FractionalPrecision)
    );
}

#[cfg(test)]
#[test]
fn single_digit_decimal_has_canonical_output_for_all_public_exponents() {
    for coefficient in 1u64..=9 {
        for exponent in -38i64..=37 {
            for negative in [false, true] {
                let n = Number::from_fixed(
                    &mut crate::number::WideSlots::default(),
                    feelite_decnum::Uint256([coefficient, 0, 0, 0]),
                    exponent,
                    negative,
                );
                let text = render_number(&n).unwrap();
                let sign = if negative { "-" } else { "" };
                let expected = if exponent < 0 {
                    format!(
                        "{sign}0.{}{coefficient}",
                        "0".repeat((-exponent - 1) as usize)
                    )
                } else {
                    format!("{sign}{coefficient}{}", "0".repeat(exponent as usize))
                };
                assert_eq!(
                    text.as_bytes(),
                    expected.as_bytes(),
                    "{coefficient}e{exponent} negative={negative}"
                );
            }
        }
    }
}

#[cfg(kani)]
mod fixed_numeric_text_kani {
    use super::*;
    use crate::number::WideSlots;
    #[cfg(extended_numeric_checks)]
    use core::sync::atomic::{AtomicU8, AtomicUsize, Ordering::Relaxed};
    use feelite_decnum::Uint256;

    #[cfg(extended_numeric_checks)]
    static FIRST: AtomicUsize = AtomicUsize::new(0);
    #[cfg(extended_numeric_checks)]
    static DIGITS: [AtomicU8; 78] = [const { AtomicU8::new(0) }; 78];

    #[cfg(extended_numeric_checks)]
    fn symbolic_coefficient_text(_: Uint256, out: &mut [u8; 78]) -> usize {
        let first = FIRST.load(Relaxed);
        for (i, byte) in out.iter_mut().enumerate() {
            if i >= first {
                *byte = DIGITS[i].load(Relaxed);
            }
        }
        first
    }

    #[cfg(extended_numeric_checks)]
    fn canonical_placement<const CASE: u8>() {
        let words: [u64; 4] = kani::any();
        kani::assume(words != [0; 4]);
        let exponent: i64 = kani::any();
        let negative: bool = kani::any();
        let first = usize::from(kani::any::<u8>());
        kani::assume(first < 78);
        FIRST.store(first, Relaxed);
        let mut raw = [0; 78];
        let mut last = first;
        for (i, byte) in raw.iter_mut().enumerate() {
            if i >= first {
                *byte = kani::any();
                kani::assume((b'0'..=b'9').contains(byte));
                kani::assume(i != first || *byte != b'0');
                DIGITS[i].store(*byte, Relaxed);
                if *byte != b'0' {
                    last = i;
                }
            }
        }
        let width = last - first + 1;
        let exp = i128::from(exponent) + (77 - last) as i128;
        let point = width as i128 + exp;
        kani::assume(width <= 38 && point <= 38 && exp >= -38);

        kani::assume(match CASE {
            0 => exp >= 0,
            1 => exp < 0 && point > 0,
            _ => point <= 0,
        });

        let sign = usize::from(negative);
        let width_on_wire = match CASE {
            0 => point as usize,
            1 => width + 1,
            _ => (2 - exp) as usize,
        };
        let len = sign + width_on_wire;
        let actual = render_public(FixedExactDecimal {
            coefficient: Uint256(words),
            exponent,
            negative,
        });
        let text = actual.as_bytes();
        assert!(text.len() == len);
        assert!(text.len() <= 41);

        for i in 0..41 {
            if i < len {
                let expected = if i < sign {
                    b'-'
                } else {
                    let j = i - sign;
                    match CASE {
                        0 => {
                            if j < width {
                                raw[first + j]
                            } else {
                                b'0'
                            }
                        }
                        1 => {
                            let left = point as usize;
                            if j < left {
                                raw[first + j]
                            } else if j == left {
                                b'.'
                            } else {
                                raw[first + j - 1]
                            }
                        }
                        _ => {
                            let start = (2 - point) as usize;
                            if j == 1 {
                                b'.'
                            } else if j < start {
                                b'0'
                            } else {
                                raw[first + j - start]
                            }
                        }
                    }
                };
                assert!(text[i] == expected);
            }
        }

        match CASE {
            0 => {
                kani::cover!(exp > 0);
                kani::cover!(first == 0 && last < 77);
            }
            1 => {
                kani::cover!(point > 0 && exp < 0);
                kani::cover!(len == 40);
            }
            _ => {
                kani::cover!(point < 0);
                kani::cover!(len == 41);
            }
        }
    }

    #[cfg(extended_numeric_checks)]
    macro_rules! placement_partition {
        ($name:ident, $case:literal) => {
            #[kani::proof]
            #[kani::unwind(80)]
            #[kani::stub(
                feelite_decnum::fixed_decimal_coefficient::coefficient_into_decimal,
                symbolic_coefficient_text
            )]
            fn $name() {
                canonical_placement::<$case>();
            }
        };
    }

    #[cfg(extended_numeric_checks)]
    placement_partition!(actual_public_integer_placement, 0);
    #[cfg(extended_numeric_checks)]
    placement_partition!(actual_public_mixed_placement, 1);
    #[cfg(extended_numeric_checks)]
    placement_partition!(actual_public_subunit_placement, 2);

    #[kani::proof]
    #[kani::unwind(9)]
    fn actual_rendered_decimal_matches_independent_positional_bytes() {
        let negative: bool = kani::any();
        let render = |value| {
            if negative {
                render_number(&Number::from_parsed_literal(value, -1, true))
            } else {
                render_number(&Number::from_parsed_literal(value, -1, false))
            }
            .unwrap()
        };
        // 17 / 10 spells 1.7 and 10 / 10 spells 1, with no fractional padding.
        let fraction = render(17);
        let integer = render(10);
        assert_eq!(
            fraction.as_bytes(),
            if negative { b"-1.7" as &[u8] } else { b"1.7" }
        );
        assert_eq!(
            integer.as_bytes(),
            if negative { b"-1" as &[u8] } else { b"1" }
        );
        kani::cover!(negative && fraction.as_bytes().len() == 4);
    }

    #[kani::proof]
    #[kani::unwind(42)]
    fn actual_decimal_placement_at_public_extremes() {
        let negative: bool = kani::any();
        let render = |value, exponent| {
            if negative {
                render_number(&Number::from_parsed_literal(value, exponent, true))
            } else {
                render_number(&Number::from_parsed_literal(value, exponent, false))
            }
            .unwrap()
        };
        let first = usize::from(!negative);

        let rendered = render(1, -38);
        let smallest = b"-0.00000000000000000000000000000000000001";
        assert_eq!(rendered.as_bytes(), &smallest[first..]);

        let rendered = render(17, 36);
        let biggest = b"-17000000000000000000000000000000000000";
        assert_eq!(rendered.as_bytes(), &biggest[first..]);
        kani::cover!(negative && rendered.as_bytes().len() == 39);
    }

    #[kani::proof]
    #[kani::unwind(5)]
    fn actual_fixed_decimal_zero_is_ascii() {
        let exponent: i64 = kani::any();
        let negative: bool = kani::any();
        let mut slots = WideSlots::default();
        let n = Number::from_fixed(&mut slots, Uint256([0; 4]), exponent, negative);
        let text = crate::number::decimal_text::render_number(&n).unwrap();
        assert_eq!(text.as_bytes(), [b'0']);
        kani::cover!(negative && exponent == i64::MIN);
        core::mem::forget(slots);
    }

    #[kani::proof]
    #[kani::unwind(2)]
    fn render_public_zero_any_exponent_and_sign() {
        let exponent: i64 = kani::any();
        let negative: bool = kani::any();
        let input = FixedExactDecimal {
            coefficient: feelite_decnum::Uint256([0; 4]),
            exponent,
            negative,
        };
        assert_eq!(render_public(input).as_bytes(), b"0");
        kani::cover!(negative && exponent == i64::MIN);
        kani::cover!(!negative && exponent == i64::MAX);
    }
}

#[cfg(kani)]
pub(crate) mod decimal_text_kani {
    use super::super::WideSlots;
    use super::{DigitDomain, FixedExactDecimal, Number, PlainDecimal};
    use crate::NumberFormatError;
    use feelite_decnum::Uint256;

    pub(crate) fn arbitrary_number(public_domain: Result<(), DigitDomain>) -> Number {
        Number::from_kani_operand(
            FixedExactDecimal {
                coefficient: Uint256(kani::any()),
                exponent: kani::any(),
                negative: kani::any(),
            },
            public_domain,
        )
    }

    #[kani::proof]
    #[kani::unwind(5)]
    fn zero_text_is_canonical() {
        let mut slots = WideSlots::default();
        let number = Number::from_exact(
            &mut slots,
            FixedExactDecimal {
                coefficient: Uint256([0; 4]),
                exponent: kani::any(),
                negative: kani::any(),
            },
        );
        let result = number.to_decimal_text().unwrap();
        assert_eq!(result.as_bytes(), b"0");
        kani::cover!(number.exact_operand().negative && result.as_bytes() == b"0");
        kani::cover!(!number.exact_operand().negative && result.as_bytes() == b"0");
        core::mem::forget((slots, number, result));
    }

    fn render_must_not_run(_: FixedExactDecimal) -> PlainDecimal {
        panic!("value errors must bypass rendering")
    }

    macro_rules! cached_domain_error {
        ($name:ident, $domain:ident, $expected:ident) => {
            #[kani::proof]
            #[kani::unwind(1)]
            #[kani::stub(super::render_public, render_must_not_run)]
            fn $name() {
                let n = arbitrary_number(Err(DigitDomain::$domain));
                let result = n.to_decimal_text();
                assert_eq!(result, Err(NumberFormatError::$expected));
                kani::cover!(matches!(result, Err(NumberFormatError::$expected)));
            }
        };
    }

    cached_domain_error!(cached_overflow_skips_rendering, Overflow, Overflow);
    cached_domain_error!(
        cached_fractional_precision_skips_rendering,
        FractionalPrecision,
        FractionalPrecision
    );
    cached_domain_error!(cached_precision_skips_rendering, Precision, Precision);
}

#[cfg(all(kani, extended_numeric_checks))]
pub(crate) mod rendered_ascii_kani {
    use super::{FixedExactDecimal, Number, PlainDecimal, decimal_text_kani::arbitrary_number};
    use core::sync::atomic::{
        AtomicBool, AtomicI64, AtomicU8, AtomicU64, AtomicUsize, Ordering::Relaxed,
    };

    const MAX_LEN: usize = 41;
    static LEN: AtomicUsize = AtomicUsize::new(0);
    static POSITION: AtomicU8 = AtomicU8::new(0);
    static EXPECTED_BYTE: AtomicU8 = AtomicU8::new(0);
    static COEFFICIENT: [AtomicU64; 4] = [const { AtomicU64::new(0) }; 4];
    static EXPONENT: AtomicI64 = AtomicI64::new(0);
    static NEGATIVE: AtomicBool = AtomicBool::new(false);
    static CALLED: AtomicBool = AtomicBool::new(false);

    pub(crate) fn public_ascii_contract(number: FixedExactDecimal) -> PlainDecimal {
        assert!(!CALLED.swap(true, Relaxed));
        for i in 0..4 {
            assert_eq!(number.coefficient.0[i], COEFFICIENT[i].load(Relaxed));
        }
        assert_eq!(number.exponent, EXPONENT.load(Relaxed));
        assert_eq!(number.negative, NEGATIVE.load(Relaxed));
        let len = usize::from(kani::any::<u8>());
        kani::assume((1..=MAX_LEN).contains(&len));
        LEN.store(len, Relaxed);
        let bytes: [u8; MAX_LEN] = kani::any();
        macro_rules! ascii_payload {
            ($($i:literal),*) => {[$(bytes[$i] & 0x7f),*]};
        }
        let payload: [u8; MAX_LEN] = ascii_payload!(
            0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23,
            24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40
        );
        let position = usize::from(POSITION.load(Relaxed));
        if position < len {
            EXPECTED_BYTE.store(payload[position], Relaxed);
        }
        {
            let mut bytes = [0; 78];
            bytes[..MAX_LEN].copy_from_slice(&payload);
            PlainDecimal { bytes, len }
        }
    }

    pub(crate) fn prepare_public_input(position: u8) -> Number {
        let n = arbitrary_number(Ok(()));
        let numeric = n.exact_operand();
        for i in 0..4 {
            COEFFICIENT[i].store(numeric.coefficient.0[i], Relaxed);
        }
        EXPONENT.store(numeric.exponent, Relaxed);
        NEGATIVE.store(numeric.negative, Relaxed);
        POSITION.store(position, Relaxed);
        n
    }

    pub(crate) fn observed_output() -> (usize, u8) {
        assert!(CALLED.load(Relaxed));
        (LEN.load(Relaxed), EXPECTED_BYTE.load(Relaxed))
    }

    #[kani::proof]
    #[kani::unwind(18)]
    #[kani::stub(super::render_public, public_ascii_contract)]
    fn bytes_for_every_ascii_contract_output() {
        let position: u8 = kani::any();
        let n = prepare_public_input(position);
        let actual = n.to_decimal_text().unwrap();
        let (len, expected_byte) = observed_output();
        assert_eq!(actual.len(), len);
        let i = usize::from(position);
        if i < len {
            assert_eq!(actual.as_bytes()[i], expected_byte);
        }
        core::mem::forget(actual);
        kani::cover!(i == 0 && len == 1);
        kani::cover!(i + 1 == len && len == MAX_LEN);
        kani::cover!(i > 0 && i + 1 < len);
        kani::cover!(i >= len);
    }
}

#[cfg(all(kani, extended_numeric_checks))]
mod public_text_path {
    use super::{FixedExactDecimal, Number, PlainDecimal, render_public};
    use crate::NumberFormatError;
    use core::sync::atomic::{AtomicU64, AtomicUsize, Ordering::Relaxed};
    use feelite_decnum::Uint256;

    static INPUT: [AtomicU64; 4] = [const { AtomicU64::new(0) }; 4];
    static FIRST: AtomicUsize = AtomicUsize::new(78);
    static LAST: AtomicUsize = AtomicUsize::new(78);

    fn assert_input(words: Uint256) {
        for (i, word) in words.0.into_iter().enumerate() {
            assert_eq!(word, INPUT[i].load(Relaxed));
        }
    }

    fn coefficient_digits(words: Uint256) -> i64 {
        assert_input(words);
        (78 - FIRST.load(Relaxed)) as i64
    }

    fn trailing_decimal_zeros(words: Uint256, limit: u64) -> u32 {
        assert_input(words);
        if words.is_zero() {
            0
        } else {
            ((77 - LAST.load(Relaxed)) as u64).min(limit) as u32
        }
    }

    fn must_not_render(_: FixedExactDecimal) -> PlainDecimal {
        panic!("an out-of-domain number must fail before rendering")
    }

    fn classify(public: bool) -> (Number, usize, usize, usize, i128) {
        let words: [u64; 4] = kani::any();
        kani::assume(words != [0; 4]);
        for (i, w) in words.into_iter().enumerate() {
            INPUT[i].store(w, Relaxed);
        }
        let negative: bool = kani::any();
        let exponent: i64 = kani::any();
        let first = usize::from(kani::any::<u8>());
        let last = usize::from(kani::any::<u8>());
        kani::assume(first <= last && last < 78);
        FIRST.store(first, Relaxed);
        LAST.store(last, Relaxed);
        let width = last - first + 1;
        let exp = i128::from(exponent) + (77 - last) as i128;
        let point = width as i128 + exp;
        let valid = width <= 38 && point <= 38 && exp >= -38;
        kani::assume(valid == public);
        let number = Number::from_exact(
            &mut crate::number::WideSlots::default(),
            FixedExactDecimal {
                coefficient: Uint256(words),
                exponent,
                negative,
            },
        );
        assert_eq!(number.public_domain().is_ok(), public);
        let stored = number.exact_operand();
        assert_eq!(stored.coefficient.0, words);
        assert_eq!(stored.negative, negative);
        assert_eq!(stored.exponent, exponent);
        (number, first, last, width, exp)
    }

    #[kani::proof]
    #[kani::unwind(80)]
    #[kani::stub(Uint256::digits, coefficient_digits)]
    #[kani::stub(Uint256::trailing_decimal_zeros, trailing_decimal_zeros)]
    fn admit_public_nonzero() {
        let (number, first, last, width, exp) = classify(true);
        kani::cover!(width == 38 && width as i128 + exp == 38);
        kani::cover!(exp == -38 && number.exact_operand().negative);
        kani::cover!(first == 0 && last < 77);
    }

    #[kani::proof]
    #[kani::unwind(80)]
    #[kani::stub(Uint256::digits, coefficient_digits)]
    #[kani::stub(Uint256::trailing_decimal_zeros, trailing_decimal_zeros)]
    #[kani::stub(render_public, must_not_render)]
    fn reject_nonpublic_nonzero() {
        let (number, _, _, width, exp) = classify(false);
        let exponent = number.exact_operand().exponent;
        match number.to_decimal_text() {
            Err(NumberFormatError::Overflow) => {
                kani::cover!(exponent == i64::MAX);
                kani::cover!(exponent == i64::MIN);
            }
            Err(NumberFormatError::FractionalPrecision) => {
                assert!(exp < -38);
                kani::cover!(exp < -38 && width <= 38);
            }
            Err(NumberFormatError::Precision) => {
                assert!(width > 38);
                kani::cover!(width > 38 && exp >= -38);
            }
            _ => panic!(),
        }
    }
}
