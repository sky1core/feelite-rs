// SPDX-License-Identifier: Apache-2.0

use super::{
    CompactDivisionError, CompactDivisionKind, NonzeroDivisor, fixed_limb_div_rem,
    fixed_scaled_div_rem,
};
use crate::{
    Uint256,
    decimal_discard::DiscardCoefficient,
    decimal_factors::{
        DecimalFactor, remove_factors, remove_u64_factors, remove_u128_factors,
        strip_word_trailing_zeros,
    },
    decimal_limb::{
        MAX_POWER10_SHIFT, POWER10_CHUNK_DIGITS, power10_u128, scale_words, scaled_bit_bound,
        small_power10,
    },
    fixed_exact::{
        ExactDecimal, ExactDecimalRef,
        normalized::{Coefficient, Width, normalize},
    },
};
use core::cmp::Ordering;

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    ensures out.is_ok() <==> crate::magnitude(coefficient) > 0,
        out matches Ok(d) ==> d.coefficient() == coefficient,
        out matches Err(e) ==> e is ZeroDivisor && crate::magnitude(coefficient) == 0,
))]
fn checked_divisor(coefficient: Uint256) -> Result<NonzeroDivisor, CompactDivisionError> {
    match NonzeroDivisor::new(coefficient) {
        Some(divisor) => Ok(divisor),
        None => Err(CompactDivisionError::ZeroDivisor),
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    ensures out.1 <= 255,
        crate::magnitude(out.0.coefficient()) > 0,
        crate::magnitude(value.coefficient()) == crate::magnitude(out.0.coefficient())
            * vstd::arithmetic::power::pow(crate::decimal_factors::factor_value(factor), out.1 as nat),
        crate::magnitude(out.0.coefficient()) % crate::decimal_factors::factor_value(factor) != 0,
))]
fn factor_valuation(value: NonzeroDivisor, factor: DecimalFactor) -> (NonzeroDivisor, u32) {
    #[cfg(verus_keep_ghost)]
    proof! { use_type_invariant(&value); }
    let (reduced, count) = remove_factors(value.0, factor, 255);
    #[cfg(verus_keep_ghost)]
    proof! {
        if count == 255 {
            crate::prefix_range(value.0.0, 4);
            crate::decimal_factors::proof_math::factor_cap_complete(
                crate::magnitude(value.0), crate::magnitude(reduced),
                crate::decimal_factors::factor_value(factor),
            );
        }
    }
    // Exact division of a nonzero integer by a positive factor stays nonzero.
    (NonzeroDivisor(reduced), count)
}

fn multiply_word(value: Uint256, factor: u64) -> Option<Uint256> {
    let (product, fits) = value.mul_word(factor);
    if fits { Some(product) } else { None }
}

fn multiply_factor(mut value: Uint256, factor: u64, mut count: u32) -> Option<Uint256> {
    // Chunk both factors into native words; 2^63 and 5^27 fit in u64.
    let chunk = if factor == 2 { 63 } else { 27 };
    let power = factor.pow(chunk);
    while count >= chunk {
        value = multiply_word(value, power)?;
        count -= chunk;
    }
    if count != 0 {
        value = multiply_word(value, factor.pow(count))?;
    }
    Some(value)
}

trait DivisionCoefficient: DiscardCoefficient {
    const BITS: u32;

    fn div_rem(self, divisor: Self) -> Result<(Self, Self), CompactDivisionError>;
    fn scaled_div_rem(
        self,
        divisor: Self,
        shift: i128,
    ) -> Result<(Self, Self, i128), CompactDivisionError>;
    fn midpoint(self, divisor: Self) -> Ordering;
    fn automatic_fits(self, increment: bool) -> bool;
    fn valuation(self, factor: DecimalFactor) -> (Self, u32);
    fn remove_factor(self, factor: DecimalFactor, limit: u32) -> (Self, u32);
    fn multiply(self, factor: DecimalFactor, count: u32) -> Option<Self>;
}

macro_rules! scalar_division {
    ($scalar:ty, $power:ident, $remove:ident) => {
        impl DivisionCoefficient for $scalar {
            const BITS: u32 = <$scalar>::BITS;

            #[inline]
            fn div_rem(self, divisor: Self) -> Result<(Self, Self), CompactDivisionError> {
                let quotient = self / divisor;
                Ok((quotient, self - quotient * divisor))
            }

            #[inline]
            fn scaled_div_rem(
                self,
                divisor: Self,
                shift: i128,
            ) -> Result<(Self, Self, i128), CompactDivisionError> {
                let scaled = self.wrapping_mul($power(shift as u32));
                let (quotient, remainder) = scaled.div_rem(divisor)?;
                if remainder != 0 || shift == 0 {
                    return Ok((quotient, remainder, 0));
                }
                let twos = divisor.trailing_zeros();
                let (_, fives) = divisor.valuation(DecimalFactor::Five);
                let padding = (shift as u32).saturating_sub(twos.max(fives));
                Ok((quotient / $power(padding), remainder, i128::from(padding)))
            }

            fn midpoint(self, divisor: Self) -> Ordering {
                self.cmp(&(divisor - self))
            }

            fn automatic_fits(self, _increment: bool) -> bool {
                true
            }

            #[inline]
            fn valuation(self, factor: DecimalFactor) -> (Self, u32) {
                self.remove_factor(factor, Self::BITS - 1)
            }

            #[inline]
            fn remove_factor(self, factor: DecimalFactor, limit: u32) -> (Self, u32) {
                $remove(self, factor, limit)
            }

            #[inline]
            fn multiply(self, factor: DecimalFactor, count: u32) -> Option<Self> {
                Some(match factor {
                    DecimalFactor::Two => self.wrapping_shl(count),
                    DecimalFactor::Five => self.wrapping_mul((5 as Self).wrapping_pow(count)),
                })
            }
        }
    };
}

scalar_division!(u64, small_power10, remove_u64_factors);
scalar_division!(u128, power10_u128, remove_u128_factors);

impl DivisionCoefficient for Uint256 {
    const BITS: u32 = 256;

    fn div_rem(self, divisor: Self) -> Result<(Self, Self), CompactDivisionError> {
        Ok(fixed_scaled_div_rem(self, checked_divisor(divisor)?))
    }

    fn scaled_div_rem(
        self,
        divisor: Self,
        shift: i128,
    ) -> Result<(Self, Self, i128), CompactDivisionError> {
        let denominator = checked_divisor(divisor)?;
        let (mut q, mut r) = fixed_scaled_div_rem(self, denominator);
        let mut places_left = shift;
        while places_left > 0 && !r.is_zero() {
            let mut places = places_left.min(i128::from(POWER10_CHUNK_DIGITS)) as u32;
            let [a, b, c, d] = r.0;
            let mut scaled = [a, b, c, d, 0];
            scale_words(
                &mut scaled,
                crate::payload::integer_words(&r.0),
                u64::from(places),
            );
            let ([mut digits, ..], next) = fixed_limb_div_rem(scaled, denominator);
            if next.is_zero() {
                let (stripped, removed) = strip_word_trailing_zeros(digits);
                digits = stripped;
                places -= removed;
            }
            if crate::radix_carry::multiply_add(&mut q.0, small_power10(places), digits) != 0 {
                return Err(CompactDivisionError::Unrepresentable);
            }
            r = next;
            places_left -= i128::from(places);
        }

        Ok((q, r, places_left))
    }

    fn midpoint(self, divisor: Self) -> Ordering {
        let complement = divisor.wrapping_sub(self);
        crate::payload::compare_equal_width(&self.0, &complement.0)
    }

    fn automatic_fits(self, increment: bool) -> bool {
        crate::round::automatic_coefficient_fits(&self.0, increment)
    }

    fn valuation(self, factor: DecimalFactor) -> (Self, u32) {
        if let [_, _, 0, 0] = self.0 {
            return self.remove_factor(factor, Self::BITS - 1);
        }
        let (residual, count) = factor_valuation(NonzeroDivisor(self), factor);
        (residual.value(), count)
    }

    fn remove_factor(self, factor: DecimalFactor, limit: u32) -> (Self, u32) {
        if limit == 0 {
            return (self, 0);
        }
        match self.0 {
            [word, 0, 0, 0] => {
                let (coefficient, count) = word.remove_factor(factor, limit);
                (coefficient.into_wide(), count)
            }
            [_, _, 0, 0] => {
                let (coefficient, count) = self.low_double_word().remove_factor(factor, limit);
                (coefficient.into_wide(), count)
            }
            _ => remove_factors(self, factor, u64::from(limit)),
        }
    }

    fn multiply(self, factor: DecimalFactor, count: u32) -> Option<Self> {
        multiply_factor(
            self,
            match factor {
                DecimalFactor::Two => 2,
                DecimalFactor::Five => 5,
            },
            count,
        )
    }
}

struct QuantumQuotient<W> {
    coefficient: W,
    exponent: i128,
    midpoint: Ordering,
    inexact: bool,
}

#[inline]
fn quantum_quotient<W: DivisionCoefficient>(
    numerator: W,
    denominator: W,
    delta: i128,
    quantum: i128,
) -> Result<QuantumQuotient<W>, CompactDivisionError> {
    let shift = delta - quantum;
    if shift < 0 {
        let (q, r) = numerator.div_rem(denominator)?;
        let (coefficient, dropped) = q.discard((-shift) as u128);
        return Ok(QuantumQuotient {
            coefficient,
            exponent: quantum,
            midpoint: dropped.midpoint(!r.is_zero()),
            inexact: dropped.nonzero() || !r.is_zero(),
        });
    }
    let (coefficient, remainder, places_left) = numerator.scaled_div_rem(denominator, shift)?;
    Ok(QuantumQuotient {
        coefficient,
        exponent: quantum + places_left,
        midpoint: remainder.midpoint(denominator),
        inexact: !remainder.is_zero(),
    })
}

#[inline]
fn result<W: DivisionCoefficient>(
    coefficient: W,
    exponent: i128,
    negative: bool,
) -> Result<ExactDecimal, CompactDivisionError> {
    normalize(coefficient, exponent, negative).map_err(|_| CompactDivisionError::Unrepresentable)
}

#[derive(Clone, Copy)]
enum QuantumRounding {
    TowardZero,
    AwayFromZero,
    HalfEven,
}

#[inline]
fn finish_rounded_quantum<W: DivisionCoefficient>(
    value: QuantumQuotient<W>,
    mode: QuantumRounding,
    negative: bool,
) -> Result<ExactDecimal, CompactDivisionError> {
    let mut q = value.coefficient;
    let exponent = value.exponent;
    let increment = value.inexact
        && match mode {
            QuantumRounding::TowardZero => false,
            QuantumRounding::AwayFromZero => true,
            QuantumRounding::HalfEven => crate::round::half_even_increment(
                matches!(value.midpoint, Ordering::Greater),
                matches!(value.midpoint, Ordering::Equal),
                q.is_odd(),
            ),
        };
    if value.inexact && matches!(mode, QuantumRounding::HalfEven) && !q.automatic_fits(increment) {
        return Err(CompactDivisionError::Unrepresentable);
    }
    if increment {
        let (incremented, carry) = q.add_one();
        if carry {
            return Err(CompactDivisionError::Unrepresentable);
        }
        q = incremented;
    }
    result(q, exponent, negative)
}

#[inline]
fn exact_quotient<W: DivisionCoefficient>(
    numerator: W,
    denominator: W,
    delta: i128,
    negative: bool,
) -> Result<ExactDecimal, CompactDivisionError> {
    let (n, numerator_tens) = numerator.strip_padding(u64::MAX);
    let (d, denominator_tens) = denominator.strip_padding(u64::MAX);
    let (d, twos) = d.valuation(DecimalFactor::Two);
    let (residual, fives) = d.valuation(DecimalFactor::Five);
    let exponent = delta + i128::from(numerator_tens) - i128::from(denominator_tens);
    let width = if W::BITS == u64::BITS {
        Width::Word
    } else {
        let numerator_bits = n.bit_len();
        if numerator_bits > u128::BITS {
            Width::EightWords
        } else {
            Width::for_bits(numerator_bits.max(residual.bit_len()))
        }
    };
    match width {
        Width::Word => reduce_and_complete(
            n.low_word(),
            residual.low_word(),
            twos,
            fives,
            exponent,
            negative,
        ),
        Width::DoubleWord => reduce_and_complete(
            n.low_double_word(),
            residual.low_double_word(),
            twos,
            fives,
            exponent,
            negative,
        ),
        Width::EightWords => reduce_and_complete(
            n.into_wide(),
            residual.into_wide(),
            twos,
            fives,
            exponent,
            negative,
        ),
    }
}

#[inline]
fn reduce_and_complete<W: DivisionCoefficient>(
    n: W,
    residual: W,
    twos: u32,
    fives: u32,
    exponent: i128,
    negative: bool,
) -> Result<ExactDecimal, CompactDivisionError> {
    // A decimal can absorb powers of two and five but no other prime
    // factor of the divisor. One quotient/remainder by the residual
    // coprime-to-ten part decides exact termination, without a GCD pass.
    let (n, remainder) = n.div_rem(residual)?;
    if !remainder.is_zero() {
        return Err(CompactDivisionError::NonTerminating);
    }
    let (n, cancelled_twos) = n.remove_factor(DecimalFactor::Two, twos);
    let (n, cancelled_fives) = n.remove_factor(DecimalFactor::Five, fives);
    let twos = twos - cancelled_twos;
    let fives = fives - cancelled_fives;
    let places = twos.max(fives);
    let exponent = exponent - i128::from(places);

    // The reduced numerator is coprime to the remaining denominator.
    if places == 0 {
        return reduced_quotient_result(n, exponent, negative);
    }
    let (factor, count, growth) = if twos > fives {
        let count = twos - fives;
        (DecimalFactor::Five, count, 1 + (count * 137) / 59)
    } else {
        let count = fives - twos;
        (DecimalFactor::Two, count, count)
    };
    match Width::for_bits(n.bit_len() + growth) {
        Width::Word => finish_exact(n.low_word(), factor, count, exponent, negative),
        Width::DoubleWord => finish_exact(n.low_double_word(), factor, count, exponent, negative),
        Width::EightWords => finish_exact(n.into_wide(), factor, count, exponent, negative),
    }
}

#[inline]
fn finish_exact<W: DivisionCoefficient>(
    coefficient: W,
    factor: DecimalFactor,
    count: u32,
    exponent: i128,
    negative: bool,
) -> Result<ExactDecimal, CompactDivisionError> {
    let coefficient = coefficient
        .multiply(factor, count)
        .ok_or(CompactDivisionError::Unrepresentable)?;
    reduced_quotient_result(coefficient, exponent, negative)
}

#[inline]
fn reduced_quotient_result<W: DivisionCoefficient>(
    coefficient: W,
    exponent: i128,
    negative: bool,
) -> Result<ExactDecimal, CompactDivisionError> {
    if let Ok(exponent) = i64::try_from(exponent) {
        return Ok(coefficient.into_decimal(exponent, negative));
    }
    if exponent > i128::from(i64::MAX) {
        return result(coefficient, exponent, negative);
    }
    Err(CompactDivisionError::Unrepresentable)
}

pub fn divide_fixed(
    a: ExactDecimalRef<'_>,
    b: ExactDecimalRef<'_>,
    kind: CompactDivisionKind,
) -> Result<ExactDecimal, CompactDivisionError> {
    if b.is_zero() {
        return Err(CompactDivisionError::ZeroDivisor);
    }
    if a.is_zero() {
        return Ok(ExactDecimal::ZERO);
    }

    let (n, ae, an) = a.parts();
    let (d, be, bn) = b.parts();
    let negative = an != bn;
    let delta = i128::from(ae) - i128::from(be);
    let (quantum, rounding) = match kind {
        CompactDivisionKind::Exact => {
            return match n.len().max(d.len()) {
                1 => exact_quotient(u64::read(n), u64::read(d), delta, negative),
                2 => exact_quotient(u128::read(n), u128::read(d), delta, negative),
                _ => exact_quotient(Uint256::read(n), Uint256::read(d), delta, negative),
            };
        }
        CompactDivisionKind::Floor if negative => (0, QuantumRounding::AwayFromZero),
        CompactDivisionKind::Ceil if !negative => (0, QuantumRounding::AwayFromZero),
        CompactDivisionKind::Floor | CompactDivisionKind::Ceil => (0, QuantumRounding::TowardZero),
        CompactDivisionKind::HalfEven(scale) => {
            (-i128::from(scale.get()), QuantumRounding::HalfEven)
        }
    };
    let shift = delta - quantum;
    let width = if shift <= i128::from(MAX_POWER10_SHIFT) {
        let scaled_bits = scaled_bit_bound(a.bit_len(), shift.max(0) as usize);
        Width::for_bits(scaled_bits.max(b.bit_len()))
    } else {
        Width::EightWords
    };
    match width {
        Width::Word => rounded(
            u64::read(n),
            u64::read(d),
            delta,
            quantum,
            rounding,
            negative,
        ),
        Width::DoubleWord => rounded(
            u128::read(n),
            u128::read(d),
            delta,
            quantum,
            rounding,
            negative,
        ),
        Width::EightWords => rounded(
            Uint256::read(n),
            Uint256::read(d),
            delta,
            quantum,
            rounding,
            negative,
        ),
    }
}

#[inline]
fn rounded<W: DivisionCoefficient>(
    numerator: W,
    denominator: W,
    delta: i128,
    quantum: i128,
    mode: QuantumRounding,
    negative: bool,
) -> Result<ExactDecimal, CompactDivisionError> {
    finish_rounded_quantum(
        quantum_quotient(numerator, denominator, delta, quantum)?,
        mode,
        negative,
    )
}

#[cfg(kani)]
mod quantum_quotient_checks;

#[cfg(test)]
mod premises_native;

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{DecimalScale, fixed_exact::FixedExactDecimal, test_support::decimal_limbs};

    fn decimal_words(text: &str) -> [u64; 4] {
        let words = decimal_limbs(text);
        crate::payload::read_uint256(&words).0
    }

    #[test]
    fn scaled_quotient_crosses_scalar_widths() {
        let denominator = number([3, 0, 0, 0], 0, false);
        let kind = CompactDivisionKind::HalfEven(DecimalScale::new(0).unwrap());
        for (n, expected, e) in [
            ("1152921504606846975", "384307168202282325", 1),
            ("1152921504606846976", "3843071682022823253", 0),
            (
                "21267647932558653966460912964485513215",
                "7089215977519551322153637654828504405",
                1,
            ),
            (
                "21267647932558653966460912964485513216",
                "70892159775195513221536376548285044053",
                0,
            ),
        ] {
            let numerator = number(decimal_words(n), 1, false);
            assert_eq!(
                divide(&numerator, &denominator, kind),
                Ok((decimal_words(expected), e, false)),
                "{n} * 10 / 3"
            );
        }
    }

    #[test]
    fn exact_completion_crosses_scalar_widths() {
        let one = number([1, 0, 0, 0], 0, false);
        for (power, five_power) in [
            (27, "7450580596923828125"),
            (28, "37252902984619140625"),
            (54, "55511151231257827021181583404541015625"),
            (56, "1387778780781445675529539585113525390625"),
        ] {
            let divisor = number([1 << power, 0, 0, 0], 0, false);
            assert_eq!(
                divide(&one, &divisor, CompactDivisionKind::Exact),
                Ok((decimal_words(five_power), -power, false))
            );
        }
    }

    #[test]
    fn terminating_quotient_keeps_the_canonical_exponent_and_sign() {
        let kind = CompactDivisionKind::HalfEven(DecimalScale::new(19).unwrap());
        let eight = number([8, 0, 0, 0], 0, false);
        let one = number([1, 0, 0, 0], 0, true);
        assert_eq!(divide(&one, &eight, kind), Ok(([125, 0, 0, 0], -3, true)));

        let upper = number([1, 0, 0, 0], i64::MAX, false);
        let shifted_eight = number([8, 0, 0, 0], -4, false);
        let expected = Ok(([1250, 0, 0, 0], i64::MAX, false));
        assert_eq!(divide(&upper, &shifted_eight, kind), expected);
        assert_eq!(
            divide(&upper, &shifted_eight, CompactDivisionKind::Exact),
            expected
        );

        let zero = number([0; 4], i64::MAX, true);
        assert_eq!(divide(&zero, &eight, kind), Ok(([0; 4], 0, false)));
        assert_eq!(
            divide(&zero, &zero, kind),
            Err(CompactDivisionError::ZeroDivisor)
        );
    }

    #[test]
    fn exact_full_width_and_inexact_carry_at_automatic_bound() {
        let numerator = 10u128.pow(38) - 1;
        let words = [numerator as u64, (numerator >> 64) as u64, 0, 0];
        let exact = divide_fixed(
            number(words, 0, false).as_operand(),
            number([1, 0, 0, 0], 0, false).as_operand(),
            CompactDivisionKind::Exact,
        )
        .unwrap()
        .into_fixed();
        assert_eq!(exact.coefficient.0, words);

        // Python integer divmod independently gives round_half_even(
        // 10^153 / (10^77 + 1)) = 10^76. The chunk loop advances all
        // 153 decimal places: the denominator has no factors in common
        // with ten, so the remainder never vanishes, and the prefix
        // never exceeds the coefficient domain.
        let divisor = number(
            [
                1,
                0xaa987b6e6fd2a000,
                0x49ef0eb713f39ebe,
                0xdd15fe86affad912,
            ],
            0,
            false,
        );
        let mode = CompactDivisionKind::HalfEven(crate::DecimalScale::new(38).unwrap());
        assert_eq!(
            divide_fixed(
                number([1, 0, 0, 0], 115, false).as_operand(),
                divisor.as_operand(),
                mode
            )
            .err(),
            Some(CompactDivisionError::Unrepresentable)
        );
    }

    fn number(words: [u64; 4], exponent: i64, negative: bool) -> FixedExactDecimal {
        FixedExactDecimal {
            coefficient: Uint256(words),
            exponent,
            negative,
        }
    }

    fn divide(
        left: &FixedExactDecimal,
        right: &FixedExactDecimal,
        kind: CompactDivisionKind,
    ) -> Result<([u64; 4], i64, bool), CompactDivisionError> {
        divide_fixed(left.as_operand(), right.as_operand(), kind).map(|v| {
            let v = v.into_fixed();
            (v.coefficient.0, v.exponent, v.negative)
        })
    }

    // 15/9 × 10^-1 reduces to 1/6 with denominator 2 × 3; no finite
    // decimal.
    #[test]
    fn cancels_a_shared_four_word_factor_before_decimal_classification() {
        use CompactDivisionKind::Exact;
        // Both coefficients share 2^192. Remaining ratios are 5/2 and 5/3.
        let numerator = number([0, 0, 0, 15], 2, true);
        let finite = number([0, 0, 0, 6], 3, false);
        let repeating = number([0, 0, 0, 9], 3, false);
        assert_eq!(
            divide(&numerator, &finite, Exact),
            Ok(([25, 0, 0, 0], -2, true))
        );
        assert_eq!(
            divide(&numerator, &repeating, Exact),
            Err(CompactDivisionError::NonTerminating)
        );
    }

    // Finite result exact; normalize factors then apply 256-bit bound.
    #[test]
    fn finite_result_may_need_all_four_words_or_exceed_them() {
        use CompactDivisionKind::Exact;
        let one = number([1, 0, 0, 0], 0, false);
        let two_to_100 = number([0, 1 << 36, 0, 0], 0, false);
        let expected = [
            0xcaab24308a82e8f1,
            0xbf38ace408e211a7,
            0x37ceb0b2784c4ce0,
            0x000001249ad2594c,
        ];
        // Independent exact integer oracle: 1/2^100 = 5^100 * 10^-100.
        assert_eq!(
            divide(&one, &two_to_100, Exact),
            Ok((expected, -100, false))
        );
        // 1/2^200 = 5^200 × 10^-200. The coefficient needs 465 bits
        // and ends in 5, so no decimal exponent shift reduces its width.
        let two_to_200 = number([0, 0, 0, 1 << 8], 0, false);
        assert_eq!(
            divide(&one, &two_to_200, Exact),
            Err(CompactDivisionError::Unrepresentable)
        );
        let largest = number([u64::MAX; 4], 0, false);
        assert_eq!(divide(&largest, &one, Exact), Ok(([u64::MAX; 4], 0, false)));
    }

    #[test]
    fn rounded_wide_quotient_uses_exact_midpoint_and_value_sign() {
        use CompactDivisionKind::{Ceil, Floor, HalfEven};
        let denominator = number([0, 0, 2, 0], 0, false);
        for (coefficient, even) in [(5, 2), (7, 4)] {
            let positive = number([0, 0, coefficient, 0], 0, false);
            let negative = number([0, 0, coefficient, 0], 0, true);
            assert_eq!(
                divide(
                    &positive,
                    &denominator,
                    HalfEven(DecimalScale::new(0).unwrap())
                ),
                Ok(([even, 0, 0, 0], 0, false))
            );
            assert_eq!(
                divide(
                    &negative,
                    &denominator,
                    HalfEven(DecimalScale::new(0).unwrap())
                ),
                Ok(([even, 0, 0, 0], 0, true))
            );
            assert_eq!(
                divide(&negative, &denominator, Floor),
                Ok(([coefficient / 2 + 1, 0, 0, 0], 0, true))
            );
            assert_eq!(
                divide(&negative, &denominator, Ceil),
                Ok(([coefficient / 2, 0, 0, 0], 0, true))
            );
        }
    }

    // Tested refusal must be after half-even result is determined, not
    // scale scratch size; fixtures contrast successful narrower quotient.
    #[test]
    fn rounded_scaling_does_not_require_a_wider_temporary() {
        use CompactDivisionKind::HalfEven;
        // ((2^255+19)*10^77)/(2^255-1) rounds up to (10^77+35).
        let high = number(
            [
                0x0000000000000013,
                0x0000000000000000,
                0x0000000000000000,
                0x8000000000000000,
            ],
            39,
            false,
        );
        let divisor = number(
            [
                0xffffffffffffffff,
                0xffffffffffffffff,
                0xffffffffffffffff,
                0x7fffffffffffffff,
            ],
            0,
            false,
        );
        let mode = HalfEven(DecimalScale::new(38).unwrap());
        assert_eq!(
            divide(&high, &divisor, mode),
            Err(CompactDivisionError::Unrepresentable)
        );
        let below = FixedExactDecimal {
            exponent: 37,
            ..high
        };
        assert_eq!(
            divide(&below, &divisor, mode),
            Ok(([1, 0, 0, 0], 37, false))
        );
        // At exponent 40 the rounded tick is 10^78 + 345: 260 bits,
        // ending in 5. No exact removal of decimal padding can rescue it.
        let too_large = number(
            [
                0x0000000000000013,
                0x0000000000000000,
                0x0000000000000000,
                0x8000000000000000,
            ],
            40,
            false,
        );
        assert_eq!(
            divide(
                &too_large,
                &divisor,
                HalfEven(DecimalScale::new(38).unwrap())
            ),
            Err(CompactDivisionError::Unrepresentable)
        );

        // The scaled divisor 10*2^253 is 257 bits. At the mathematical
        // midpoint, a one-bit residue chooses whether the result is 0 or 1.
        let denominator = number([0, 0, 0, 1 << 61], 0, false);
        for (words, expected) in [
            ([u64::MAX, u64::MAX, u64::MAX, (5 << 61) - 1], 0),
            ([0, 0, 0, 5 << 61], 0),
            ([1, 0, 0, 5 << 61], 1),
        ] {
            for negative in [false, true] {
                let numerator = number(words, -1, negative);
                assert_eq!(
                    divide(
                        &numerator,
                        &denominator,
                        HalfEven(DecimalScale::new(0).unwrap())
                    ),
                    Ok(([expected, 0, 0, 0], 0, negative && expected != 0))
                );
            }
        }
    }

    #[test]
    fn exact_division_rejects_both_unrepresentable_directions_without_rounding() {
        use CompactDivisionKind::Exact;
        let huge = number([0, 0, 1, 0], i64::MAX, false);
        let tiny = number([0, 0, 1, 0], i64::MIN, false);
        let zero = number([0; 4], 0, true);
        // at the highest permitted exponent the quotient's
        // coefficient still exceeds 256 bits.
        assert_eq!(
            divide(&huge, &tiny, Exact),
            Err(CompactDivisionError::Unrepresentable)
        );
        // the quotient coefficient is 1, but its exponent
        // cannot be stored. It has the same failure as the upper bound.
        assert_eq!(
            divide(&tiny, &huge, Exact),
            Err(CompactDivisionError::Unrepresentable)
        );
        assert_eq!(divide(&zero, &tiny, Exact), Ok(([0; 4], 0, false)));
        // the nonzero dividend has no quotient by zero.
        assert_eq!(
            divide(&huge, &zero, Exact),
            Err(CompactDivisionError::ZeroDivisor)
        );
    }
    #[test]
    fn overwide_digits_are_rejected_even_when_rounding_creates_zeroes() {
        use CompactDivisionError::Unrepresentable;
        use CompactDivisionKind::{Ceil, Floor, HalfEven};
        let num = number([1, 0, 0, 0], 60, false);
        let carry = number([1, 0, 0, 0], 61, false);
        let carry_integer = number([1, 0, 0, 0], 80, false);
        for (input, divisor) in [(num, 21), (carry, 118)] {
            let divisor = number([divisor, 0, 0, 0], 0, false);
            assert_eq!(
                divide(&input, &divisor, HalfEven(DecimalScale::new(19).unwrap())),
                Err(Unrepresentable)
            );
            for negative in [false, true] {
                let integer = number([1, 0, 0, 0], input.exponent + 19, negative);
                for mode in [Floor, Ceil] {
                    assert_eq!(divide(&integer, &divisor, mode), Err(Unrepresentable));
                }
            }
        }
        // Independent divmod + half-even gives widths 258, 259, 259
        // and final decimal digits 6, 1, 7 respectively. None can be stripped.
        for (input, divisor) in [(&num, 23), (&carry, 117), (&carry, 119)] {
            let divisor = number([divisor, 0, 0, 0], 0, false);
            assert_eq!(
                divide(input, &divisor, HalfEven(DecimalScale::new(19).unwrap())),
                Err(Unrepresentable)
            );
        }
        // Exact directional powers of ten also need no materialized suffix.
        let one = number([1, 0, 0, 0], 0, false);
        assert_eq!(
            divide(&carry_integer, &one, Floor),
            Ok(([1, 0, 0, 0], 80, false))
        );
        assert_eq!(
            divide(&carry_integer, &one, Ceil),
            Ok(([1, 0, 0, 0], 80, false))
        );
    }

    #[test]
    fn terminating_chunk_fits_after_removing_decimal_padding() {
        // (2^252 + 1) / 2 = (5 * 2^252 + 5) * 10^-1.
        let numerator = number([1, 0, 0, 1 << 60], 0, false);
        let mode = CompactDivisionKind::HalfEven(DecimalScale::new(19).unwrap());
        assert_eq!(
            divide(&numerator, &number([2, 0, 0, 0], 0, false), mode),
            Ok(([5, 0, 0, 5 << 60], -1, false))
        );

        // The remainder of (2^252 + 1) * 10^19 divided by 3 is 2.
        // Its truncated coefficient at 10^-19 exceeds 2^256 - 1.
        assert_eq!(
            divide(&numerator, &number([3, 0, 0, 0], 0, false), mode),
            Err(CompactDivisionError::Unrepresentable)
        );
    }

    #[test]
    fn rounded_quotient_preserves_exact_exponents_without_padding() {
        use CompactDivisionKind::HalfEven;
        let one_at = |exponent| number([1, 0, 0, 0], exponent, false);
        let eight = number([8, 0, 0, 0], 0, false);
        assert_eq!(
            divide(
                &one_at(1000),
                &eight,
                HalfEven(DecimalScale::new(38).unwrap())
            ),
            Ok(([125, 0, 0, 0], 997, false))
        );
        let one = one_at(0);
        for mode in [
            CompactDivisionKind::Exact,
            CompactDivisionKind::Floor,
            CompactDivisionKind::Ceil,
            HalfEven(DecimalScale::new(38).unwrap()),
        ] {
            for input in [
                number([10, 0, 0, 0], i64::MAX, false),
                number([100, 0, 0, 0], i64::MAX - 1, false),
            ] {
                assert_eq!(
                    divide(&input, &one, mode),
                    Ok(([10, 0, 0, 0], i64::MAX, false))
                );
            }
            assert_eq!(
                divide(&one_at(i64::MAX), &one_at(-1), mode),
                Ok(([10, 0, 0, 0], i64::MAX, false)),
            );
        }
        assert_eq!(
            divide(
                &one_at(i64::MIN),
                &one_at(i64::MAX),
                HalfEven(DecimalScale::new(38).unwrap())
            ),
            Ok(([0; 4], 0, false))
        );
    }

    #[test]
    fn fully_discarded_nonzero_value_still_rounds_in_the_signed_direction() {
        use CompactDivisionKind::{Ceil, Floor, HalfEven};
        let divisor = number([1, 0, 0, 0], 0, false);
        let max = [u64::MAX; 4];
        // Even the largest 256-bit coefficient is less than 10^78.
        // After moving the point by 79 places, the value is below 0.1
        // in the integer quantum but still nonzero.
        for exponent in [-79, i64::MIN] {
            let positive = number(max, exponent, false);
            let negative = number(max, exponent, true);
            assert_eq!(
                divide(&positive, &divisor, HalfEven(DecimalScale::new(0).unwrap())),
                Ok(([0; 4], 0, false))
            );
            assert_eq!(
                divide(&negative, &divisor, HalfEven(DecimalScale::new(0).unwrap())),
                Ok(([0; 4], 0, false))
            );
            assert_eq!(
                divide(&positive, &divisor, Ceil),
                Ok(([1, 0, 0, 0], 0, false))
            );
            assert_eq!(
                divide(&negative, &divisor, Floor),
                Ok(([1, 0, 0, 0], 0, true))
            );
        }
    }

    #[test]
    fn sticky_from_the_same_remainder_breaks_a_scaled_down_tie() {
        use CompactDivisionKind::HalfEven;
        let divisor = number([4, 0, 0, 0], 0, false);
        for (input, expected) in [(99, 2), (100, 2), (101, 3), (140, 4)] {
            for negative in [false, true] {
                let numerator = number([input, 0, 0, 0], -1, negative);
                assert_eq!(
                    divide(
                        &numerator,
                        &divisor,
                        HalfEven(DecimalScale::new(0).unwrap())
                    ),
                    Ok(([expected, 0, 0, 0], 0, negative))
                );
            }
        }
    }
}
