// SPDX-License-Identifier: Apache-2.0

use super::{
    CompactDivisionError, CompactDivisionKind, NonzeroDivisor, fixed_limb_div_rem,
    fixed_scaled_div_rem,
};
use crate::{
    Uint256,
    decimal_factors::{DecimalFactor, remove_factors, strip_word_trailing_zeros},
    decimal_limb::{POWER10_CHUNK_DIGITS, scale_words, small_power10},
    fixed_exact::FixedExactDecimal,
};
use core::cmp::Ordering;

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
const ZERO: Uint256 = Uint256([0, 0, 0, 0]);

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

struct QuantumQuotient {
    coefficient: Uint256,
    exponent: i128,
    midpoint: Ordering,
    inexact: bool,
}

fn quantum_quotient(
    numerator: Uint256,
    denominator: NonzeroDivisor,
    delta: i128,
    quantum: i128,
) -> Result<QuantumQuotient, CompactDivisionError> {
    let shift = delta - quantum;
    let divisor = denominator.0;

    let (mut q, mut r) = fixed_scaled_div_rem(numerator, denominator);
    if shift < 0 {
        let dropped = crate::decimal_discard::discard(&mut q.0, (-shift) as u128);
        return Ok(QuantumQuotient {
            coefficient: q,
            exponent: quantum,
            midpoint: dropped.midpoint(!r.is_zero()),
            inexact: dropped.nonzero() || !r.is_zero(),
        });
    }
    let mut place = delta;
    while place > quantum && !r.is_zero() {
        let mut places = (place - quantum).min(i128::from(POWER10_CHUNK_DIGITS)) as u32;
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
        place -= i128::from(places);
    }

    let complement = divisor.wrapping_sub(r);
    let midpoint = crate::payload::compare_equal_width(&r.0, &complement.0);
    Ok(QuantumQuotient {
        coefficient: q,
        exponent: place,
        midpoint,
        inexact: !r.is_zero(),
    })
}

fn result(
    coefficient: Uint256,
    exponent: i128,
    negative: bool,
) -> Result<FixedExactDecimal, CompactDivisionError> {
    use crate::fixed_exact::normalize_fixed;
    normalize_fixed(coefficient, exponent, negative)
        .map_err(|_| CompactDivisionError::Unrepresentable)
}

#[derive(Clone, Copy)]
enum QuantumRounding {
    TowardZero,
    AwayFromZero,
    HalfEven,
}

fn finish_rounded_quantum(
    value: QuantumQuotient,
    mode: QuantumRounding,
    negative: bool,
) -> Result<FixedExactDecimal, CompactDivisionError> {
    let mut q = value.coefficient;
    let exponent = value.exponent;
    let increment = value.inexact
        && match mode {
            QuantumRounding::TowardZero => false,
            QuantumRounding::AwayFromZero => true,
            QuantumRounding::HalfEven => crate::round::half_even_increment(
                matches!(value.midpoint, Ordering::Greater),
                matches!(value.midpoint, Ordering::Equal),
                q.0[0] & 1 != 0,
            ),
        };
    if value.inexact
        && matches!(mode, QuantumRounding::HalfEven)
        && !crate::round::automatic_coefficient_fits(&q.0, increment)
    {
        return Err(CompactDivisionError::Unrepresentable);
    }
    if increment && crate::radix_carry::add_one(&mut q.0) {
        return Err(CompactDivisionError::Unrepresentable);
    }
    result(q, exponent, negative)
}

fn exact_quotient(
    numerator: Uint256,
    denominator: NonzeroDivisor,
    delta: i128,
    negative: bool,
) -> Result<FixedExactDecimal, CompactDivisionError> {
    let (n, numerator_tens) = numerator.remove_decimal_padding(u64::MAX);
    let (d, denominator_tens) = denominator.value().remove_decimal_padding(u64::MAX);
    let (d, twos) = factor_valuation(NonzeroDivisor(d), DecimalFactor::Two);
    let (residual, fives) = factor_valuation(d, DecimalFactor::Five);
    // A decimal can absorb powers of two and five but no other prime
    // factor of the divisor. One quotient/remainder by the residual
    // coprime-to-ten part decides exact termination, without a GCD pass.
    let (n, remainder) = fixed_scaled_div_rem(n, residual);
    if !remainder.is_zero() {
        return Err(CompactDivisionError::NonTerminating);
    }
    let (n, cancelled_twos) = remove_factors(n, DecimalFactor::Two, u64::from(twos));
    let (n, cancelled_fives) = remove_factors(n, DecimalFactor::Five, u64::from(fives));
    let twos = twos - cancelled_twos;
    let fives = fives - cancelled_fives;

    // Only one factor is missing. The reduced numerator is coprime to
    // the remaining denominator, so this cannot introduce a trailing zero.
    let places = twos.max(fives);
    let coefficient = multiply_factor(n, 2, places - twos)
        .and_then(|n| multiply_factor(n, 5, places - fives))
        .ok_or(CompactDivisionError::Unrepresentable)?;
    let exponent =
        delta + i128::from(numerator_tens) - i128::from(denominator_tens) - i128::from(places);

    result(coefficient, exponent, negative)
}

pub fn divide_fixed(
    a: FixedExactDecimal,
    b: FixedExactDecimal,
    kind: CompactDivisionKind,
) -> Result<FixedExactDecimal, CompactDivisionError> {
    let denominator = checked_divisor(b.coefficient)?;
    if a.coefficient.is_zero() {
        return result(ZERO, 0, false);
    }

    let negative = a.negative != b.negative;
    let delta = i128::from(a.exponent) - i128::from(b.exponent);
    let (quantum, rounding) = match kind {
        CompactDivisionKind::Exact => {
            return exact_quotient(a.coefficient, denominator, delta, negative);
        }
        CompactDivisionKind::Floor if negative => (0, QuantumRounding::AwayFromZero),
        CompactDivisionKind::Ceil if !negative => (0, QuantumRounding::AwayFromZero),
        CompactDivisionKind::Floor | CompactDivisionKind::Ceil => (0, QuantumRounding::TowardZero),
        CompactDivisionKind::HalfEven(scale) => {
            (-i128::from(scale.get()), QuantumRounding::HalfEven)
        }
    };

    let value = quantum_quotient(a.coefficient, denominator, delta, quantum)?;
    finish_rounded_quantum(value, rounding, negative)
}

#[cfg(kani)]
mod quantum_quotient_checks;

#[cfg(test)]
mod premises_native;

#[cfg(test)]
mod tests {
    use super::*;
    use crate::DecimalScale;

    #[test]
    fn exact_full_width_and_inexact_carry_at_automatic_bound() {
        let numerator = 10u128.pow(38) - 1;
        let words = [numerator as u64, (numerator >> 64) as u64, 0, 0];
        let exact = divide_fixed(
            number(words, 0, false),
            number([1, 0, 0, 0], 0, false),
            CompactDivisionKind::Exact,
        )
        .unwrap();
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
            divide_fixed(number([1, 0, 0, 0], 115, false), divisor, mode).err(),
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
        divide_fixed(*left, *right, kind).map(|v| (v.coefficient.0, v.exponent, v.negative))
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
