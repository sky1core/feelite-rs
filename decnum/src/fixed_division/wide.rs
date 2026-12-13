// SPDX-License-Identifier: Apache-2.0

use super::{CompactDivisionError, CompactDivisionKind, NonzeroDivisor, fixed_scaled_div_rem};
use crate::{
    Uint256,
    decimal_factors::{DecimalFactor, remove_factors},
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

fn factor_valuation(value: NonzeroDivisor, factor: DecimalFactor) -> (NonzeroDivisor, u32) {
    let (reduced, count) = remove_factors(value.0, factor, 255);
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

/// Return the next base-ten digit and remainder without materializing the
/// possibly 260-bit product 10*r. On every iteration acc,r < divisor.
fn decimal_step(remainder: Uint256, divisor: Uint256) -> (u64, Uint256) {
    let complement = divisor.wrapping_sub(remainder);
    let mut acc = Uint256([0; 4]);
    let mut digit = 0;

    for _ in 0..10 {
        if crate::payload::compare_equal_width(&acc.0, &complement.0).is_lt() {
            // acc < divisor-r implies acc+r < divisor, hence no carry.
            acc = acc.add_with_status(remainder).0;
        } else {
            acc = acc.wrapping_sub(complement);
            digit += 1;
        }
    }

    (digit, acc)
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy)]
enum RetainedTail {
    Zeroes,
    Nines,
}

#[cfg(verus_keep_ghost)]
verus! {
    use crate::big_decimal::power10;

    // A compressed tail token stands for all positions after the last stored
    // digit; it does not establish the producer's loop invariant by itself.
    closed spec fn represents_digits(saved: RetainedTail, places: nat, tail: int) -> bool {
        places > 0 && if saved is Zeroes { tail == 0 } else { tail + 1 == power10(places) }
    }

    proof fn retained_tail_arithmetic(saved: RetainedTail, places: nat, tail: int, bump: int)
        requires represents_digits(saved, places, tail), 0 <= bump <= 1,
        ensures
            tail / power10((places - 1) as nat) == if saved is Zeroes { 0int } else { 9int },
            ((tail + bump) % power10(places) == 0) == ((saved is Nines) == (bump == 1)),
            0 <= tail < power10(places),
            (tail + bump) % power10(places) == tail + bump
                - if tail + bump == power10(places) { power10(places) } else { 0int },
    {
        use crate::big_decimal::{power_monotone, power_step, power_zero};
        use vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse;
        reveal(represents_digits);
        let lower_places = (places - 1) as nat;
        let unit = power10(lower_places);
        let modulus = power10(places);
        power_zero();
        power_monotone(0, lower_places);
        power_step(lower_places);
        if saved is Zeroes {
            lemma_fundamental_div_mod_converse(tail, unit, 0, 0);
            lemma_fundamental_div_mod_converse(tail + bump, modulus, 0, bump);
        } else {
            lemma_fundamental_div_mod_converse(tail, unit, 9, unit - 1);
            if bump == 1 {
                lemma_fundamental_div_mod_converse(tail + bump, modulus, 1, 0);
            } else {
                lemma_fundamental_div_mod_converse(tail + bump, modulus, 0, tail);
            }
        }
    }
}

impl RetainedTail {
    #[cfg_attr(verus_keep_ghost, verus_spec(out =>
        ensures forall|places: nat, tail: int|
            #[trigger] represents_digits(self, places, tail)
                ==> out as int == tail / power10((places - 1) as nat),
    ))]
    fn digit(self) -> u64 {
        #[cfg(verus_keep_ghost)]
        proof! {
            assert forall|places: nat, tail: int| #[trigger] represents_digits(self, places, tail) implies
                (if self is Zeroes { 0int } else { 9int }) == tail / power10((places - 1) as nat) by {
                retained_tail_arithmetic(self, places, tail, 0);
            }
        }
        match self {
            Self::Zeroes => 0,
            Self::Nines => 9,
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(out =>
        ensures forall|places: nat, tail: int|
            #[trigger] represents_digits(self, places, tail)
                ==> out == ((tail + if increment { 1int } else { 0int }) % power10(places) == 0),
    ))]
    fn accepts_increment(self, increment: bool) -> bool {
        #[cfg(verus_keep_ghost)]
        proof! {
            assert forall|places: nat, tail: int| #[trigger] represents_digits(self, places, tail) implies
                ((self is Nines) == increment) ==
                    ((tail + if increment { 1int } else { 0int }) % power10(places) == 0) by {
                retained_tail_arithmetic(self, places, tail, if increment { 1int } else { 0int });
            }
        }
        matches!(
            (self, increment),
            (Self::Zeroes, false) | (Self::Nines, true)
        )
    }
}

struct QuantumQuotient {
    coefficient: Uint256,
    exponent: i128,
    midpoint: Ordering,
    inexact: bool,
    tail: Option<RetainedTail>,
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
            tail: None,
        });
    }
    let mut remaining = shift;
    let mut place = delta;
    let mut tail = None;

    while remaining != 0 && !r.is_zero() {
        let (digit, next) = decimal_step(r, divisor);

        match tail {
            Some(saved) if digit == RetainedTail::digit(saved) => {}
            Some(_) => {
                return Err(CompactDivisionError::Unrepresentable);
            }
            None => {
                let (scaled, fits) = q.mul10();
                let appended = if fits {
                    let (value, fits) = scaled.add_with_status(Uint256([digit, 0, 0, 0]));
                    fits.then_some(value)
                } else {
                    None
                };
                if let Some(value) = appended {
                    q = value;
                    place -= 1;
                } else {
                    tail = Some(match digit {
                        0 => RetainedTail::Zeroes,
                        9 => RetainedTail::Nines,
                        _ => {
                            return Err(CompactDivisionError::Unrepresentable);
                        }
                    });
                }
            }
        }
        r = next;
        remaining -= 1;
    }

    if matches!(tail, Some(RetainedTail::Nines)) && remaining != 0 {
        return Err(CompactDivisionError::Unrepresentable);
    }

    let complement = divisor.wrapping_sub(r);
    let midpoint = crate::payload::compare_equal_width(&r.0, &complement.0);
    Ok(QuantumQuotient {
        coefficient: q,
        exponent: place,
        midpoint,
        inexact: !r.is_zero(),
        tail,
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
            QuantumRounding::HalfEven => {
                let odd = match value.tail {
                    Some(RetainedTail::Zeroes) => false,
                    Some(RetainedTail::Nines) => true,
                    None => value.coefficient.0[0] & 1 != 0,
                };
                crate::round::half_even_increment(
                    matches!(value.midpoint, Ordering::Greater),
                    matches!(value.midpoint, Ordering::Equal),
                    odd,
                )
            }
        };
    match value.tail {
        Some(tail) if !tail.accepts_increment(increment) => {
            return Err(CompactDivisionError::Unrepresentable);
        }
        _ => {}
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
    let (n, numerator_tens) = factor_valuation(NonzeroDivisor(numerator), DecimalFactor::Ten);
    let (d, denominator_tens) = factor_valuation(denominator, DecimalFactor::Ten);
    let (d, twos) = factor_valuation(d, DecimalFactor::Two);
    let (residual, fives) = factor_valuation(d, DecimalFactor::Five);
    // A decimal can absorb powers of two and five but no other prime
    // factor of the divisor. One quotient/remainder by the residual
    // coprime-to-ten part decides exact termination, without a GCD pass.
    let (n, remainder) = fixed_scaled_div_rem(n.0, residual);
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
    fn full_width_and_long_stream_divisions_preserve_the_result() {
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
        // 10^153 / (10^77 + 1)) = 10^76. All 153 streamed digits are
        // needed: the denominator has no factors in common with ten, so
        // the remainder never vanishes, and the prefix never exceeds
        // the coefficient domain. Each step has ten four-word rounds.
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
        let rounded = divide_fixed(number([1, 0, 0, 0], 115, false), divisor, mode).unwrap();
        // The 76-place coefficient represents 10^(76-38), so the
        // same integer in the shared canonical storage is (1,38).
        assert_eq!(
            (rounded.coefficient.0, rounded.exponent),
            ([1, 0, 0, 0], 38)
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
        assert_eq!(
            divide(&high, &divisor, HalfEven(DecimalScale::new(38).unwrap())),
            Ok((
                [
                    0x0000000000000023,
                    0xaa987b6e6fd2a000,
                    0x49ef0eb713f39ebe,
                    0xdd15fe86affad912
                ],
                -38,
                false
            ))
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
    // apply the width bound to the
    // mathematical rounded result after stripping exact decimal padding.
    #[test]
    fn rounded_width_is_checked_after_terminal_zero_or_carry_normalization() {
        use CompactDivisionError::Unrepresentable;
        use CompactDivisionKind::{Ceil, Floor, HalfEven};
        let num = number([1, 0, 0, 0], 60, false);
        let divisor = number([21, 0, 0, 0], 0, false);
        let expected = [
            0x30c30c30c30c30c3,
            0x2caa226559d2030c,
            0x90ebbddd46740273,
            0x69476d032f3a7fbf,
        ];
        // 10^79 / 21 has raw floor 259 bits, a trailing zero, and
        // remainder 10. This rounds down to a 255-bit normalized value.
        assert_eq!(
            divide(&num, &divisor, HalfEven(DecimalScale::new(19).unwrap())),
            Ok((expected, -18, false))
        );
        let floor_num = number([1, 0, 0, 0], 79, false);
        let negative_floor_num = number([1, 0, 0, 0], 79, true);
        assert_eq!(
            divide(&floor_num, &divisor, Floor),
            Ok((expected, 1, false))
        );
        // A ceil tick (or the magnitude of negative floor) is the
        // same overwide integer plus one, changing its last digit to 1.
        assert_eq!(divide(&floor_num, &divisor, Ceil), Err(Unrepresentable));
        assert_eq!(
            divide(&negative_floor_num, &divisor, Ceil),
            Ok((expected, 1, true))
        );
        assert_eq!(
            divide(&negative_floor_num, &divisor, Floor),
            Err(Unrepresentable)
        );
        // 10^80 / 118 has an overwide floor ending in 9; remainder 78
        // rounds it upward, creating the trailing zero without materialization.
        let carry = number([1, 0, 0, 0], 61, false);
        let carry_integer = number([1, 0, 0, 0], 80, false);
        let divisor118 = number([118, 0, 0, 0], 0, false);
        let rounded = [
            0x97dd49c34115b1e6,
            0xc4a3ef1c817a16c7,
            0xec3710cf37f58230,
            0xbb5c66e2f497d654,
        ];
        assert_eq!(
            divide(
                &carry,
                &divisor118,
                HalfEven(DecimalScale::new(19).unwrap())
            ),
            Ok((rounded, -18, false))
        );
        assert_eq!(
            divide(&carry_integer, &divisor118, Ceil),
            Ok((rounded, 1, false))
        );
        assert_eq!(
            divide(&carry_integer, &divisor118, Floor),
            Err(Unrepresentable)
        );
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
