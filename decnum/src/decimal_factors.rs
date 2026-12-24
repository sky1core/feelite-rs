// SPDX-License-Identifier: Apache-2.0

use crate::Uint256;
#[cfg(verus_keep_ghost)]
use crate::magnitude;
use core::num::NonZeroU64;
#[cfg(verus_keep_ghost)]
use vstd::{arithmetic::power::pow, prelude::*};

#[cfg(verus_keep_ghost)]
pub(crate) mod proof_math;

/// A rational number reduced by its GCD. Its denominator is decomposed as
/// `denominator = 2^twos * 5^fives * residual`.
///
/// Decimal termination is equivalent to `residual == 1`; the number of
/// decimal places is then `max(twos, fives)`.
pub(crate) struct ReducedDenominator {
    pub(crate) denominator: u64,
    pub(crate) numerator: u64,
    pub(crate) twos: u32,
    pub(crate) fives: u32,
    pub(crate) residual: u64,
}

pub(crate) fn reduce_denominator(numerator: u64, denominator: NonZeroU64) -> ReducedDenominator {
    let mut common = denominator;
    let mut remainder = numerator;
    while let Some(next) = NonZeroU64::new(remainder) {
        (common, remainder) = (next, common.get() % next);
    }
    let denominator = denominator.get() / common;
    let twos = denominator.trailing_zeros();
    let mut residual = denominator >> twos;
    let mut fives = 0;
    while residual.is_multiple_of(5) {
        residual /= 5;
        fives += 1;
    }
    ReducedDenominator {
        denominator,
        numerator: numerator / common,
        twos,
        fives,
        residual,
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy)]
pub(crate) enum DecimalFactor {
    Two,
    Five,
    Ten,
}

#[cfg(verus_keep_ghost)]
verus! {
    pub(crate) open spec fn factor_value(factor: DecimalFactor) -> int {
        match factor {
            DecimalFactor::Two => 2,
            DecimalFactor::Five => 5,
            DecimalFactor::Ten => 10,
        }
    }
}
impl DecimalFactor {
    #[cfg_attr(verus_keep_ghost, verus_spec(out =>
        ensures 0 <= magnitude(out.0), out.1 < factor_value(self),
            magnitude(value) == magnitude(out.0) * factor_value(self) + out.1 as int,
    ))]
    fn divide(self, value: Uint256) -> (Uint256, u64) {
        match self {
            Self::Two => value.div_word(2),
            Self::Five => value.div_word(5),
            Self::Ten => value.div10(),
        }
    }
}

impl Uint256 {
    pub fn trailing_decimal_zeros(self, limit: u64) -> u32 {
        remove_factors(self, DecimalFactor::Ten, limit).1
    }
}

/// Remove up to `limit` exact factors, returning the remaining coefficient
/// and the count removed. For a nonzero coefficient the valuation is at most
/// 255; callers that need it in full can pass that bound.
#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    ensures out.1 <= limit, out.1 <= 255,
        magnitude(value) == magnitude(out.0) * pow(factor_value(factor), out.1 as nat),
        (magnitude(value) > 0 ==> magnitude(out.0) > 0),
        (magnitude(value) == 0 ==> magnitude(out.0) == 0 &&
            out.1 as int == if limit < 255 { limit as int } else { 255int }),
        (magnitude(value) > 0 && out.1 < limit ==> magnitude(out.0) % factor_value(factor) != 0),
))]
pub(crate) fn remove_factors(
    mut value: Uint256,
    factor: DecimalFactor,
    limit: u64,
) -> (Uint256, u32) {
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost initial = value;
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        broadcast use vstd::std_specs::iter::group_iter_axioms;
        crate::prefix_range(initial.0, 4);
        vstd::arithmetic::power::lemma_pow0(factor_value(factor));
    }
    let mut removed = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(ix =>
        invariant
            removed <= limit,
            removed <= 255,
            0 <= magnitude(value),
            magnitude(initial) == magnitude(value) * pow(factor_value(factor), removed as nat),
            (magnitude(initial) > 0 ==> magnitude(value) > 0),
            (magnitude(initial) == 0 ==> magnitude(value) == 0),
        invariant_except_break
            removed as int == ix.index(),
            ix.seq().len() == if limit < 255 { limit as nat } else { 255nat },
        ensures
            removed as int == (if limit < 255 { limit as int } else { 255int })
                || magnitude(value) % factor_value(factor) != 0,
    ))]
    for _ in 0..limit.min(255) {
        let (reduced, remainder) = factor.divide(value);
        if remainder != 0 {
            #[cfg(verus_keep_ghost)]
            proof! {
                vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse(
                    magnitude(value), factor_value(factor), magnitude(reduced), remainder as int,
                );
            }
            break;
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            let base = factor_value(factor);
            let power = pow(base, removed as nat);
            vstd::arithmetic::power::lemma_pow_adds(base, removed as nat, 1);
            vstd::arithmetic::power::lemma_pow1(base);
            assert(magnitude(initial) == magnitude(reduced) * pow(base, (removed + 1) as nat))
                by (nonlinear_arith)
                requires
                    magnitude(initial) == magnitude(value) * power,
                    magnitude(value) == magnitude(reduced) * base,
                    pow(base, (removed + 1) as nat) == power * base;
        }
        value = reduced;
        removed += 1;
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        if magnitude(initial) > 0 && removed == 255 {
            proof_math::factor_cap_complete(magnitude(initial), magnitude(value), factor_value(factor));
        }
    }
    (value, removed)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn rational_reduction_reports_radix_and_coprime_factors() {
        for (n, d, want) in [
            (0, u64::MAX, (1, 0, 0, 1)),
            (7, 280, (40, 3, 1, 1)),
            (56, 700, (25, 0, 2, 1)),
            (2, 84, (42, 1, 0, 21)),
            (1, 1 << 63, (1 << 63, 63, 0, 1)),
            (
                1,
                7_450_580_596_923_828_125,
                (7_450_580_596_923_828_125, 0, 27, 1),
            ),
            (u64::MAX - 1, u64::MAX, (u64::MAX, 0, 1, u64::MAX / 5)),
        ] {
            let out = reduce_denominator(n, NonZeroU64::new(d).unwrap());
            assert_eq!((out.denominator, out.twos, out.fives, out.residual), want);
            assert_eq!(
                u128::from(n) * u128::from(want.0),
                u128::from(d) * u128::from(out.numerator)
            );
        }
    }

    #[test]
    fn wide_factor_removal_honors_power_of_two_and_cancellation_bounds() {
        let coefficient = Uint256([0, 0, 0, 1 << 63]);
        assert_eq!(
            remove_factors(coefficient, DecimalFactor::Two, 255),
            (Uint256([1, 0, 0, 0]), 255)
        );
        assert_eq!(
            remove_factors(coefficient, DecimalFactor::Two, 65),
            (Uint256([0, 0, 1 << 62, 0]), 65)
        );
        assert_eq!(
            remove_factors(Uint256([750, 0, 0, 0]), DecimalFactor::Five, 2),
            (Uint256([30, 0, 0, 0]), 2)
        );
    }
}
