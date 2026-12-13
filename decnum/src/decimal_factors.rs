// SPDX-License-Identifier: Apache-2.0

use crate::Uint256;
use core::num::NonZeroU64;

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

#[derive(Clone, Copy)]
pub(crate) enum DecimalFactor {
    Two,
    Five,
    Ten,
}

impl DecimalFactor {
    fn divide(self, value: Uint256) -> (Uint256, u64) {
        match self {
            Self::Two => value.div_word(2),
            Self::Five => value.div_word(5),
            Self::Ten => value.div10(),
        }
    }
}

/// Remove up to `limit` exact factors, returning the remaining coefficient
/// and the count removed. For a nonzero coefficient the valuation is at most
/// 255; callers that need it in full can pass that bound.
pub(crate) fn remove_factors(
    mut value: Uint256,
    factor: DecimalFactor,
    limit: u64,
) -> (Uint256, u32) {
    let mut removed = 0;
    for _ in 0..limit.min(255) {
        let (reduced, remainder) = factor.divide(value);
        if remainder != 0 {
            break;
        }
        value = reduced;
        removed += 1;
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
