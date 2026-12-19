// SPDX-License-Identifier: Apache-2.0
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
verus! {
    // Distances from p + fraction/denominator in a common integral unit.
    pub(crate) open spec fn nearest_even_neighbor(p: int, fraction: int, denominator: int, n: int) -> bool {
        let distance = if n == p { fraction } else { denominator - fraction };
        (n == p || n == p + 1)
            && distance <= fraction && distance <= denominator - fraction
            && (fraction == denominator - fraction ==> n % 2 == 0)
    }

    pub(crate) open spec fn selects_nearest_even(p: int, fraction: int, denominator: int, increment: bool) -> bool {
        nearest_even_neighbor(p, fraction, denominator, p + if increment { 1int } else { 0int })
    }
}

/// Once a kernel has classified the exact remainder, all nearest-even
/// rounding advances at the same two boundaries.
#[inline]
#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    ensures selects_nearest_even(if odd { 1int } else { 0int },
        if above { 3int } else if at_midpoint { 2int } else { 1int }, 4, out),
        forall|p: int, fraction: int, denominator: int|
            0 <= fraction < denominator
            && above == (fraction > denominator - fraction)
            && (at_midpoint && !above) == (fraction == denominator - fraction)
            && odd == (p % 2 != 0)
            ==> {
                let error_twice = 2 * (fraction - if out { denominator } else { 0 });
                #[trigger] selects_nearest_even(p, fraction, denominator, out)
                    && -denominator <= error_twice <= denominator
                    && ((error_twice == denominator || error_twice == -denominator)
                        ==> (p + if out { 1int } else { 0int }) % 2 == 0)
            },
))]
pub(crate) fn half_even_increment(above: bool, at_midpoint: bool, odd: bool) -> bool {
    above || at_midpoint && odd
}

pub(crate) fn automatic_coefficient_fits(words: &[u64], increment: bool) -> bool {
    const MAX_76_DIGIT_COEFFICIENT: [u64; 4] = [
        u64::MAX,
        8_607_968_719_199_866_879,
        532_749_306_367_912_313,
        1_593_091_911_132_452_277,
    ];
    let used = crate::payload::integer_words(words);
    if used != 4 {
        return used < 4;
    }
    match crate::payload::compare_equal_width(&words[..4], &MAX_76_DIGIT_COEFFICIENT) {
        core::cmp::Ordering::Less => true,
        core::cmp::Ordering::Equal => !increment,
        core::cmp::Ordering::Greater => false,
    }
}
