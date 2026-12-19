// SPDX-License-Identifier: Apache-2.0
//! Bounded directed decimal intervals for exp and log.
//! Neither the interval scratch nor its products become stored Numbers.

use crate::decimal_limb::scale_words;
use crate::div_word::div_word_in_place as div_word;
use crate::fixed_exact::FixedExactDecimal;
use crate::payload::compare_equal_width as cmp;
use crate::quantize::{RoundingMode, quantize_increment, retained_coefficient_is_odd};
use crate::{DecimalScale, Uint256, radix_carry::LimbOp};
#[cfg(verus_keep_ghost)]
use crate::{mul_words::zero_value, payload::magnitude as limb_value};
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

const GRID_DIGITS: i128 = 100;
#[cfg_attr(verus_keep_ghost, verus_verify)]
const N: usize = 7;
const M: usize = 2 * N;
type Words = [u64; N];

#[cfg_attr(verus_keep_ghost, verus_spec(ensures ({
    let radix = 18_446_744_073_709_551_616int;
    let magnitude = GRID@[6] as int;
    let magnitude = GRID@[5] as int + radix * magnitude;
    let magnitude = GRID@[4] as int + radix * magnitude;
    let magnitude = GRID@[3] as int + radix * magnitude;
    let magnitude = GRID@[2] as int + radix * magnitude;
    let magnitude = GRID@[1] as int + radix * magnitude;
    let magnitude = GRID@[0] as int + radix * magnitude;
    magnitude == 10_000_000_000_000_000_000_000_000_000_000_000_000_000_000_000_000_000_000_000_000_000_000_000_000_000_000_000_000_000_000_000_000_000int
})))]
const GRID: Words = [
    0,
    0xa82e8f1000000000,
    0x8e211a7caab24308,
    0x84c4ce0bf38ace40,
    0xad2594c37ceb0b27,
    0x1249,
    0,
];
// Lower endpoints, in units of 10^-100. The upper endpoints are one
// grid unit larger. See the independent exact-arithmetic enclosure test.

const LN2: Words = [
    0xde0b4d0ab70c24fb,
    0x116ced146a7b68ba,
    0xa1612eb5fd820e94,
    0x5ac1972a52c83994,
    0x173c6938d0ac0488,
    0xcad,
    0,
];

const LN10: Words = [
    0x3ddd03a00a815187,
    0xfc55dd703c42adf0,
    0x3425043aa3ebfb52,
    0xa58c2a026513192a,
    0xf54b94f1c700a8d8,
    0x2a1b,
    0,
];

#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    requires N>0,
    ensures limb_value(out@)==1,
))]
fn one<const N: usize>() -> [u64; N] {
    let mut words = [0; N];

    words[0] = 1;

    #[cfg(verus_keep_ghost)]
    proof! {
        let z=Seq::<u64>::new(N as nat, |i:int| 0u64);
        assert(words@ =~= z.update(0,1u64));
        zero_value(z);
        crate::payload::power2_zero();
        crate::mul_words::change_word(z,0,1u64);
    }
    words
}

const LOG_TERMS: usize = 112;
const EXP_TERMS: usize = 128;

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum FixedExpLogError {
    MagnitudeOverflow,
}

type Result<T> = core::result::Result<T, FixedExpLogError>;

pub use crate::positive_decimal::PositiveDecimal;

#[derive(Clone, Copy)]
struct Interval {
    lo: [u64; N],
    hi: [u64; N],
}

// Space bound for the sole grid: U=10^100; 2^448 > 2^115 U.
// Exp reduction has x.hi < 3U. Its directed Taylor terms are < 10U:
// the first two are bounded by 3U and 4.5U, subsequent terms cannot
// grow past 10U (the ratio is at most 3/3 and then at most 3/4).
// Including rounding and the tail, the sum is below 2^12 U.
// Log normalization gives a ratio < 1/2, so powers and terms are <= U;
// its series plus tail is below 2^10 U. The only large multiplication
// there scales ln(10) by |decade| < 2^64 (including coefficient digits).
// Thus grid intermediate sums and word scales are < 2^67 U.
fn grid_add<const N: usize>(a: [u64; N], b: [u64; N]) -> [u64; N] {
    crate::radix_carry::combine(a, b, LimbOp::Add).0
}

fn nonnegative_difference<const N: usize>(a: [u64; N], b: [u64; N]) -> [u64; N] {
    let (difference, borrow) = crate::radix_carry::combine(a, b, LimbOp::Subtract);
    if borrow { [0; N] } else { difference }
}

fn mul_word(mut words: Words, factor: u64) -> Words {
    // The fixed-grid domain above leaves room for the complete product.
    crate::radix_carry::multiply_add(&mut words, factor, 0);
    words
}

fn wide_product(a: [u64; N], b: [u64; N]) -> [u64; M] {
    let mut out = [0; M];
    crate::fixed_exact::mul_active(&b, &a, &mut out);
    out
}

// Log uses (m-1)/(m+1) with m in [1,2+one tick], and exp only
// divides U by a positive Taylor sum at least U. Both scaled quotients
// are <= U (plus an outward tick). A scaled product is bounded by
// 10U * 3U / U in exp and by U * U / U in log.
fn wide_div(n: [u64; M], d: Words) -> ([u64; N], bool) {
    let (quotient, remainder) = crate::fixed_division::restoring_limb_div_rem(n, d);
    let q = grid_prefix(quotient);
    (q, remainder != [0; N])
}

fn grid_prefix(n: [u64; M]) -> Words {
    let [a, b, c, d, e, f, g, ..] = n;
    [a, b, c, d, e, f, g]
}

fn outward(lo: [u64; N], hi: [u64; N], high_sticky: bool) -> Interval {
    let mut hi = hi;
    if high_sticky {
        crate::radix_carry::add_one(&mut hi);
    }
    Interval { lo, hi }
}

impl Interval {
    fn exact(point: [u64; N]) -> Self {
        Self {
            lo: point,
            hi: point,
        }
    }

    fn plus(self, rhs: Self) -> Self {
        Self {
            lo: grid_add(self.lo, rhs.lo),
            hi: grid_add(self.hi, rhs.hi),
        }
    }

    // Only for differences whose enclosed value is nonnegative.
    fn nonnegative_minus(self, rhs: Self) -> Self {
        Self {
            lo: nonnegative_difference(self.lo, rhs.hi),
            hi: nonnegative_difference(self.hi, rhs.lo),
        }
    }

    fn times_word(self, n: u64) -> Self {
        Self {
            lo: mul_word(self.lo, n),
            hi: mul_word(self.hi, n),
        }
    }

    fn divided_by_word(self, d: u64) -> Self {
        let (mut lo, mut hi) = (self.lo, self.hi);
        div_word(&mut lo, d);
        let tail = div_word(&mut hi, d);
        outward(lo, hi, tail != 0)
    }

    fn times(self, rhs: Self) -> Self {
        let endpoint = |a, b| {
            let mut product = wide_product(a, b);
            let sticky =
                crate::decimal_discard::discard(&mut product, GRID_DIGITS as u128).nonzero();
            (grid_prefix(product), sticky)
        };
        let (lo, _) = endpoint(self.lo, rhs.lo);
        let (hi, sticky) = endpoint(self.hi, rhs.hi);
        outward(lo, hi, sticky)
    }

    fn divided_by(self, rhs: Interval) -> Self {
        let (lo, _) = wide_div(wide_product(self.lo, GRID), rhs.hi);
        let (hi, sticky) = wide_div(wide_product(self.hi, GRID), rhs.lo);
        outward(lo, hi, sticky)
    }
}

fn interval_const(lo: [u64; N]) -> Interval {
    outward(lo, lo, true)
}

fn scaled_input(mut coefficient: Words, exp: i128) -> Interval {
    // Exp has magnitude < 100 here; log scales the coefficient into
    // [1,10). Positive shifts are monotone and every step fits the grid.
    let shift = GRID_DIGITS + exp;
    if shift >= 0 {
        scale_words(&mut coefficient, N, shift as u64);
        Interval::exact(coefficient)
    } else {
        let sticky = crate::decimal_discard::discard(&mut coefficient, (-shift) as u128).nonzero();
        outward(coefficient, coefficient, sticky)
    }
}

fn interval_coefficient(input: FixedExactDecimal) -> [u64; N] {
    let mut result = [0; N];
    result[..4].copy_from_slice(&input.coefficient.0);
    result
}

fn log_mantissa(m: Interval) -> Interval {
    let one = Interval::exact(GRID);
    let numerator = m.nonnegative_minus(one);
    let denominator = one.plus(m);

    let z = numerator.divided_by(denominator);

    atanh_twice(z)
}

fn atanh_twice(z: Interval) -> Interval {
    let zz = z.times(z);
    let mut power = z;
    let mut sum = Interval::exact([0; N]);

    for i in 0..LOG_TERMS as u64 {
        sum = sum.plus(power.divided_by_word(2 * i + 1));
        power = power.times(zz);
    }

    sum.hi = grid_add(sum.hi, mul_word(power.hi, 2));
    sum.times_word(2)
}

// The range reducer alone constructs this input. Its lower endpoint
// is below ln(10)'s upper bound; the initial single-tick enclosure
// widens by at most one tick per subtraction, and fewer than 45
// subtractions suffice below 100. Hence the upper endpoint is < 3U.
struct ReducedExp(Interval);

fn exp_reduced(reduced: ReducedExp) -> Interval {
    let x = reduced.0;
    let mut term = Interval::exact(GRID);
    let mut sum = term;
    let terms = EXP_TERMS as u64;

    for j in 1..=terms {
        term = term.times(x).divided_by_word(j);
        sum = sum.plus(term);
    }
    let next = term.times(x).divided_by_word(terms + 1);
    sum.hi = grid_add(sum.hi, mul_word(next.hi, 2));
    sum
}

// At finish the grid has at least 100 fractional places and the
// output uses at most 38+37, so at least one decimal digit is removed.
// The quotient plus one is strictly within the original binary width.
// Domain: N > 0 and discarded > 0.
fn rounded_lower(mut lower: Words, discarded: usize) -> (Words, Words) {
    let dropped = crate::decimal_discard::discard(&mut lower, discarded as u128);
    let mut preferred = lower;
    let last = dropped.top();
    let sticky = dropped.below_top();
    let retained_is_odd = retained_coefficient_is_odd(&lower);
    if quantize_increment(RoundingMode::HalfEven, false, retained_is_odd, last, sticky) {
        crate::radix_carry::add_one(&mut preferred);
    }
    (lower, preferred)
}

// Domain: N >= 5, 0 <= scale <= 38, preferred and upper bound fit four words.
fn nearby_general_value<const N: usize>(
    original: [u64; N],
    low: [u64; N],
    high: [u64; N],
    scale: i32,
    negative: bool,
) -> FixedExactDecimal {
    let preferred = store_rounded_interval(original, scale, negative).without_padding();
    let public = |value: FixedExactDecimal| {
        let digits = value.coefficient.digits();
        digits <= 38 && i128::from(digits) + i128::from(value.exponent) <= 38
    };
    let in_range =
        |candidate: &[u64; N]| cmp(candidate, &low).is_ge() && cmp(candidate, &high).is_le();
    if public(preferred) && in_range(&original) {
        return preferred;
    }
    let one = one::<N>();
    let mut two = [0; N];
    two[0] = 2;
    for offset in [one, two] {
        for point in [
            nonnegative_difference(original, offset),
            grid_add(original, offset),
        ] {
            if in_range(&point) {
                let candidate = store_rounded_interval(point, scale, negative).without_padding();
                if public(candidate) {
                    return candidate;
                }
            }
        }
    }
    // An intermediate can be wider than the public numeric shape. If no
    // public neighbor is admissible, preserve the bounded approximation
    // here and let normal final publication enforce its own range.
    preferred
}

/// Select an admissible public tick for an inexact square root whose
/// floor at the requested quantum is known. A floor and its successor
/// enclose the true value, so the common 2-ULP tick bounds are
/// [floor-1, floor+2], clamped to nonnegative magnitudes.
pub(crate) fn nearby_root_value(floor: [u64; 5], round_up: bool, scale: i32) -> FixedExactDecimal {
    let one = one::<5>();
    let low = nonnegative_difference(floor, one);
    let mut high = grid_add(floor, one);
    let preferred = if round_up { high } else { floor };
    crate::radix_carry::add_one(&mut high);
    let max = [u64::MAX, u64::MAX, u64::MAX, u64::MAX, 0];
    let cap = |tick: [u64; 5]| if tick[4] == 0 { tick } else { max };
    nearby_general_value(cap(preferred), low, cap(high), scale, false)
}

#[cfg(verus_keep_ghost)]
verus! {
    proof fn four_word_magnitude(words: Seq<u64>)
        requires words.len() >= 4,
            forall|i:int| 4 <= i < words.len() ==> #[trigger] words[i] == 0,
        ensures crate::payload::magnitude(words) == crate::payload::magnitude(words.take(4)),
        decreases words.len(),
    {
        if words.len() == 4 {
            assert(words =~= words.take(4));
        } else {
            let prefix = words.drop_last();
            four_word_magnitude(prefix);
            crate::payload::magnitude_recurrence(words);
            assert(words.last() == 0);
            assert(prefix.take(4) =~= words.take(4));
        }
    }
}

// The candidate ticks of a positive exp are at most 10^76+1 after
// the public-range check and the two neighboring ticks. A negative exp
// is at most one, and |log| from an i64 decimal exponent is below 10^20.
// Thus the candidate already fits; dividing its high words would hide an
// out-of-domain caller, not normalize a reachable stored value.
#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    requires N >= 4, 0 <= scale <= 38,
        forall|i:int| 4 <= i < N ==> #[trigger] original@[i] == 0,
    ensures crate::payload::magnitude(original@) == crate::magnitude(out.coefficient),
        out.exponent == (if crate::magnitude(out.coefficient) == 0 { 0 } else { -(scale as int) }),
        out.negative == (negative && crate::magnitude(out.coefficient) != 0),
))]
fn store_rounded_interval<const N: usize>(
    original: [u64; N],
    scale: i32,
    negative: bool,
) -> FixedExactDecimal {
    let coefficient = Uint256([original[0], original[1], original[2], original[3]]);
    #[cfg(verus_keep_ghost)]
    proof! {
        four_word_magnitude(original@);
        crate::payload::fixed_magnitude_bridge(coefficient.0);
        assert(coefficient.0@ =~= original@.take(4));
    }
    let zero = coefficient.is_zero();
    FixedExactDecimal {
        coefficient,
        exponent: if zero { 0 } else { -i64::from(scale) },
        negative: !zero && negative,
    }
}

fn discarded_places(decade: i128, scale: i32) -> usize {
    // The grid has 100 places. The largest positive exponential decade
    // reaching this path is 37 and the largest scale is 38.
    (GRID_DIGITS - decade - i128::from(scale)) as usize
}

fn round_general(
    lower: Words,
    mut upper: Words,
    preferred: Words,
    discarded: usize,
    scale: i32,
    negative: bool,
) -> FixedExactDecimal {
    if crate::decimal_discard::discard(&mut upper, discarded as u128).nonzero() {
        crate::radix_carry::add_one(&mut upper);
    }
    let mut two = [0; N];
    two[0] = 2;
    // Any integer tick in this closed range is within two quanta of
    // every real number in the independently enclosed interval.
    let low = nonnegative_difference(upper, two);
    let high = grid_add(lower, two);
    nearby_general_value(preferred, low, high, scale, negative)
}

fn round_exp(
    interval: Interval,
    decade: i128,
    scale: i32,
    positive_exponent: bool,
) -> Result<FixedExactDecimal> {
    let discarded = discarded_places(decade, scale);
    let (lower, preferred) = rounded_lower(interval.lo, discarded);
    if positive_exponent {
        let mut limit = [0; N];
        limit[0] = 1;
        // Every intermediate is at most 10^76 < 2^256.
        scale_words(&mut limit, 1, (38 + scale) as u64);
        if !matches!(cmp(&preferred, &limit), core::cmp::Ordering::Less) {
            return Err(FixedExpLogError::MagnitudeOverflow);
        }
    }
    Ok(round_general(
        lower,
        interval.hi,
        preferred,
        discarded,
        scale,
        false,
    ))
}

pub fn decimal_exp(input: FixedExactDecimal, scale: DecimalScale) -> Result<FixedExactDecimal> {
    if input.coefficient.is_zero() {
        return Ok(FixedExactDecimal::from_u64(1));
    }
    if crate::fixed_compare::fixed_parts_order(
        (input.coefficient, input.exponent, false),
        (Uint256([100, 0, 0, 0]), 0, false),
    ) >= 0
    {
        return if input.negative {
            Ok(FixedExactDecimal::from_u64(0))
        } else {
            Err(FixedExpLogError::MagnitudeOverflow)
        };
    }
    let negative = input.negative;
    let mut x = scaled_input(interval_coefficient(input), i128::from(input.exponent));
    let scale = scale.get();

    // Choose the decade from the lower endpoint; both directed values
    // may remain on opposite sides of a range boundary.
    let ln10 = interval_const(LN10);
    let mut decade = 0i128;
    while cmp(&x.lo, &ln10.hi).is_ge() {
        x = x.nonnegative_minus(ln10);
        decade += 1;
    }
    if !negative && decade >= 38 {
        return Err(FixedExpLogError::MagnitudeOverflow);
    }
    let mantissa = exp_reduced(ReducedExp(x));

    let (restored, signed_decade) = if negative {
        (Interval::exact(GRID).divided_by(mantissa), -decade)
    } else {
        (mantissa, decade)
    };
    round_exp(restored, signed_decade, scale, !negative)
}

pub fn decimal_log(input: PositiveDecimal, scale: DecimalScale) -> FixedExactDecimal {
    let scale = scale.get();
    let (value, negative) = log_interval(input);
    if value.hi == [0; N] {
        FixedExactDecimal::from_u64(0)
    } else {
        let discarded = discarded_places(0, scale);
        let (lower, preferred) = rounded_lower(value.lo, discarded);
        round_general(lower, value.hi, preferred, discarded, scale, negative)
    }
}

fn log_interval(input: PositiveDecimal) -> (Interval, bool) {
    let value = input.get();
    let coefficient = interval_coefficient(value);
    let exponent = i128::from(value.exponent);
    let digits = i128::from(value.coefficient.digits());
    let decade = exponent + digits - 1;
    let mut mantissa = scaled_input(coefficient, 1 - digits);

    if decade == 0 && mantissa.lo == GRID && mantissa.hi == GRID {
        return (Interval::exact([0; N]), false);
    }
    let two = mul_word(GRID, 2);
    let mut twos = 0u64;
    while cmp(&mantissa.lo, &two).is_ge() {
        mantissa = mantissa.divided_by_word(2);
        twos += 1;
    }
    let residual = log_mantissa(mantissa).plus(interval_const(LN2).times_word(twos));
    let negative = decade < 0;
    let base = interval_const(LN10).times_word(decade.unsigned_abs() as u64);
    let value = if negative {
        base.nonnegative_minus(residual)
    } else {
        base.plus(residual)
    };

    (value, negative)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn exp_at(input: FixedExactDecimal, scale: DecimalScale) -> Result<FixedExactDecimal> {
        decimal_exp(input, scale)
    }

    #[test]
    fn exp_zero_is_exact_at_both_scale_boundaries() {
        let zero = number(0, 0, false);
        for places in [0, 38] {
            let result = exp_at(zero, scale(places)).unwrap();
            assert_eq!(result.coefficient, Uint256([1, 0, 0, 0]));
            assert_eq!(result.exponent, 0);
            assert!(!result.negative);
        }
    }

    fn scale(value: i32) -> DecimalScale {
        DecimalScale::new(value).unwrap()
    }

    fn positive(value: FixedExactDecimal) -> PositiveDecimal {
        PositiveDecimal::new(value).unwrap()
    }
    fn number(coefficient: u128, exponent: i64, negative: bool) -> FixedExactDecimal {
        FixedExactDecimal {
            coefficient: crate::Uint256([coefficient as u64, (coefficient >> 64) as u64, 0, 0]),
            exponent,
            negative,
        }
    }

    fn parts(v: FixedExactDecimal) -> (u64, u64, i64, bool) {
        assert_eq!(v.coefficient.0[2..], [0, 0]);
        (
            v.coefficient.0[1],
            v.coefficient.0[0],
            v.exponent,
            v.negative,
        )
    }

    use crate::test_support::{assert_stored_general, decimal_limbs};

    fn fixed_grid_words(decimal: &str) -> Words {
        let limbs = decimal_limbs(decimal);
        let mut array = [0; N];
        array[..limbs.len()].copy_from_slice(&limbs);
        array
    }

    const ONE: Words = [1, 0, 0, 0, 0, 0, 0];
    // 360-digit Decimal ln(1 - 10^-38), truncated toward zero.
    const LOG_BELOW_ONE: &str = "-0.0000000000000000000000000000000000000100000000000000000000000000000000000000500000000000000000000000";

    #[test]
    fn maximal_four_limb_mantissa_keeps_log_series_domains() {
        let maximum = FixedExactDecimal {
            coefficient: Uint256([u64::MAX; 4]),
            exponent: 0,
            negative: false,
        };
        let (log, negative) = log_interval(positive(maximum));
        assert!(!negative);
        assert!(cmp(&log.lo, &mul_word(GRID, 177)).is_gt());
        assert!(cmp(&log.hi, &mul_word(GRID, 178)).is_lt());

        // A maximum-width coefficient below 1 at exponent -78.
        let below = FixedExactDecimal {
            coefficient: Uint256([u64::MAX; 4]),
            exponent: -78,
            negative: false,
        };
        assert!(log_interval(positive(below)).1);
    }

    #[test]
    fn constants_and_reduced_log_agree_with_independent_decimal_fixtures() {
        // Independent 360-digit Decimal ln; references truncate toward zero.
        for (input, reference, source) in [
            (
                number(2, 0, false),
                "0.6931471805599453094172321214581765680755001343602552541206800094933936219696947156058633269964186875",
                "log(2)",
            ),
            (
                number(5, -1, false),
                "-0.6931471805599453094172321214581765680755001343602552541206800094933936219696947156058633269964186875",
                "log(0.5)",
            ),
            (
                number(10, 0, false),
                "2.3025850929940456840179914546843642076011014886287729760333279009675726096773524802359972050895982983",
                "log(10)",
            ),
            (
                number(10u128.pow(38) - 1, -38, false),
                LOG_BELOW_ONE,
                "log(1-10^-38)",
            ),
        ] {
            assert_stored_general(
                decimal_log(positive(input), scale(38)),
                reference,
                38,
                source,
            );
        }
        assert_eq!(
            parts(decimal_log(positive(number(100, -2, false)), scale(38))),
            (0, 0, 0, false)
        );

        let one = Interval::exact(GRID);
        // Floor of 10^100 × ln(2) and × ln(5/4), computed with Decimal at precision 250.
        for (denominator, expected_digits) in [
            (
                3,
                "6931471805599453094172321214581765680755001343602552541206800094933936219696947156058633269964186875",
            ),
            (
                9,
                "2231435513142097557662950903098345033746010855480072136712878724873917437682683334184072241003422357",
            ),
        ] {
            let floor = fixed_grid_words(expected_digits);
            let mut above = floor;
            crate::radix_carry::add_one(&mut above);
            let enclosed = atanh_twice(one.divided_by_word(denominator));
            assert!(cmp(&enclosed.lo, &floor).is_le() && cmp(&above, &enclosed.hi).is_le());
        }
    }

    // Log argument must be positive; zero and negative have no supported
    // real result.
    #[test]
    fn log_domain_rejects_zero_and_negative_values_before_calculation() {
        for input in [
            number(0, 0, false),
            number(0, -38, true),
            number(1, -38, true),
        ] {
            assert!(PositiveDecimal::new(input).is_none());
        }
        let one = positive(number(10, -1, false));
        assert!(decimal_log(one, scale(38)).coefficient.is_zero());
    }

    #[test]
    fn reciprocal_uses_positive_enclosure_endpoints() {
        // 1 / [2, 4] = [0.25, 0.5], exactly on the decimal grid.
        let one = Interval::exact(GRID);
        let divisor = one.plus(Interval {
            lo: GRID,
            hi: mul_word(GRID, 3),
        });
        let reciprocal = one.divided_by(divisor);
        // Independent integer fixtures: grid endpoints 10^100 / 4 and 10^100 / 2.
        assert_eq!(
            reciprocal.lo,
            fixed_grid_words(&format!("25{}", "0".repeat(98)))
        );
        assert_eq!(
            reciprocal.hi,
            fixed_grid_words(&format!("5{}", "0".repeat(99)))
        );
    }

    // 88 > ln(10^38)≈87.4982, so magnitude exceeds public range even
    // before rounding.
    #[test]
    fn exp_certifies_native_and_wide_outputs_at_scale_38() {
        // Independent 360-digit Decimal exp; references truncate toward zero.
        for (input, reference, source) in [
            (
                number(2, 0, false),
                "7.3890560989306502272304274605750078131803155705518473240871278225225737960790577633843124850791217947",
                "exp(2)",
            ),
            (
                number(2, 0, true),
                "0.1353352832366126918939994949724844034076315459095758814681588726540733741014876899370981224906570487",
                "exp(-2)",
            ),
            (
                number(87, 0, false),
                "60760302250568721495223289381302760752.6137532596212101484085761453808043968142559303940924179568699008281319182296081367433463931876543851",
                "exp(87)",
            ),
            (
                number(88, 0, true),
                "0.0000000000000000000000000000000000000060546018954011858845318605338105992877683470100826481708640631",
                "exp(-88)",
            ),
            (
                number(89, 0, true),
                "0.0000000000000000000000000000000000000022273635617957437392229092816408261887217317267488429083107107",
                "exp(-89)",
            ),
            (
                number(1, -36, false),
                "1.0000000000000000000000000000000000010000000000000000000000000000000000005000000000000000000000000000",
                "exp(10^-36)",
            ),
        ] {
            let value = exp_at(input, scale(38)).unwrap();
            assert!(!value.negative, "{source}");
            assert_stored_general(value, reference, 38, source);
        }
        assert_eq!(
            exp_at(number(88, 0, false), scale(38)).err(),
            Some(FixedExpLogError::MagnitudeOverflow)
        );
    }

    #[test]
    fn general_log_accepts_a_certified_neighbor_when_the_interval_straddles() {
        let input = FixedExactDecimal {
            coefficient: Uint256([
                0x1a86cb1f1ddcabf2,
                0xb0f0f4375bd38e09,
                0x0764b4abe8652979,
                0x161bcca7119915b5,
            ]),
            exponent: 9_223_372_036_854_748_393,
            negative: false,
        };
        // Independent rational atanh bounds put the exact result just
        // below the midpoint; the fixed enclosure spans both neighbors.
        // Reference is independently ln(coefficient) + exponent * ln(10).
        let result = decimal_log(positive(input), scale(38));
        crate::test_support::assert_normalized(&result, "log at midpoint");
        assert_stored_general(
            result,
            "21237598959199871559.4569176785531620031738412977020363122649999999999999999999999999999999999999999995747273864674972551",
            38,
            "log(large stored value at midpoint)",
        );
    }

    #[test]
    fn supplied_padded_tick_stores_exact_one() {
        let exact = exp_at(number(0, 0, false), scale(1)).unwrap();
        // Exercise the finalizer with exactly one candidate tick X=10
        // at scale one, not exp's choice among GENERAL candidates.
        let tick = [10, 0, 0, 0, 0, 0, 0];
        let stored = nearby_general_value(tick, tick, tick, 1, false);
        assert_eq!(parts(exact), (0, 1, 0, false));
        assert_eq!(parts(stored), (0, 1, 0, false));
    }

    #[test]
    fn exp_classifies_both_signs_at_the_magnitude_cutoff() {
        // exp(100) > 10^38; exp(-100) is positive and below 0.5 · 10^-38.
        assert!(matches!(
            exp_at(number(100, 0, false), scale(38)),
            Err(FixedExpLogError::MagnitudeOverflow),
        ));
        let tiny = exp_at(number(100, 0, true), scale(38)).unwrap();
        assert!(!tiny.negative);
        // 360-digit Decimal exp(-100), truncated toward zero.
        assert_stored_general(
            tiny,
            "0.0000000000000000000000000000000000000000000372007597602083596295969580386311833735889229237678196712",
            38,
            "exp(-100)",
        );
    }

    #[test]
    fn log_matches_decimal_reference_at_both_storage_exponent_extremes() {
        // Independent decimal ln(10) multiplied by the exact exponent;
        // GENERAL neighbors are checked at scale zero.
        for (exponent, reference) in [
            (
                i64::MIN,
                "-21237598959199934509.8307750427681173710422209135351079187709569984403390423761367079595668875920863610666939224091906000",
            ),
            (
                i64::MAX,
                "21237598959199934507.5281899497740716870242294588507437111698555098115660663428088069919942779147338808306967173195923017",
            ),
        ] {
            let value = decimal_log(positive(number(1, exponent, false)), scale(0));
            assert_stored_general(value, reference, 0, &format!("log(10^{exponent})"));
        }
    }
    // Test intervals just below, straddling, and entirely above the public upper bound.
    #[test]
    fn exp_rounding_distinguishes_straddling_and_out_of_range_intervals() {
        let limit = mul_word(GRID, 10);
        let mut output_step = ONE;
        for _ in 0..25 {
            output_step = mul_word(output_step, 10);
        }
        let below = nonnegative_difference(limit, output_step);
        let above = grid_add(limit, output_step);
        assert!(round_exp(Interval::exact(below), 37, 38, true).is_ok());
        assert!(
            round_exp(
                Interval {
                    lo: below,
                    hi: above
                },
                37,
                38,
                true,
            )
            .is_ok()
        );
        assert_eq!(
            round_exp(
                Interval {
                    lo: limit,
                    hi: above
                },
                37,
                38,
                true,
            )
            .err(),
            Some(FixedExpLogError::MagnitudeOverflow)
        );
    }
}

#[cfg(kani)]
mod nearby_checks;
