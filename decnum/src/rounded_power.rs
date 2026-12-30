// SPDX-License-Identifier: Apache-2.0

use crate::{
    DecimalScale, Uint256,
    decimal_factors::strip_u128_trailing_zeros,
    decimal_limb::power10_u128,
    fixed_decimal_coefficient::significant_digit_range,
    fixed_exact::{ExactDecimalRef, FixedExactDecimal, FixedExactError, NarrowDecimal},
    payload::read_u128,
    positive_decimal::PositiveDecimal,
};
#[cfg(verus_keep_ghost)]
use {crate::big_decimal::power10, vstd::prelude::*};
#[cfg(verus_keep_ghost)]
mod prefix_convolution;
#[cfg(verus_keep_ghost)]
mod prefix_diagonal;
#[cfg(verus_keep_ghost)]
mod prefix_loop;
#[cfg(verus_keep_ghost)]
mod prefix_ring;
#[cfg(verus_keep_ghost)]
mod prefix_spec;
#[cfg(verus_keep_ghost)]
verus! {
    proof fn residual_width(s: Seq<u8>, i: int)
        requires decimal_digits(s), 0 <= i <= s.len()
        ensures 0 <= residual_value(s, i) < power10((s.len() - i) as nat)
        decreases s.len() - i,
    {
        reveal(residual_value);
        if i < s.len() {
            residual_width(s, i + 1);
            crate::big_decimal::power_step((s.len() - i - 1) as nat);
        } else { crate::big_decimal::power_zero(); }
    }

    spec fn endpoint_above_public_range(digits:Seq<u8>, exp:int) -> bool {
        if exp <= 38 {
            residual_value(digits,0) >= power10((38-exp) as nat)
        } else {
            residual_value(digits,0) > 0
        }
    }

    proof fn endpoint_cutoff_by_length(digits:Seq<u8>, exp:int)
        requires decimal_digits(digits), digits.len()>0, digits.last()!=0,
        ensures endpoint_above_public_range(digits,exp) == (exp+digits.len()>38),
    {
        residual_top_nonzero(digits,0);
        residual_width(digits,0);
        crate::big_decimal::power_monotone(0,(digits.len()-1) as nat);
        crate::big_decimal::power_zero();
        if exp <= 38 {
            if exp+digits.len()>38 {
                crate::big_decimal::power_monotone((38-exp) as nat,(digits.len()-1) as nat);
            } else {
                crate::big_decimal::power_monotone(digits.len(),(38-exp) as nat);
            }
        }
    }

    proof fn residual_top_nonzero(s: Seq<u8>, i: int)
        requires decimal_digits(s), 0 <= i < s.len(), s.last() > 0,
        ensures power10((s.len() - i - 1) as nat) <= residual_value(s, i),
        decreases s.len() - i,
    {
        residual_step(s, i);
        if i + 1 < s.len() {
            residual_top_nonzero(s, i + 1);
            crate::big_decimal::power_step((s.len() - i - 2) as nat);
        } else {
            residual_end(s);
            crate::big_decimal::power_zero();
        }
    }

    spec fn decimal_digits(s: Seq<u8>) -> bool {
        forall|i: int| 0 <= i < s.len() ==> #[trigger] s[i] <= 9
    }

    closed spec fn residual_value(s: Seq<u8>, i: int) -> int
        decreases s.len() - i,
    {
        if 0 <= i < s.len() { 10 * residual_value(s, i + 1) + s[i] as int }
        else { 0 }
    }

    proof fn residual_step(s: Seq<u8>, i: int)
        requires 0 <= i < s.len()
        ensures residual_value(s, i) == 10 * residual_value(s, i + 1) + s[i] as int
    { reveal(residual_value); }

    proof fn residual_end(s: Seq<u8>)
        ensures residual_value(s, s.len() as int) == 0
    { reveal(residual_value); }


}

const ZERO: Uint256 = Uint256([0, 0, 0, 0]);

enum BoundSide {
    Lower,
    Upper,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
struct Bound<'a> {
    digits: &'a mut [u8],
    len: usize,
    exp: i128,
}

impl<'a> Bound<'a> {
    fn from_nonzero_words(storage: &'a mut [u8], words: [u64; 4], exp: i64) -> Self {
        let mut ascii = [0; 78];
        let range = significant_digit_range(Uint256(words), &mut ascii);
        let len = range.len();
        let trailing = ascii.len() - range.end;
        for (digit, &byte) in storage[..len].iter_mut().zip(ascii[range].iter().rev()) {
            *digit = byte - b'0';
        }
        Self {
            digits: storage,
            len,
            exp: i128::from(exp) + trailing as i128,
        }
    }

    fn prefix(&self) -> &[u8] {
        &self.digits[..self.len]
    }

    fn copy_into<'b>(&self, digits: &'b mut [u8]) -> Bound<'b> {
        digits[..self.len].copy_from_slice(self.prefix());
        Bound {
            digits,
            len: self.len,
            exp: self.exp,
        }
    }

    // Called only when rounding after a nonzero discarded digit;
    // the retained prefix necessarily fills the working precision.
    fn increment(&mut self) {
        for digit in self.digits[..self.len].iter_mut() {
            if *digit < 9 {
                *digit += 1;
                return;
            }
            *digit = 0;
        }
        self.exp += 1;
        self.digits[self.len - 1] = 1;
    }

    fn multiply_assign(&mut self, rhs: Option<&Bound<'_>>, side: BoundSide, ring: &mut [u8]) {
        // No rhs means squaring. Every diagonal must read both sources
        // before the retained digits can overwrite either source.
        let rhs = rhs.unwrap_or(self);
        let exp = self.exp + rhs.exp;
        let (position, lost) = multiply_prefix(self.prefix(), rhs.prefix(), ring);
        let precision = ring.len();
        let dropped = position.saturating_sub(precision);
        self.exp = exp + dropped as i128;
        self.len = position - dropped;
        for i in 0..self.len {
            self.digits[i] = ring[(i + dropped) % precision];
        }
        if lost {
            match side {
                BoundSide::Lower => {}
                BoundSide::Upper => self.increment(),
            }
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(out =>
        requires self.exp <= i128::MAX as int - self.len as int,
            0 < self.len <= self.digits@.len(),
            decimal_digits(self.digits@.take(self.len as int)),
            self.digits@[self.len as int - 1] != 0,
        ensures out == endpoint_above_public_range(
            old(self.digits)@.take(self.len as int), self.exp as int),
    ))]
    fn overflow(&self) -> bool {
        #[cfg(verus_keep_ghost)]
        proof! {
            endpoint_cutoff_by_length(self.digits@.take(self.len as int), self.exp as int);
        }
        self.exp + self.len as i128 > 38
    }
}

impl Bound<'_> {
    // Before calling, the result has at most 38 integer places and
    // the target quantum is in -38..=0. Thus we retain at most 76
    // decimal digits and even a rounding carry fits in 256 bits.
    // Domain: -38 <= quantum <= 0 and 0 < len <= digits.len().
    fn quantize(&self, quantum: i64, limit: Uint256) -> RoundedEndpoint {
        if self.overflow() {
            return RoundedEndpoint::Overflow;
        }
        let shift = self.exp - i128::from(quantum);
        let digits = self.prefix();
        let mut coeff = ZERO;

        if shift >= 0 {
            for &digit in digits.iter().rev() {
                coeff = append_bounded(coeff, digit);
            }
            return RoundedEndpoint::Value(coeff, self.exp as i64);
        }
        let dropped = -shift;
        if dropped > self.len as i128 {
            return RoundedEndpoint::Value(ZERO, quantum);
        }
        let dropped = dropped as usize;
        for &digit in digits[dropped..].iter().rev() {
            coeff = append_bounded(coeff, digit);
        }
        let half = self.digits[dropped - 1];
        let odd = coeff.0[0] & 1 != 0;
        let at_half = half == 5;
        let above = half > 5 || (at_half && !odd && digits[..dropped - 1].iter().any(|d| *d != 0));
        let bump = crate::round::half_even_increment(above, at_half, odd);

        if bump {
            coeff = coeff.add_with_status(Uint256([1, 0, 0, 0])).0;
        }
        if coeff.cmp_mag(limit) >= 0 {
            RoundedEndpoint::Overflow
        } else {
            RoundedEndpoint::Value(coeff, quantum)
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    requires prefix_spec::inputs(left@, right@, old(ring)@.len() as int),
    ensures prefix_spec::correct(
        prefix_spec::value(left@) * prefix_spec::value(right@),
        old(ring)@.len() as int, out.0 as int, out.1, final(ring)@),
))]
fn multiply_prefix(left: &[u8], right: &[u8], ring: &mut [u8]) -> (usize, bool) {
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost mut low = 0int;
        let ghost capacity = ring@.len();
        broadcast use vstd::std_specs::iter::group_iter_axioms;
        prefix_ring::packed_zero(ring@);
        reveal(prefix_spec::partial_product);
    }
    debug_assert!(!left.is_empty() && !right.is_empty());
    let precision = ring.len();
    let diagonals = left.len() + right.len() - 1;
    // A coefficient starts with at most 78 digits. Binary squaring never
    // represents a power above the checked 999,999,999 exponent, and a
    // product of lengths a,b has at most a+b digits. Directed increment
    // can only discard/renormalize a full retained prefix. Including
    // the initial product with 1, a diagonal has <= 78*power+1 pairs.
    // Each pair is <=81 and the carry is <=9 times that pair bound.
    let mut carry = 0u64;
    let mut lost = false;
    let mut position = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(outer =>
        invariant
            prefix_spec::inputs(left@, right@, precision as int),
            precision == capacity,
            ring@.len() == capacity,
            diagonals == left@.len() + right@.len() - 1,
            position == outer.index(),
            position <= diagonals,
            0 <= carry <= 9 * prefix_spec::shorter(left@, right@),
            prefix_spec::packed(ring@, position as int, low, lost),
            low + carry as int * power10(position as nat)
                == prefix_spec::partial_product(left@, right@, position as nat),
        ensures position == diagonals,
    ))]
    for k in 0..diagonals {
        let start = k.saturating_sub(right.len() - 1);
        let end = k.min(left.len() - 1);
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(position == k);
            prefix_diagonal::diagonal_window(left@, right@, k as int, start as int, end as int);
        }
        let mut sum = carry;
        #[cfg_attr(verus_keep_ghost, verus_spec(inner =>
            invariant
                prefix_spec::inputs(left@, right@, precision as int),
                k < diagonals,
                diagonals == left@.len() + right@.len() - 1,
                0 <= start <= end < left@.len(),
                0 <= k as int - end <= k as int - start < right@.len(),
                end as int - start + 1 <= prefix_spec::shorter(left@, right@),
                prefix_spec::diagonal_prefix(left@, right@, k as int, (end + 1) as nat)
                    == prefix_spec::diagonal(left@, right@, k as int),
                0 <= carry <= 9 * prefix_spec::shorter(left@, right@),
                sum as int == carry as int
                    + prefix_spec::diagonal_prefix(left@, right@, k as int,
                        (start as int + inner.index()) as nat),
                carry <= sum <= carry as int + 81 * inner.index(),
            ensures
                sum as int == carry as int + prefix_spec::diagonal(left@, right@, k as int),
                sum <= 90 * prefix_spec::shorter(left@, right@),
        ))]
        for i in start..=end {
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(i as int == start as int + inner.index());
                let a = left@[i as int] as int;
                let b = right@[k as int - i as int] as int;
                assert(0 <= a <= 9);
                assert(0 <= b <= 9);
                assert(0 <= a * b <= 81) by (nonlinear_arith)
                    requires 0 <= a <= 9, 0 <= b <= 9;
                assert(sum as int + left@[i as int] as int * right@[k as int - i as int] as int
                    <= 90 * prefix_spec::shorter(left@, right@));
                reveal(prefix_spec::diagonal_prefix);
            }
            sum += u64::from(left[i]) * u64::from(right[k - i]);
        }
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost before = ring@;
            let ghost prior_lost = lost;
            let ghost prior_low = low;
            prefix_loop::carry_decomposition(k as nat, low, sum as int);
            prefix_loop::carry_bound(sum as int, prefix_spec::shorter(left@, right@));
            prefix_ring::packed_next(before, k as int, low, lost, sum as int % 10);
            reveal(prefix_spec::partial_product);
            assert(prefix_spec::partial_product(left@, right@, (k + 1) as nat)
                == prefix_spec::partial_product(left@, right@, k as nat)
                    + prefix_spec::diagonal(left@, right@, k as int) * power10(k as nat));
            assert(low + (sum as int % 10) * power10(k as nat)
                + (sum as int / 10) * power10((k + 1) as nat)
                == prefix_spec::partial_product(left@, right@, (k + 1) as nat))
                by (nonlinear_arith)
                requires
                    low + (sum as int % 10) * power10(k as nat)
                        + (sum as int / 10) * power10((k + 1) as nat)
                        == low + sum as int * power10(k as nat),
                    low + carry as int * power10(k as nat)
                        == prefix_spec::partial_product(left@, right@, k as nat),
                    sum as int == carry as int + prefix_spec::diagonal(left@, right@, k as int),
                    prefix_spec::partial_product(left@, right@, (k + 1) as nat)
                        == prefix_spec::partial_product(left@, right@, k as nat)
                            + prefix_spec::diagonal(left@, right@, k as int) * power10(k as nat);
        }
        if k >= precision {
            lost |= ring[k % precision] != 0;
        }
        ring[k % precision] = (sum % 10) as u8;
        carry = sum / 10;
        position += 1;
        #[cfg(verus_keep_ghost)]
        proof! {
            low = prior_low + (sum as int % 10) * power10(k as nat);
            assert(ring@ == before.update(k as int % precision as int, (sum as int % 10) as u8));
            assert(lost == (prior_lost || (k >= precision && before[k as int % precision as int] != 0)));
        }
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        prefix_convolution::product_identity(left@, right@);
        prefix_diagonal::product_bounds(left@, right@);
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            prefix_spec::inputs(left@, right@, precision as int),
            precision == capacity,
            ring@.len() == capacity,
            diagonals == left@.len() + right@.len() - 1,
            diagonals <= position <= left@.len() + right@.len(),
            prefix_spec::packed(ring@, position as int, low, lost),
            low + carry as int * power10(position as nat)
                == prefix_spec::value(left@) * prefix_spec::value(right@),
            power10((diagonals - 1) as nat)
                <= prefix_spec::value(left@) * prefix_spec::value(right@)
                < power10(left@.len() + right@.len()),
            position > diagonals ==> power10((position - 1) as nat)
                <= prefix_spec::value(left@) * prefix_spec::value(right@),
        decreases carry,
    ))]
    while carry != 0 {
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost before = ring@;
            let ghost prior_lost = lost;
            let ghost prior_low = low;
            let ghost prior_position = position;
            let ghost prior_carry = carry;
            prefix_loop::nonzero_carry_lower(low, carry as int, position as nat);
            assert(position < left@.len() + right@.len());
            prefix_loop::carry_decomposition(position as nat, low, carry as int);
            prefix_ring::packed_next(before, position as int, low, lost, carry as int % 10);
            vstd::arithmetic::div_mod::lemma_div_is_strictly_smaller(carry as int, 10);
        }
        if position >= precision {
            lost |= ring[position % precision] != 0;
        }
        ring[position % precision] = (carry % 10) as u8;
        carry /= 10;
        position += 1;
        #[cfg(verus_keep_ghost)]
        proof! {
            low = prior_low + (prior_carry as int % 10) * power10(prior_position as nat);
            assert(ring@ == before.update(prior_position as int % precision as int,
                (prior_carry as int % 10) as u8));
            assert(lost == (prior_lost || (prior_position >= precision
                && before[prior_position as int % precision as int] != 0)));
        }
    }
    #[cfg(verus_keep_ghost)]
    proof! { prefix_ring::packed_retained(ring@, position as int, low, lost); }
    (position, lost)
}

fn append_bounded(value: Uint256, digit: u8) -> Uint256 {
    let mut low = value.0;
    crate::radix_carry::multiply_add(&mut low, 10, u64::from(digit));
    Uint256(low)
}

/// Math result independent of evaluator limits and cancellation.
#[doc(hidden)]
pub enum RoundedPower {
    Value(Uint256, i64),
    Overflow,
    NeedsMorePrecision,
}

fn normalized_image(coefficient: Uint256, exponent: i64) -> RoundedPower {
    let normalized = FixedExactDecimal {
        coefficient,
        exponent,
        negative: false,
    }
    .without_padding();
    RoundedPower::Value(normalized.coefficient, normalized.exponent)
}

fn rounded_bracket(lower: RoundedEndpoint, upper: RoundedEndpoint) -> RoundedPower {
    match (lower, upper) {
        (RoundedEndpoint::Overflow, RoundedEndpoint::Overflow) => RoundedPower::Overflow,
        (RoundedEndpoint::Value(a, ea), RoundedEndpoint::Value(b, eb))
            if crate::fixed_compare::fixed_parts_order((a, ea, false), (b, eb, false)) == 0 =>
        {
            normalized_image(a, ea)
        }
        _ => RoundedPower::NeedsMorePrecision,
    }
}

/// A positive exponent in the domain of the exact power kernel.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
#[doc(hidden)]
pub struct PowerExponent(u32);

impl PowerExponent {
    const MAX: Self = Self(999_999_999);

    pub fn new(value: u32) -> Option<Self> {
        (1..=Self::MAX.0).contains(&value).then_some(Self(value))
    }

    pub fn get(self) -> u32 {
        self.0
    }
}

macro_rules! scalar_power {
    ($name:ident, $scalar:ty) => {
        #[inline]
        fn $name(mut factor: $scalar, power: PowerExponent) -> $scalar {
            let mut remaining = power.get();
            while remaining & 1 == 0 {
                factor = factor * factor;
                remaining >>= 1;
            }

            let mut result = factor;
            remaining >>= 1;
            while remaining != 0 {
                factor = factor * factor;
                result = if remaining & 1 != 0 {
                    result * factor
                } else {
                    result
                };
                remaining >>= 1;
            }
            result
        }
    };
}

scalar_power!(power_u64, u64);
scalar_power!(power_u128, u128);

#[doc(hidden)]
#[inline]
pub fn narrow_positive_integer_power(
    base: ExactDecimalRef<'_>,
    power: PowerExponent,
    scale: DecimalScale,
) -> Option<Result<NarrowDecimal, FixedExactError>> {
    let (words, exponent, negative) = base.parts();
    match words.len() {
        1 | 2 => {}
        _ => return None,
    }
    let (coefficient, padding) = strip_u128_trailing_zeros(read_u128(words), u64::MAX);
    let exponent = (i128::from(exponent) + padding as i128) * power.get() as i128;
    if exponent < -i128::from(scale.get()) {
        return None;
    }
    let base_bits = u128::BITS - coefficient.leading_zeros();
    let bit_bound = u64::from(base_bits) * u64::from(power.get());
    if bit_bound > 128 {
        return None;
    }
    if exponent >= 38 {
        return Some(Err(FixedExactError::Unrepresentable));
    }
    let coefficient = if bit_bound <= 64 {
        u128::from(power_u64(coefficient as u64, power))
    } else {
        power_u128(coefficient, power)
    };
    if exponent >= 0 && coefficient >= power10_u128((38 - exponent) as u32) {
        return Some(Err(FixedExactError::Unrepresentable));
    }
    Some(Ok(NarrowDecimal {
        coefficient,
        exponent: exponent as i64,
        negative: negative && power.get() & 1 != 0,
    }))
}

const STAGE_REGIONS: usize = 5;

/// A decimal precision with a representable workspace size.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
#[doc(hidden)]
pub struct PowerPrecision(usize);

impl PowerPrecision {
    pub const INITIAL: Self = Self(308);

    pub fn new(digits: usize) -> Option<Self> {
        let size = digits.checked_add(1)?.checked_mul(STAGE_REGIONS)?;
        (digits >= 78 && size <= isize::MAX as usize).then_some(Self(digits))
    }

    pub fn doubled(self) -> Self {
        Self(self.0 * 2)
    }

    pub fn get(self) -> usize {
        self.0
    }

    fn workspace_size(self) -> usize {
        STAGE_REGIONS * (self.0 + 1)
    }
}

/// Exact-size scratch buffer for one integer power precision.
#[doc(hidden)]
pub struct PowerWorkspace {
    precision: PowerPrecision,
    storage: Vec<u8>,
}

impl PowerWorkspace {
    pub fn new(precision: PowerPrecision) -> Self {
        Self {
            precision,
            storage: vec![0; precision.workspace_size()],
        }
    }
}

#[derive(Clone, Copy)]
enum RoundedEndpoint {
    Value(Uint256, i64),
    Overflow,
}

fn residue_order(value: &[u8], denominator: &[u8]) -> core::cmp::Ordering {
    let width = denominator.len();
    value[width]
        .cmp(&0)
        .then_with(|| crate::payload::compare_equal_width(&value[..width], denominator))
}

// Domain: value has one extra digit and value >= denominator, established
// by the comparison before each reciprocal subtraction.

fn subtract_residue(value: &mut [u8], denominator: &[u8]) {
    debug_assert!(!residue_order(value, denominator).is_lt());
    let mut borrow = 0i8;
    for (x, &y) in value.iter_mut().zip(denominator) {
        let v = *x as i8 - y as i8 - borrow;
        borrow = i8::from(v < 0);
        *x = (v + 10 * borrow) as u8;
    }
    value[denominator.len()] -= borrow as u8;
}

fn reciprocal_endpoint(
    endpoint: &Bound<'_>,
    scale: i32,
    limit: Uint256,
    remainder: &mut [u8],
) -> RoundedEndpoint {
    let power = i128::from(scale) - endpoint.exp;
    let width = endpoint.len as i128;
    if power + 1 < width {
        return RoundedEndpoint::Value(ZERO, -i64::from(scale));
    }
    if power + 1 - width > i128::from(38 + scale) {
        return RoundedEndpoint::Overflow;
    }
    let digits = endpoint.len + 1;
    let denominator = endpoint.prefix();
    let remainder = &mut remainder[..digits];
    remainder.fill(0);
    let mut q = ZERO;
    // Feed the exact numerator 10^power, one digit at a time. The
    // invariant 0 <= r < denominator bounds this digit by nine.
    // The width check bounds every quotient prefix by 10^76.
    for i in 0..=power {
        remainder.copy_within(..digits - 1, 1);
        remainder[0] = u8::from(i == 0);
        let mut digit = 0;
        while !residue_order(remainder, denominator).is_lt() {
            subtract_residue(remainder, denominator);
            digit += 1;
        }
        q = append_bounded(q, digit);
    }
    if q.cmp_mag(limit) >= 0 {
        return RoundedEndpoint::Overflow;
    }
    let mut carry = 0;
    for digit in remainder.iter_mut() {
        let doubled = 2 * *digit + carry;
        (*digit, carry) = (doubled % 10, doubled / 10);
    }
    let midpoint = residue_order(remainder, denominator);
    if crate::round::half_even_increment(midpoint.is_gt(), midpoint.is_eq(), q.0[0] & 1 != 0) {
        q = q.add_with_status(Uint256([1, 0, 0, 0])).0;
    }
    if q.cmp_mag(limit) >= 0 {
        RoundedEndpoint::Overflow
    } else {
        RoundedEndpoint::Value(q, -i64::from(scale))
    }
}

fn convert_bracket(
    lo: &Bound<'_>,
    hi: &Bound<'_>,
    mut image: impl FnMut(&Bound<'_>) -> RoundedEndpoint,
) -> RoundedPower {
    let lower = image(lo);
    let upper = if lo.exp == hi.exp && lo.prefix() == hi.prefix() {
        lower
    } else {
        image(hi)
    };
    rounded_bracket(lower, upper)
}

#[doc(hidden)]
pub fn integer_power_stage_bound(
    base: PositiveDecimal,
    power: PowerExponent,
    inverse: bool,
    precision: PowerPrecision,
) -> (usize, u128) {
    let exponent = power.get();
    let squarings_per_endpoint = exponent.ilog2() as usize;
    let multiplications_per_endpoint = squarings_per_endpoint;
    let reciprocals_per_endpoint = usize::from(inverse);
    let digits = significant_digit_range(base.get().coefficient, &mut [0; 78]).len();
    let width = (precision.get() as u128).min(digits as u128 * u128::from(exponent));
    (
        2 * (squarings_per_endpoint + multiplications_per_endpoint + reciprocals_per_endpoint),
        width,
    )
}

/// Calculate precisely one stage of the exact-rounding integer operation.
/// NeedsMorePrecision means the two endpoint images disagree, not a resource error.
#[doc(hidden)]
pub fn fixed_integer_power_stage(
    base: PositiveDecimal,
    power: PowerExponent,
    scale: DecimalScale,
    inverse: bool,
    workspace: &mut PowerWorkspace,
) -> RoundedPower {
    let base = base.get();
    rounded_integer_power(
        base.coefficient.0,
        base.exponent,
        power,
        scale.get(),
        inverse,
        workspace.precision.get(),
        &mut workspace.storage,
    )
}

#[inline(never)]
fn rounded_integer_power(
    words: [u64; 4],
    exp: i64,
    exponent: PowerExponent,
    scale: i32,
    inverse: bool,
    precision: usize,
    scratch: &mut [u8],
) -> RoundedPower {
    let stride = precision + 1;
    let (lower_base, rest) = scratch.split_at_mut(stride);
    let (upper_base, rest) = rest.split_at_mut(stride);
    let (lower, rest) = rest.split_at_mut(stride);
    let (upper, rest) = rest.split_at_mut(stride);
    let ring = &mut rest[..precision];

    let mut lower_base = Bound::from_nonzero_words(lower_base, words, exp);
    let mut upper_base = lower_base.copy_into(upper_base);
    let mut remaining = exponent.get();
    while remaining & 1 == 0 {
        lower_base.multiply_assign(None, BoundSide::Lower, ring);
        upper_base.multiply_assign(None, BoundSide::Upper, ring);
        remaining >>= 1;
    }

    // Seed from the first selected factor rather than multiplying by one.
    let mut lower = lower_base.copy_into(lower);
    let mut upper = upper_base.copy_into(upper);
    remaining >>= 1;
    while remaining != 0 {
        lower_base.multiply_assign(None, BoundSide::Lower, ring);
        upper_base.multiply_assign(None, BoundSide::Upper, ring);
        if remaining & 1 != 0 {
            lower.multiply_assign(Some(&lower_base), BoundSide::Lower, ring);
            upper.multiply_assign(Some(&upper_base), BoundSide::Upper, ring);
        }
        remaining >>= 1;
    }
    let (lo, hi) = (lower, upper);
    if !inverse && lo.overflow() {
        return RoundedPower::Overflow;
    }
    let quantum = -i64::from(scale);
    let mut limit = [1, 0, 0, 0];
    // The largest constructed limit is 10^76 < 2^256.
    crate::decimal_limb::scale_words(&mut limit, 1, (38 + scale) as u64);
    let limit = Uint256(limit);
    if inverse {
        // Reciprocal reverses endpoint order.
        return convert_bracket(&hi, &lo, |endpoint| {
            reciprocal_endpoint(endpoint, scale, limit, upper_base.digits)
        });
    }
    convert_bracket(&lo, &hi, |endpoint| endpoint.quantize(quantum, limit))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::fixed_exact::FixedExactDecimal;

    #[test]
    fn shared_coefficient_digits_keep_power_order_and_scale() {
        let mut storage = [0; 78];
        let compact = Bound::from_nonzero_words(&mut storage, [120_030_000, 0, 0, 0], -7);
        assert_eq!(compact.prefix(), &[3, 0, 0, 2, 1]);
        assert_eq!(compact.exp, -3);

        let wide = Bound::from_nonzero_words(&mut storage, [u64::MAX; 4], -38);
        // 2^256 - 1, independently stated in base ten; Bound uses least-significant first.
        let expected =
            b"115792089237316195423570985008687907853269984665640564039457584007913129639935";
        let digits: Vec<_> = expected.iter().rev().map(|b| b - b'0').collect();
        assert_eq!(wide.prefix(), digits);
        assert_eq!(wide.exp, -38);
    }

    fn positive_with_exponent(coefficient: u64, exponent: i64) -> FixedExactDecimal {
        FixedExactDecimal::from_parts(Uint256([coefficient, 0, 0, 0]), exponent, false)
    }

    fn initial_stage(
        base: &FixedExactDecimal,
        power: u32,
        scale: i32,
        inverse: bool,
    ) -> RoundedPower {
        at_precision(*base, power, scale, inverse, PowerPrecision::INITIAL)
    }

    fn at_precision(
        base: FixedExactDecimal,
        power: u32,
        scale: i32,
        inverse: bool,
        precision: PowerPrecision,
    ) -> RoundedPower {
        let mut workspace = PowerWorkspace::new(precision);
        fixed_integer_power_stage(
            PositiveDecimal::magnitude(base).unwrap(),
            PowerExponent::new(power).unwrap(),
            DecimalScale::new(scale).unwrap(),
            inverse,
            &mut workspace,
        )
    }
    #[test]
    fn stage_reports_an_unresolved_half_even_interval_and_caller_can_extend() {
        // For coefficient c below,
        // integer squaring gives 105×10^152 < c² < 105×10^152 + 10^77.
        // A 78-digit enclosure therefore brackets the scale-one tie
        // 1.05 with endpoint ticks 10 and 11; a finer stage resolves it.
        let base = FixedExactDecimal {
            coefficient: Uint256([
                0x5e4497698308ef9e,
                0xb9ddc7a70cff400e,
                0xac1b7192f5d9231e,
                0xe28bafa0b058a4fa,
            ]),
            exponent: -77,
            negative: false,
        };
        assert!(matches!(
            at_precision(base, 2, 1, false, PowerPrecision::new(78).unwrap()),
            RoundedPower::NeedsMorePrecision
        ));
        for precision in [PowerPrecision::INITIAL, PowerPrecision::INITIAL.doubled()] {
            assert!(
                matches!(at_precision(base,2,1,false,precision), RoundedPower::Value(words, -1) if words.0==[11,0,0,0])
            );
        }
    }

    #[test]
    fn bounded_inputs_share_the_workspace_at_refined_precision() {
        // 10^9 is outside the signed exponent domain. Zero
        // is legal for public power, but this nonzero-stage type cannot carry it.
        assert_eq!(PowerExponent::new(0), None);
        assert_eq!(PowerExponent::new(1_000_000_000), None);
        // The workspace must fit all 78 possible decimal digits of a
        // 256-bit coefficient, and all five (digits+1)-byte regions.
        assert_eq!(PowerPrecision::new(77), None);
        assert_eq!(PowerPrecision::new(usize::MAX), None);
        let p = PowerPrecision::INITIAL.doubled();
        let mut workspace = PowerWorkspace::new(p);
        let power = PowerExponent::new(1).unwrap();
        let scale = DecimalScale::new(12).unwrap();
        let base = PositiveDecimal::magnitude(positive_with_exponent(3, 0)).unwrap();
        assert!(
            matches!(fixed_integer_power_stage(base,power,scale,true,&mut workspace),
            RoundedPower::Value(words, -12) if words.0==[333_333_333_333,0,0,0])
        );
    }

    #[test]
    fn first_set_bit_supplies_the_actual_power_factor() {
        for coefficient in [2u64, 3, 7] {
            let base = positive_with_exponent(coefficient, 0);
            for exponent in [1, 2, 4, 8, 16, 32, 3, 5, 9, 17, 33] {
                // Independent integer power: every result fits u128
                // and has no removable decimal zero.
                let expected = u128::from(coefficient).pow(exponent);
                assert!(matches!(
                    initial_stage(&base, exponent, 38, false),
                    RoundedPower::Value(words, 0)
                        if words.0 == [expected as u64, (expected >> 64) as u64, 0, 0]
                ));
            }
        }
    }

    #[test]
    fn fixed_width_enclosure_agrees_at_scale_19_and_38() {
        // Independent decimal directed squaring at precision 160 gives
        // identical endpoint quantizations for 1.00000008 ** 906955015.
        let base = positive_with_exponent(100_000_008, -8);
        for (scale, expected_exponent, expected) in [
            (
                19,
                -19,
                [0x7790520f85d3f8da, 0xa60d501e2436608a, 0xddd798560e, 0],
            ),
            (
                38,
                -37,
                [
                    0x46db8c6afc4aa56f,
                    0x7148827cd5b72104,
                    0x263f26a8608671c4,
                    0xc06adb49f,
                ],
            ),
        ] {
            assert!(matches!(
                initial_stage(&base, 906_955_015, scale, false),
                RoundedPower::Value(value, e) if value.0 == expected && e == expected_exponent
            ));
        }
    }

    #[test]
    fn power_endpoints_require_agreement_and_normalize_results() {
        let limit = Uint256([100, 0, 0, 0]);
        let image = |coefficient: u64| {
            let mut digits = [0; 78];
            Bound::from_nonzero_words(&mut digits, [coefficient, 0, 0, 0], -1).quantize(0, limit)
        };
        assert!(matches!(image(985), RoundedEndpoint::Value(words, 0) if words.0 == [98, 0, 0, 0]));
        assert!(matches!(image(995), RoundedEndpoint::Overflow));
        assert!(matches!(
            rounded_bracket(image(985), image(995)),
            RoundedPower::NeedsMorePrecision
        ));
        // Both endpoint images equal the exclusive kernel limit, unlike
        // the mixed enclosure [98, 100] above.
        assert!(matches!(
            rounded_bracket(image(995), image(995)),
            RoundedPower::Overflow
        ));
        let p = positive_with_exponent(125, -3);
        assert!(
            matches!(initial_stage(&p, 1, 38, false), RoundedPower::Value(words, -3) if words.0==[125,0,0,0])
        );
        assert!(
            matches!(initial_stage(&p, 1, 38, true), RoundedPower::Value(words, 0) if words.0==[8,0,0,0])
        );
        assert!(
            matches!(initial_stage(&p, 1, 2, false), RoundedPower::Value(words, -2) if words.0==[12,0,0,0])
        );
        // Both (10^19)^2 and (10^-19)^-2
        // are exactly 10^38, the exclusive upper magnitude bound.
        assert!(matches!(
            initial_stage(&positive_with_exponent(1, 19), 2, 38, false),
            RoundedPower::Overflow
        ));
        assert!(matches!(
            initial_stage(&positive_with_exponent(1, -19), 2, 38, true),
            RoundedPower::Overflow
        ));
    }

    #[test]
    fn fixed_width_enclosure_keeps_exact_half_even_ties() {
        for (coefficient, expected) in [(15, 2), (25, 2), (35, 4), (45, 4)] {
            let base = positive_with_exponent(coefficient, -1);
            assert!(matches!(
                initial_stage(&base, 1, 0, false),
                RoundedPower::Value(value, 0) if value.0 == [expected, 0, 0, 0]
            ));
        }
    }
    #[test]
    fn reciprocal_enclosure_rounds_repeating_and_exact_neighbors() {
        for (base, exponent, scale, want) in [
            (3, 1, 12, 333_333_333_333),
            (3, 2, 12, 111_111_111_111),
            (2, 1, 0, 0),
            (6, 1, 0, 0),
            (4, 1, 1, 2),
            (4, 2, 2, 6),
        ] {
            assert!(matches!(
                initial_stage(&positive_with_exponent(base, 0), exponent, scale, true),
                RoundedPower::Value(value, e) if value.0 == [want, 0, 0, 0] && e == -i64::from(scale)
            ));
        }
        for (coefficient, input_scale, exponent, want, output_scale) in [
            (125, -3, 1, 8, 0),
            (1250, -4, 1, 8, 0),
            (2, 0, 2, 25, -2),
            (10, -2, 3, 1, 3),
        ] {
            assert!(matches!(
                initial_stage(&positive_with_exponent(coefficient, input_scale), exponent, 38, true),
                RoundedPower::Value(value, e) if value.0 == [want, 0, 0, 0] && e == output_scale
            ));
        }
        let large = positive_with_exponent(1, i64::MAX);
        let small = positive_with_exponent(1, i64::MIN);
        assert!(
            matches!(initial_stage(&large, 999_999_999, 38, true), RoundedPower::Value(value, -38) if value.is_zero())
        );
        // (10^MIN)^-999999999 > 10^38 before rounding.
        assert!(matches!(
            initial_stage(&small, 999_999_999, 38, true),
            RoundedPower::Overflow
        ));
    }
    #[test]
    fn long_reciprocal_enclosure_matches_independent_directed_oracle() {
        for (coefficient, exponent, expected_exponent, expected) in [
            (100_000_008, 906_955_015, -36, [0x787b, 0, 0, 0]),
            (
                99_999_999,
                123_456_789,
                -38,
                [0x8f177bc43de9a605, 0x02902749b4c183fd, 1, 0],
            ),
        ] {
            assert!(matches!(
                initial_stage(&positive_with_exponent(coefficient, -8), exponent, 38, true),
                RoundedPower::Value(value, e) if value.0 == expected && e == expected_exponent
            ));
        }
    }
}
