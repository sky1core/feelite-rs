// SPDX-License-Identifier: Apache-2.0

use crate::{Uint256, radix_carry::LimbOp};

#[doc(hidden)]
pub mod mean_quotient;
mod wide;

pub use wide::divide_fixed;

/// Pure bounded division routes used by the evaluator.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
#[doc(hidden)]
pub enum CompactDivisionKind {
    Exact,
    Floor,
    Ceil,
    HalfEven(crate::DecimalScale),
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
#[doc(hidden)]
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub enum CompactDivisionError {
    ZeroDivisor,
    Unrepresentable,
    NonTerminating,
}

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[derive(Clone, Copy)]
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(crate) struct NonzeroDivisor(Uint256);

pub(crate) enum DivisorAlignment {
    Exact(NonzeroDivisor),
    OneCarry(Uint256),
    Wider,
}

#[cfg(verus_keep_ghost)]
verus! {
    impl NonzeroDivisor {
        pub(crate) closed spec fn coefficient(self) -> Uint256 { self.0 }

        #[verifier::type_invariant]
        spec fn invariant(self) -> bool { crate::magnitude(self.0) > 0 }
    }
}
impl NonzeroDivisor {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    #[cfg_attr(verus_keep_ghost, verus_spec(out =>
        ensures out.is_some() <==> crate::magnitude(coefficient) != 0,
            out matches Some(v) ==> v.coefficient() == coefficient,
    ))]
    #[cfg_attr(verus_keep_ghost, allow(verus_impl_method_marker))]
    pub(crate) fn new(coefficient: Uint256) -> Option<Self> {
        #[cfg(verus_keep_ghost)]
        proof! { crate::prefix_range(coefficient.0, 4); }
        if coefficient.is_zero() {
            None
        } else {
            Some(Self(coefficient))
        }
    }

    pub(crate) fn decimal_shift(self, places: u64) -> DivisorAlignment {
        if places > crate::decimal_limb::MAX_POWER10_SHIFT {
            return DivisorAlignment::Wider;
        }
        let [a, b, c, d] = self.value().0;
        let mut scaled = [a, b, c, d, 0];
        let (_, carry) = crate::decimal_limb::scale_words(&mut scaled, 4, places);
        let [a, b, c, d, high] = scaled;
        let low = Uint256([a, b, c, d]);
        match (carry, high) {
            (0, 0) => DivisorAlignment::Exact(Self(low)),
            (0, 1) => DivisorAlignment::OneCarry(low),
            _ => DivisorAlignment::Wider,
        }
    }

    pub(crate) fn value(self) -> Uint256 {
        self.0
    }
}

fn fixed_scaled_div_rem(n: Uint256, divisor: NonzeroDivisor) -> (Uint256, Uint256) {
    let (quotient, remainder) = fixed_limb_div_rem(n.0, divisor);
    (Uint256(quotient), remainder)
}

pub(crate) fn fixed_limb_div_rem<const WORDS: usize>(
    n: [u64; WORDS],
    divisor: NonzeroDivisor,
) -> ([u64; WORDS], Uint256) {
    let d = divisor.0;
    let mut quotient = [0; WORDS];
    let count = crate::payload::integer_words(&n);
    let mut remainder = Uint256([0; 4]);
    if let [word, 0, 0, 0] = d.0 {
        remainder.0[0] = crate::div_word::div_word(&n[..count], word, &mut quotient);
        return (quotient, remainder);
    }
    if count <= 4 {
        remainder.0[..count].copy_from_slice(&n[..count]);
        if remainder.cmp_mag(d) < 0 {
            return (quotient, remainder);
        }
    }
    let (quotient, remainder) = restoring_limb_div_rem(n, d.0);
    (quotient, Uint256(remainder))
}

pub(crate) fn restoring_limb_div_rem<const WORDS: usize, const REM: usize>(
    n: [u64; WORDS],
    d: [u64; REM],
) -> ([u64; WORDS], [u64; REM]) {
    let mut quotient = [0; WORDS];
    let mut remainder = [0; REM];
    let count = crate::payload::integer_words(&n);
    for i in (0..count).rev() {
        let width = if i + 1 == count {
            u64::BITS - n[i].leading_zeros()
        } else {
            64
        };
        for bit in (0..width).rev() {
            let mut carry = (n[i] >> bit) & 1;
            for word in &mut remainder {
                let top = *word >> 63;
                *word = (*word << 1) | carry;
                carry = top;
            }
            // A carry denotes the extra bit of the doubled remainder;
            // modular subtraction yields the genuine remainder (< d).
            if carry != 0
                || !matches!(
                    crate::payload::compare_equal_width(&remainder, &d),
                    core::cmp::Ordering::Less
                )
            {
                crate::radix_carry::combine_equal_width(&mut remainder, &d, LimbOp::Subtract);
                quotient[i] |= 1 << bit;
            }
        }
    }
    (quotient, remainder)
}

#[cfg(test)]
#[test]
fn shared_restoring_division_matches_independent_full_width_quotients() {
    // Independent integer divmod, including carry/borrow,
    // leading zeros, sticky, and quotients wider than seven limbs.
    type Case = ([u64; 14], [u64; 7], [u64; 14], [u64; 7]);
    #[rustfmt::skip]
    const CASES: [Case; 14] = [
        (
            [0; 14],
            [0x1, 0, 0, 0, 0, 0, 0],
            [0; 14],
            [0; 7],
        ),
        (
            [0x1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
            [0x1, 0, 0, 0, 0, 0, 0],
            [0x1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
            [0; 7],
        ),
        (
            [0x1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
            [0xffffffffffffffff; 7],
            [0; 14],
            [0x1, 0, 0, 0, 0, 0, 0],
        ),
        (
            [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0, 0, 0, 0, 0, 0, 0],
            [0xffffffffffffffff; 7],
            [0x1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
            [0; 7],
        ),
        (
            [0, 0, 0, 0, 0, 0, 0, 0x1, 0, 0, 0, 0, 0, 0],
            [0, 0, 0, 0, 0, 0, 0x8000000000000000],
            [0x2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
            [0; 7],
        ),
        (
            [0x7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0x2000000000000000, 0, 0, 0x8000000000000000],
            [0xffffffffffffffff; 7],
            [0, 0, 0, 0x2000000000000000, 0, 0, 0x8000000000000000, 0, 0, 0, 0, 0, 0, 0],
            [0x7, 0, 0, 0x2000000000000000, 0, 0, 0x8000000000000000],
        ),
        (
            [0xffffffffffffffff; 14],
            [0x1, 0, 0, 0, 0, 0, 0],
            [0xffffffffffffffff; 14],
            [0; 7],
        ),
        (
            [0xffffffffffffffff; 14],
            [0x10001, 0, 0, 0, 0, 0, 0],
            [0xffff0000ffff; 14],
            [0; 7],
        ),
        (
            [0xffffffffffffffff; 14],
            [0xffffffffffffffff; 7],
            [0x1, 0, 0, 0, 0, 0, 0, 0x1, 0, 0, 0, 0, 0, 0],
            [0; 7],
        ),
        (
            [0xb27fd768487b5bda, 0x389b00bea6e65a75, 0x4fe543d5a436de6a, 0x4d4517b6471efac, 0x4f29a65986417409, 0xa5f7f505eda74861, 0x5f6db0df47aa6961, 0x2a9c7110e322a6e5, 0x3f897502cf6d5aca, 0xe721a7dd8ec8f2c5, 0xcff879d3f6591bdc, 0x9e273d970841c671, 0xc09992abe05dab74, 0x26a703ce758075b],
            [0x70d301043fc03893, 0xc683021ca85d3531, 0xc7dc4905a5bee08b, 0x9ca8da997705b662, 0xce4641bd4ef55eb5, 0xdb57dcff7c9620e3, 0x47c0fab8515f9d8e],
            [0x9d11fcd4e1235d28, 0xb18d3190b4de1056, 0xfefb2f324f45e31f, 0x221af98f2447e620, 0xd9a217fafe2da987, 0x485ee7f124b53f59, 0x89e6faa4800768a, 0, 0, 0, 0, 0, 0, 0],
            [0x9ee9ecd88ecc1de2, 0xb212b3661862dde3, 0x7d06c67614ca8ad, 0x9e32d945287167a, 0xff82760131155ffc, 0xe3b897a59be694c1, 0xd1aded4ec980b40],
        ),
        (
            [0xe62aff4d97b3c82, 0x660f88fffd7e85cf, 0x41d2a877b6fd3aeb, 0xaf345b97a85ca33a, 0x2fd14a8be3b898c7, 0x384f713ab6b2a33e, 0xf27fee36466cbdf1, 0, 0, 0, 0, 0, 0, 0],
            [0xaee6fc2721af9c32, 0x165caa1c6b6ef9a0, 0x19b073637251885f, 0xfdb40527c9b11d04, 0xcfc9e6b26c066b72, 0x514da12f48eacaca, 0x7ff01097d5d0014c],
            [0x1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
            [0x5f7bb3cdb7cba050, 0x4fb2dee3920f8c2e, 0x2822351444abb28c, 0xb180566fdeab8636, 0x600763d977b22d54, 0xe701d00b6dc7d873, 0x728fdd9e709cbca4],
        ),
        (
            [0xc0abf2402fa3d907, 0x50b8a7add91ab7c4, 0x7ed6fc4d3960fda1, 0x35078d2afe18b780, 0x191bbfe6a19c, 0, 0, 0, 0, 0, 0, 0, 0, 0],
            [0xf9805655ca1cdf5e, 0xa277ba3f2eb05285, 0xb420259bb5aa8e2d, 0x4fb31de59b0746c8, 0x60be190c1205aeb5, 0x4695af3414dcdc48, 0x719e63fd7d866e62],
            [0; 14],
            [0xc0abf2402fa3d907, 0x50b8a7add91ab7c4, 0x7ed6fc4d3960fda1, 0x35078d2afe18b780, 0x191bbfe6a19c, 0, 0],
        ),
        (
            [0x3c0eda756c108f46, 0x90e3acaab539cd89, 0x50772fa00c13284, 0xfaa5a7df2ce4ef2e, 0x76a9e0e965c484b0, 0x5ee7be87c4b4de8f, 0x7634cdd594ce1702, 0x89c3d819aaba7b08, 0xc3b7204adca93d4f, 0xc2fe57b223783500, 0x9859589d7a693e2c, 0, 0, 0],
            [0xcb1ca7fa997ab94, 0xcc7341cba4bb6ca7, 0x67146ddbd94a3661, 0xac61e59db3155951, 0x5760f7aa43314806, 0x1b029335d44eed75, 0x558502303ff1b2a8],
            [0x82fa53eacef6ca5f, 0x389d97982cd69adc, 0xbf17b1b827c2199c, 0xc80d3ec03534b52d, 0x1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
            [0x35b242bd72d1b5a, 0x8a55786e2df7cca0, 0x8c7240f2d69ca940, 0x22e20df95842c056, 0xf30c80529be77b48, 0xeb51085b9ad7cf00, 0x3c48af8283a465eb],
        ),
        (
            [0x77206936e58fc8e4, 0xb3f6c8b1cd166c70, 0x307f6f96eb5aee00, 0xb58a135d6b71fabf, 0x68768079ade57aba, 0xf8856480b1261566, 0x36b31f3b598ec0bc, 0xa52809cca5eaec36, 0xbc5e91942af94a99, 0x517f7556602d0ae8, 0x8f2e85e9f3b45ee8, 0x8f8bf8d504f843fc, 0x1823e150d, 0],
            [0x2f2f8ceb23faaf9d, 0x82d4a8c14f18b1a4, 0xdceebe5325877d01, 0x892aaea68d501d2b, 0x2943e79a6ce782a, 0x84641f9d29b1d236, 0x47e904bc25463754],
            [0x2bc2a90e94292eee, 0xa2d796725db72645, 0xda1aff90f513175f, 0x24a54c2b98166cbc, 0x31c91e7024c4d663, 0x55f05677d, 0, 0, 0, 0, 0, 0, 0, 0],
            [0xa18535e182cd4eee, 0x91ff7fa5b8e7c6d6, 0xa3149f3f1741b2f7, 0x959d1569d783684e, 0x263403f2f7944815, 0x8b10f1fd70bf0c9d, 0x288ae4d0a8cc0a6a],
        ),
    ];
    for (numerator, denominator, quotient, remainder) in CASES {
        assert_eq!(
            restoring_limb_div_rem(numerator, denominator),
            (quotient, remainder)
        );
    }
}

#[cfg(test)]
#[test]
fn shared_division_uses_the_full_product_numerator() {
    // Independent unsigned integer divmod of 2^512-1 and each divisor.
    for (denominator, quotient, remainder) in [
        (
            [0x61, 0x0, 0x0, 0x0],
            [
                0xa0fd5c5f02a3a0fd,
                0x2a3a0fd5c5f02a3,
                0x5c5f02a3a0fd5c5f,
                0xa0fd5c5f02a3a0fd,
                0x2a3a0fd5c5f02a3,
                0x5c5f02a3a0fd5c5f,
                0xa0fd5c5f02a3a0fd,
                0x2a3a0fd5c5f02a3,
            ],
            [0x22, 0x0, 0x0, 0x0],
        ),
        (
            [0x25, 0x0, 0x1, 0x0],
            [
                0xffffffffffff3a23,
                0xffffffffffffffff,
                0x558,
                0x0,
                0xffffffffffffffdb,
                0xffffffffffffffff,
                0x0,
                0x0,
            ],
            [0x1c98f0, 0x0, 0x0, 0x0],
        ),
        (
            [0x91, 0x0, 0x0, 0x8000000000000000],
            [
                0xfffffffffffffdbc,
                0xffffffffffffffff,
                0xffffffffffffffff,
                0xffffffffffffffff,
                0x1,
                0x0,
                0x0,
                0x0,
            ],
            [0x14883, 0x0, 0x0, 0x0],
        ),
    ] {
        let divisor = NonzeroDivisor::new(Uint256(denominator)).unwrap();
        let actual = fixed_limb_div_rem([u64::MAX; 8], divisor);
        assert_eq!((actual.0, actual.1.0), (quotient, remainder));
    }
}

#[cfg(test)]
mod product_fixed_division_tests {
    use super::*;
    use crate::fixed_exact::FixedExactDecimal;

    fn compact(value: u128, exp: i64, negative: bool) -> FixedExactDecimal {
        FixedExactDecimal::from_parts(
            Uint256([value as u64, (value >> 64) as u64, 0, 0]),
            exp,
            negative,
        )
    }

    fn canonical_parts(value: &FixedExactDecimal) -> (u128, i64, bool) {
        let mut exponent = value.exponent;
        let negative = value.negative;
        let mut coefficient = magnitude_u128(value);
        if coefficient == 0 {
            return (0, 0, false);
        }
        while coefficient.is_multiple_of(10) {
            coefficient /= 10;
            exponent += 1;
        }
        (coefficient, exponent, negative)
    }

    fn half_even(scale: i32) -> CompactDivisionKind {
        CompactDivisionKind::HalfEven(crate::DecimalScale::new(scale).unwrap())
    }

    fn calculate(
        a: &FixedExactDecimal,
        b: &FixedExactDecimal,
        kind: CompactDivisionKind,
    ) -> Result<FixedExactDecimal, CompactDivisionError> {
        let result = divide_fixed(a.as_operand(), b.as_operand(), kind)?.into_fixed();
        Ok(FixedExactDecimal::from_parts(
            result.coefficient,
            result.exponent,
            result.negative,
        ))
    }

    fn magnitude_u128(value: &FixedExactDecimal) -> u128 {
        let [lo, hi, third, fourth] = value.coefficient.0;
        assert_eq!([third, fourth], [0, 0]);
        (u128::from(hi) << 64) | u128::from(lo)
    }

    // Independent integer modulus first terminating decimal;
    // finite search sufficient for small denominators a,b tested.
    #[test]
    fn fixed_exact_matches_the_first_terminating_decimal_grid() {
        for a in 0u128..=64 {
            for b in 1u128..=64 {
                let sign = a % 2 != 0;
                let left = compact(a, -2, sign);
                let right = compact(b, -1, false);
                // Independently find the first decimal scale with integer
                // numerator; d <= 64 needs at most six decimal places if finite.
                let expected = (0..=6).find_map(|k| {
                    let scaled = a * 10u128.pow(k);
                    (scaled.is_multiple_of(b)).then_some(compact(
                        scaled / b,
                        -i64::from(k) - 1,
                        sign,
                    ))
                });
                let result = calculate(&left, &right, CompactDivisionKind::Exact);
                if let Some(expected) = expected {
                    let actual = result.unwrap();
                    assert_eq!(
                        canonical_parts(&actual),
                        canonical_parts(&expected),
                        "{a}/{b}"
                    );
                } else {
                    assert_eq!(result.err(), Some(CompactDivisionError::NonTerminating));
                }
            }
        }
    }

    // (10^38−2)/3 retains denominator 3;
    // 10^MIN/2=5×10^(MIN−1) is exact but unstorable.
    #[test]
    fn exact_division_uses_the_reduced_result_not_the_operand_bit_sum() {
        let ten38 = 10u128.pow(38);
        let a = compact(ten38 - 1, 0, false);
        for (b, expected) in [
            (3, 33333333333333333333333333333333333333),
            (10u128.pow(19) + 1, 9999999999999999999),
        ] {
            let b = compact(b, 0, true);
            let result = calculate(&a, &b, CompactDivisionKind::Exact).unwrap();
            assert_eq!(magnitude_u128(&result), expected);
            assert!(result.negative());
            assert_eq!(result.exponent(), 0);
        }
        let exact = |a: &FixedExactDecimal, b: &FixedExactDecimal| {
            calculate(a, b, CompactDivisionKind::Exact)
        };
        assert_eq!(
            exact(&compact(ten38 - 2, 0, false), &compact(3, 0, false)).err(),
            Some(CompactDivisionError::NonTerminating)
        );
        let wide = exact(&a, &compact(2, 0, false)).unwrap();
        assert_eq!(wide.exponent(), -1);
        let mut digits = coefficient_text(wide.coefficient.0);
        digits.reverse();
        assert_eq!(
            digits,
            format!("{}5", (ten38 - 1) / 2)
                .bytes()
                .map(|b| b - b'0')
                .collect::<Vec<_>>()
        );
        assert_eq!(
            exact(&compact(1, i64::MIN, false), &compact(2, 0, false)).err(),
            Some(CompactDivisionError::Unrepresentable)
        );
        let boundary = exact(&compact(10, i64::MIN, false), &compact(2, 0, false)).unwrap();
        assert_eq!(magnitude_u128(&boundary), 5);
        assert_eq!(boundary.exponent(), i64::MIN);
    }

    #[test]
    fn compact_quantum_uses_signed_neighbors_and_mathematical_midpoint() {
        for a in -32i128..=32 {
            for b in 1i128..=32 {
                enum Rounded {
                    Floor,
                    Ceil,
                    Even(i32),
                }
                for round in [
                    Rounded::Floor,
                    Rounded::Ceil,
                    Rounded::Even(0),
                    Rounded::Even(1),
                    Rounded::Even(6),
                ] {
                    let (kind, scale) = match round {
                        Rounded::Floor => (CompactDivisionKind::Floor, 0),
                        Rounded::Ceil => (CompactDivisionKind::Ceil, 0),
                        Rounded::Even(scale) => (half_even(scale), scale),
                    };
                    for left_shift in [-1i64, 0, 1] {
                        let left = compact(a.unsigned_abs(), left_shift, a < 0);
                        let right = compact(b as u128, 0, false);
                        let result = calculate(&left, &right, kind).unwrap();
                        let shift = left_shift + i64::from(scale);
                        let (n, d) = if shift < 0 {
                            (a, b * 10)
                        } else {
                            (a * 10i128.pow(shift as u32), b)
                        };
                        let lower = n.div_euclid(d);
                        let upper = lower + i128::from(lower * d != n);
                        let chosen = match round {
                            Rounded::Floor => lower,
                            Rounded::Ceil => upper,
                            Rounded::Even(_) => {
                                let midpoint = (lower + upper) * d;
                                if n * 2 < midpoint || (n * 2 == midpoint && lower % 2 == 0) {
                                    lower
                                } else {
                                    upper
                                }
                            }
                        };
                        let wanted = compact(chosen.unsigned_abs(), -i64::from(scale), chosen < 0);
                        assert_eq!(
                            canonical_parts(&result),
                            canonical_parts(&wanted),
                            "{a}/{b}, {kind:?}, scale {scale}, exp {left_shift}"
                        );
                    }
                }
            }
        }
    }

    // Decimal doubling is separate from production’s binary division and
    // avoids requiring a test bigint crate.
    fn coefficient_text(words: [u64; 4]) -> Vec<u8> {
        let mut digits = vec![0_u8];
        for word in words.into_iter().rev() {
            for bit in (0..64).rev() {
                let mut carry = ((word >> bit) & 1) as u8;
                for digit in &mut digits {
                    let n = *digit * 2 + carry;
                    *digit = n % 10;
                    carry = n / 10;
                }
                if carry != 0 {
                    digits.push(carry);
                }
            }
        }
        digits
    }

    fn assert_scale_38(
        a: &FixedExactDecimal,
        b: &FixedExactDecimal,
        expected: &[u8],
        negative: bool,
    ) {
        let result = divide_fixed(a.as_operand(), b.as_operand(), half_even(38))
            .expect("bounded scaled quotient")
            .into_fixed();
        assert_eq!(result.negative, negative);
        let mut actual = coefficient_text(result.coefficient.0);
        if actual != [0] {
            let delta = usize::try_from(38 + result.exponent).unwrap();
            actual.splice(..0, std::iter::repeat_n(0, delta));
        }
        assert_eq!(actual, expected);
    }

    #[test]
    fn compact_scale38_matches_decimal_long_division_for_small_signed_inputs() {
        for a in 1..=37_u32 {
            for b in 2..=11_u32 {
                let mut remainder = a % b;
                let mut expected: Vec<u8> = (a / b).to_string().bytes().map(|x| x - b'0').collect();
                for _ in 0..38 {
                    remainder *= 10;
                    expected.push((remainder / b) as u8);
                    remainder %= b;
                }
                expected.reverse();
                if remainder * 2 > b || remainder * 2 == b && expected[0] & 1 != 0 {
                    let mut carry = 1;
                    for digit in &mut expected {
                        carry += *digit;
                        *digit = carry % 10;
                        carry /= 10;
                    }
                    if carry != 0 {
                        expected.push(carry);
                    }
                }
                while expected.len() > 1 && expected.last() == Some(&0) {
                    expected.pop();
                }
                for negative in [false, true] {
                    assert_scale_38(
                        &compact(u128::from(a), 0, negative),
                        &compact(u128::from(b), 0, false),
                        &expected,
                        negative,
                    );
                }
            }
        }
    }

    #[test]
    fn compact_scale38_distinguishes_adjacent_half_ties_for_two_word_divisor() {
        let ten38 = 10u128.pow(38);
        let b = compact(ten38 - 1, 0, false);
        // Equivalent remainders obey 2r-b = -1 and +1, respectively.
        for (a, wanted) in [(ten38 / 2 - 1, ten38 / 2 - 1), (ten38 / 2, ten38 / 2 + 1)] {
            let expected: Vec<_> = wanted.to_string().bytes().rev().map(|x| x - b'0').collect();
            assert_scale_38(&compact(a, 0, false), &b, &expected, false);
        }
        // A scaled denominator requires 129 bits; it is ten below 2*a.
        let a = compact(u128::MAX, 0, false);
        let b = compact((u128::MAX - 5) / 5, 39, false);
        assert_scale_38(&a, &b, &[1], false);
        let exact_half = compact(u128::MAX / 5, 39, false);
        assert_scale_38(&a, &exact_half, &[0], false);
    }

    #[test]
    fn fixed_division_refuses_invalid_operands_or_overwide_results() {
        // The same large scale need not be materialized for an exact quotient.
        let exact = calculate(
            &compact(u128::MAX, 14, false),
            &compact(3, 0, false),
            half_even(38),
        )
        .unwrap();
        assert_eq!(magnitude_u128(&exact), u128::MAX / 3);
        assert_eq!(exact.exponent(), 14);

        for (a, b, kind, expected) in [
            (
                // division by zero has no exact quotient.
                compact(1, 0, false),
                compact(0, 0, false),
                CompactDivisionKind::Exact,
                CompactDivisionError::ZeroDivisor,
            ),
            (
                // even at MAX the quotient requires a 10^78
                // coefficient, exceeding its 256-bit storage width.
                compact(1, i64::MAX, false),
                compact(1, -78, false),
                CompactDivisionKind::Floor,
                CompactDivisionError::Unrepresentable,
            ),
            (
                // divmod((2^128−1)×10^52, 7) has
                // remainder 5 and a 298-bit quotient ending in 5.
                // Half-even increments it to end in 6, not removable 0.
                compact(u128::MAX, 14, false),
                compact(7, 0, false),
                half_even(38),
                CompactDivisionError::Unrepresentable,
            ),
        ] {
            assert_eq!(
                divide_fixed(a.as_operand(), b.as_operand(), kind).err(),
                Some(expected),
                "{kind:?}"
            );
        }
    }
}
