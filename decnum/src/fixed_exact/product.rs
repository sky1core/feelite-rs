// SPDX-License-Identifier: Apache-2.0

use super::{
    ExactDecimal, ExactDecimalRef, FixedExactError,
    normalized::{Coefficient, Width, normalize},
    product_coefficient_words,
};
use crate::{
    Uint256,
    decimal_factors::{DecimalFactor, remove_factors},
};

#[cfg(verus_keep_ghost)]
use vstd::{arithmetic::power::pow, prelude::*};
#[cfg(verus_keep_ghost)]
mod factor_proof;

#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    ensures out.1 <= 255, out.2 <= 255,
        crate::magnitude(value) == crate::magnitude(out.0)
            * pow(2, out.1 as nat) * pow(5, out.2 as nat),
        (crate::magnitude(value) > 0 ==> crate::magnitude(out.0) > 0
            && crate::magnitude(out.0) % 2 != 0
            && crate::magnitude(out.0) % 5 != 0),
        (crate::magnitude(value) == 0 ==> crate::magnitude(out.0) == 0
            && out.1 == 255 && out.2 == 255),
))]
fn split_factors(value: Uint256) -> (Uint256, u32, u32) {
    let (odd, twos) = remove_factors(value, DecimalFactor::Two, 255);
    let (residual, fives) = remove_factors(odd, DecimalFactor::Five, 255);
    #[cfg(verus_keep_ghost)]
    proof! {
        crate::prefix_range(value.0, 4);
        crate::prefix_range(odd.0, 4);
        if crate::magnitude(value) > 0 && twos == 255 {
            crate::decimal_factors::proof_math::factor_cap_complete(
                crate::magnitude(value), crate::magnitude(odd), 2,
            );
        }
        if crate::magnitude(odd) > 0 && fives == 255 {
            crate::decimal_factors::proof_math::factor_cap_complete(
                crate::magnitude(odd), crate::magnitude(residual), 5,
            );
        }
        factor_proof::compose_factors(
            crate::magnitude(value), crate::magnitude(odd), crate::magnitude(residual),
            twos as nat, fives as nat,
        );
    }
    (residual, twos, fives)
}

trait ProductWorkspace: Sized {
    fn from_words(words: &[u64]) -> Self;
    fn multiply(&mut self, words: &[u64]) -> Result<(), FixedExactError>;
    fn finish(self, exponent: i128, negative: bool) -> Result<ExactDecimal, FixedExactError>;
}

macro_rules! scalar_product {
    ($scalar:ty) => {
        impl ProductWorkspace for $scalar {
            #[inline]
            fn from_words(words: &[u64]) -> Self {
                Self::read(words)
            }

            #[inline]
            fn multiply(&mut self, words: &[u64]) -> Result<(), FixedExactError> {
                *self *= Self::read(words);
                Ok(())
            }

            fn finish(
                self,
                exponent: i128,
                negative: bool,
            ) -> Result<ExactDecimal, FixedExactError> {
                normalize(self, exponent, negative)
            }
        }
    };
}

scalar_product!(u64);
scalar_product!(u128);

struct FactoredProduct {
    coefficient: Uint256,
    twos: i128,
    fives: i128,
}

impl ProductWorkspace for FactoredProduct {
    fn from_words(words: &[u64]) -> Self {
        let (coefficient, twos, fives) = split_factors(Uint256::read(words));
        Self {
            coefficient,
            twos: i128::from(twos),
            fives: i128::from(fives),
        }
    }

    fn multiply(&mut self, words: &[u64]) -> Result<(), FixedExactError> {
        let (residual, twos, fives) = split_factors(Uint256::read(words));
        self.twos += i128::from(twos);
        self.fives += i128::from(fives);
        let [a, b, c, d, e, f, g, h] = product_coefficient_words(self.coefficient, residual);
        if e | f | g | h != 0 {
            return Err(FixedExactError::Unrepresentable);
        }
        self.coefficient = Uint256([a, b, c, d]);
        Ok(())
    }

    fn finish(self, exponent: i128, negative: bool) -> Result<ExactDecimal, FixedExactError> {
        let Self {
            mut coefficient,
            twos,
            fives,
        } = self;
        let exponent = exponent + twos.min(fives);
        let factor = if twos > fives { 2 } else { 5 };
        let excess = (twos - fives).unsigned_abs();
        if excess > 255 {
            return Err(FixedExactError::Unrepresentable);
        }
        for _ in 0..excess {
            let (next, fits) = coefficient.mul_word(factor);
            if !fits {
                return Err(FixedExactError::Unrepresentable);
            }
            coefficient = next;
        }
        normalize(coefficient, exponent, negative)
    }
}

#[inline]
fn accumulate<'a, W: ProductWorkspace>(
    first: ExactDecimalRef<'a>,
    rest: impl Iterator<Item = ExactDecimalRef<'a>>,
) -> Result<ExactDecimal, FixedExactError> {
    let (words, exponent, mut negative) = first.parts();
    let mut exponent = i128::from(exponent);
    let mut product = W::from_words(words);
    for input in rest {
        let (words, place, sign) = input.parts();
        exponent += i128::from(place);
        negative ^= sign;
        product.multiply(words)?;
    }
    product.finish(exponent, negative)
}

#[inline]
pub fn fixed_product<'a>(
    mut operands: impl Iterator<Item = ExactDecimalRef<'a>> + Clone,
) -> Result<ExactDecimal, FixedExactError> {
    let Some(first) = operands.next() else {
        return normalize(1u64, 0, false);
    };
    let mut bits = 0u32;
    for input in core::iter::once(first).chain(operands.clone()) {
        if input.is_zero() {
            return normalize(0u64, 0, false);
        }
        let input_bits = input.bit_len();
        if input_bits > 1 {
            bits = bits.saturating_add(input_bits);
        }
    }
    match Width::for_bits(bits) {
        Width::Word => accumulate::<u64>(first, operands),
        Width::DoubleWord => accumulate::<u128>(first, operands),
        Width::EightWords => accumulate::<FactoredProduct>(first, operands),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::fixed_exact::FixedExactDecimal;

    const ONE: Uint256 = Uint256([1, 0, 0, 0]);

    fn base_65536_product(a: [u64; 4], b: [u64; 4]) -> [u64; 8] {
        let digit = |words: [u64; 4], i: usize| (words[i / 4] >> (16 * (i % 4))) & 0xffff;
        let mut product = [0; 32];
        for i in 0..16 {
            for j in 0..16 {
                product[i + j] += digit(a, i) * digit(b, j);
            }
        }
        for i in 0..31 {
            product[i + 1] += product[i] >> 16;
            product[i] &= 0xffff;
        }
        let mut out = [0; 8];
        for (i, value) in product.into_iter().enumerate() {
            out[i / 4] |= value << (16 * (i % 4));
        }
        out
    }

    #[test]
    fn real_product_kernel_matches_independent_digit_convolution() {
        let mut state = 0x94d049bb133111ebu64;
        let mut next = || {
            state ^= state << 13;
            state ^= state >> 7;
            state ^= state << 17;
            state
        };
        for i in 0..2048usize {
            let a = core::array::from_fn(|j| if (i >> j) & 1 == 0 { 0 } else { next() });
            let b = core::array::from_fn(|j| if (i >> (j + 4)) & 1 == 0 { 0 } else { next() });
            assert_eq!(
                product_coefficient_words(Uint256(a), Uint256(b)),
                base_65536_product(a, b),
                "{a:?} * {b:?}"
            );
        }
    }

    #[test]
    fn exact_product_cancels_decimal_exponents_and_cross_operand_factors() {
        let decimal = |coefficient, exponent| FixedExactDecimal {
            coefficient,
            exponent,
            negative: false,
        };
        let word = |n| Uint256([n, 0, 0, 0]);
        let tiny = decimal(ONE, i64::MIN);
        let huge = decimal(ONE, i64::MAX);
        let top_bit = decimal(Uint256([0, 0, 0, 1 << 63]), 0);
        let two = decimal(word(2), 0);
        let five = decimal(word(5), 0);
        let run = |first: &FixedExactDecimal, rest: &[&FixedExactDecimal]| {
            let operands =
                core::iter::once(first.as_operand()).chain(rest.iter().map(|n| n.as_operand()));
            fixed_product(operands)
                .map(ExactDecimal::into_fixed)
                .map(|n| (n.coefficient.0, n.exponent, n.negative))
        };

        assert_eq!(run(&tiny, &[]), Ok((ONE.0, i64::MIN, false)));
        let negative_fifty = FixedExactDecimal {
            coefficient: word(50),
            exponent: -1,
            negative: true,
        };
        assert_eq!(run(&negative_fifty, &[]), Ok((word(5).0, 0, true)));
        assert_eq!(run(&negative_fifty, &[&two]), Ok((ONE.0, 1, true)));

        for input in [[&tiny, &tiny, &huge, &huge], [&huge, &huge, &tiny, &tiny]] {
            assert_eq!(run(input[0], &input[1..]), Ok((ONE.0, -2, false)));
        }
        assert_eq!(
            run(&top_bit, &[&two, &five]),
            Ok((top_bit.coefficient.0, 1, false))
        );

        // 2^256 has no exact coefficient of at most 256 bits
        // at any decimal exponent, unless another factor pairs with a 2.
        assert_eq!(
            run(&top_bit, &[&two]),
            Err(FixedExactError::Unrepresentable)
        );
        // The exact coefficient 1 at exponent MIN-1 has no
        // storable representation, just like the overwide result above.
        assert_eq!(
            run(&tiny, &[&decimal(ONE, -1)]),
            Err(FixedExactError::Unrepresentable)
        );
    }

    #[test]
    fn product_preserves_sign_and_zero_across_scalar_widths() {
        let three = FixedExactDecimal::from_i64(-3);
        let zero = FixedExactDecimal {
            coefficient: Uint256([0; 4]),
            exponent: i64::MIN,
            negative: true,
        };
        for shift in [61, 62, 125, 126] {
            let coefficient = 1u128 << shift;
            let words = [coefficient as u64, (coefficient >> 64) as u64];
            let input = ExactDecimalRef::from_narrow(&words, -2, false);
            let expected = 3u128 << shift;
            let actual = fixed_product([input, three.as_operand()].into_iter())
                .unwrap()
                .into_fixed();
            assert_eq!(
                actual.coefficient.0,
                [expected as u64, (expected >> 64) as u64, 0, 0]
            );
            assert_eq!((actual.exponent, actual.negative), (-2, true));
            let actual_zero =
                fixed_product([input, three.as_operand(), zero.as_operand()].into_iter())
                    .unwrap()
                    .into_fixed();
            assert_eq!(
                (
                    actual_zero.coefficient.0,
                    actual_zero.exponent,
                    actual_zero.negative
                ),
                ([0; 4], 0, false)
            );
        }
    }

    #[test]
    fn scalar_product_pads_at_the_upper_storage_exponent() {
        let a = FixedExactDecimal::from_parts(ONE, i64::MAX, false);
        let b = FixedExactDecimal::from_parts(ONE, 38, false);
        let product = fixed_product([a.as_operand(), b.as_operand()].into_iter())
            .unwrap()
            .into_fixed();
        let coefficient = 10u128.pow(38);
        assert_eq!(
            (product.coefficient.0, product.exponent, product.negative),
            (
                [coefficient as u64, (coefficient >> 64) as u64, 0, 0],
                i64::MAX,
                false
            )
        );
        let c = FixedExactDecimal::from_parts(ONE, 78, false);
        assert!(matches!(
            fixed_product([a.as_operand(), c.as_operand()].into_iter()),
            Err(FixedExactError::Unrepresentable)
        ));
    }
}
