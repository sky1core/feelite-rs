// SPDX-License-Identifier: Apache-2.0

use super::{FixedExactDecimal, FixedExactError, normalize_fixed, product_coefficient_words};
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

pub fn fixed_product(
    first: FixedExactDecimal,
    rest: impl Iterator<Item = FixedExactDecimal> + Clone,
) -> Result<FixedExactDecimal, FixedExactError> {
    if first.coefficient.is_zero() || rest.clone().any(|row| row.coefficient.is_zero()) {
        return Ok(FixedExactDecimal {
            coefficient: Uint256([0; 4]),
            exponent: 0,
            negative: false,
        });
    }
    // At most isize::MAX bytes of references are addressable in the
    // input slice. The exponent plus at most 255 factors per row therefore
    // fits i128 on every supported target.
    let mut exponent = i128::from(first.exponent);
    let mut negative = first.negative;
    let (mut coefficient, initial_twos, initial_fives) = split_factors(first.coefficient);
    let mut twos = i128::from(initial_twos);
    let mut fives = i128::from(initial_fives);
    for input in rest {
        let (residual, input_twos, input_fives) = split_factors(input.coefficient);
        exponent += i128::from(input.exponent);
        negative ^= input.negative;
        twos += i128::from(input_twos);
        fives += i128::from(input_fives);
        let [a, b, c, d, e, f, g, h] = product_coefficient_words(coefficient, residual);
        if e | f | g | h != 0 {
            return Err(FixedExactError::Unrepresentable);
        }
        coefficient = Uint256([a, b, c, d]);
    }

    exponent += twos.min(fives);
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
    normalize_fixed(coefficient, exponent, negative)
}

#[cfg(test)]
mod tests {
    use super::*;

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
            fixed_product(*first, rest.iter().map(|&&n| n))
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
}
