// SPDX-License-Identifier: Apache-2.0

use std::num::NonZeroU64;

use crate::Number;
use feelite_decnum::{
    fixed_exact::FixedExactDecimal,
    payload::integer_words,
    wide::mean::{
        decimal_alignment_steps, exponent_gap,
        limb_workspace::{
            SignedWords, add_into, add_magnitudes, multiply_into, scale_into,
            subtract_ordered_magnitudes,
        },
    },
};

/// The minimum exponent of the nonzero operands shared by planning and the moments fold.
#[derive(Clone, Copy)]
struct Basis(i64);

impl Basis {
    fn sample_shift(self, exponent: i64) -> u64 {
        exponent_gap(exponent, self.0) as u64
    }

    fn squared_exponent(self) -> i128 {
        i128::from(self.0) * 2
    }
}

struct Slot<'a> {
    data: &'a mut [u64],
    used: usize,
}

impl Slot<'_> {
    fn words(&self) -> &[u64] {
        &self.data[..self.used]
    }
}

pub(super) struct Plan {
    values: Vec<FixedExactDecimal>,
    aligned_words: u128,
    base: Basis,
    samples: u64,
    denominator: NonZeroU64,
}

pub(super) struct VarianceNumerator {
    words: Vec<u64>,
    exponent: i128,
}

impl VarianceNumerator {
    pub(super) fn coefficient_words(&self) -> &[u64] {
        &self.words
    }

    pub(super) fn exponent(&self) -> i128 {
        self.exponent
    }
}

impl Plan {
    pub(super) fn prepare<'a>(count: usize, input: impl IntoIterator<Item = &'a Number>) -> Self {
        // stddev returns early below two samples; validated list and call
        // sizes are at most 2^20, so n(n−1) is nonzero and fits in u64.
        let samples = count as u64;
        let denominator = NonZeroU64::MIN.saturating_add(samples * (samples - 1) - 1);
        let values = super::nonzero_terms(count, input);
        let base = Basis(values.iter().map(|value| value.exponent).min().unwrap_or(0));
        let mut aligned_words = 0;
        for value in &values {
            let words = &value.coefficient.0[..integer_words(&value.coefficient.0)];
            let shift = u128::from(base.sample_shift(value.exponent));
            aligned_words = aligned_words.max(words.len() as u128 + decimal_alignment_steps(shift));
        }
        Self {
            base,
            samples,
            denominator,
            values,
            aligned_words,
        }
    }

    /// At a shared exponent e, let q_i = x_i / 10^e. Sample variance
    /// before its sole rounding (sqrt) is
    /// (n * sum(q_i²) - sum(q_i)²) * 10^(2e) / (n * (n-1)).
    pub(super) fn calculate(self) -> (VarianceNumerator, NonZeroU64) {
        // A u64 sample count adds one limb at most to each moment, yielding
        // two limbs over twice the aligned width and one spare carry limb.
        let width = 2 * self.aligned_words as usize + 3;
        let mut workspace = vec![0; 6 * width];
        // Keep the first physical slot for the final numerator so ownership
        // can be transferred without copying or allocating a second Vec.
        let (result, tail) = workspace.split_at_mut(width);

        let (aligned, tail) = tail.split_at_mut(width);
        let (square, tail) = tail.split_at_mut(width);
        let (sum, tail) = tail.split_at_mut(width);
        let (squares, alternate) = tail.split_at_mut(width);
        let mut alternate = alternate;
        let mut sum = Slot { data: sum, used: 0 };
        let mut squares = Slot {
            data: squares,
            used: 0,
        };
        let mut sum_negative = false;
        for &value in &self.values {
            let shift = self.base.sample_shift(value.exponent);
            let used = scale_into(&value.coefficient.0, shift, aligned);
            let sample = SignedWords {
                words: &aligned[..used],
                negative: used != 0 && value.negative,
            };
            let used_square = multiply_into(sample.words, sample.words, square);
            let (sum_used, next_sum_negative) = add_into(
                SignedWords {
                    words: sum.words(),
                    negative: sum_negative,
                },
                sample,
                alternate,
            );
            let squares_used = add_magnitudes(squares.words(), &square[..used_square], sum.data);
            let previous_squares = squares.data;
            squares = Slot {
                data: sum.data,
                used: squares_used,
            };
            sum = Slot {
                data: alternate,
                used: sum_used,
            };
            alternate = previous_squares;
            sum_negative = next_sum_negative;
        }

        let left = multiply_into(&[self.samples], squares.words(), aligned);
        let right = multiply_into(sum.words(), sum.words(), square);
        // Cauchy–Schwarz: n * sum(x_i²) >= sum(x_i)²; both inputs
        // are moments of the same n aligned samples. Subtract in that order.
        let numerator_used =
            subtract_ordered_magnitudes(&aligned[..left], &square[..right], result);

        workspace.truncate(numerator_used);

        let output = VarianceNumerator {
            exponent: if numerator_used == 0 {
                0
            } else {
                self.base.squared_exponent()
            },
            words: workspace,
        };

        (output, self.denominator)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use feelite_decnum::Uint256;

    fn exact_sample_ratio(values: &[FixedExactDecimal]) -> (VarianceNumerator, u64) {
        let numbers: Vec<_> = values
            .iter()
            .map(|value| {
                Number::from_fixed(
                    &mut crate::number::WideSlots::default(),
                    value.coefficient,
                    value.exponent,
                    value.negative,
                )
            })
            .collect();
        let plan = Plan::prepare(numbers.len(), &numbers);
        let (numerator, denominator) = plan.calculate();
        (numerator, denominator.get())
    }

    fn number(coefficient: i128, exponent: i64) -> FixedExactDecimal {
        let magnitude = coefficient.unsigned_abs();
        FixedExactDecimal {
            coefficient: Uint256([magnitude as u64, (magnitude >> 64) as u64, 0, 0]),
            exponent,
            negative: coefficient < 0,
        }
    }

    #[test]
    fn sample_ratio_crosses_eight_word_moments_and_trims_the_difference() {
        let max = number(10_i128.pow(38) - 1, 0);
        let mut inputs = [max; 13];
        inputs[0] = number(1, -38);
        for (samples, denominator, words) in [
            (
                12,
                132,
                [
                    0xd1de_f180_0000_000b,
                    0x5672_7517_e62d_327c,
                    0x3a98_a535_912d_01d4,
                    0x2af3_727d_f675_343a,
                    0x581f_896f_0cc0_c611,
                    0x805f_b120_4bd3_fc5d,
                    0x00e3_5398_cc3a_b406,
                    0x1500_b020_c091_de1a,
                ],
            ),
            (
                13,
                156,
                [
                    0xe4f3_3600_0000_000c,
                    0xd2ab_6877_29a5_ab70,
                    0x3fec_5723_2a02_8da1,
                    0x1795_3715_0cdc_f328,
                    0x48dc_95ed_8246_a987,
                    0x4639_d880_52b8_b637,
                    0xa3e0_b849_98fa_38c1,
                    0x16e9_7a52_4670_9533,
                ],
            ),
        ] {
            let (result, actual_denominator) = exact_sample_ratio(&inputs[..samples]);
            assert_eq!(actual_denominator, denominator);
            assert_eq!(result.exponent(), -76);
            assert_eq!(result.coefficient_words(), &words);
        }
    }

    fn small(wide: &VarianceNumerator) -> u128 {
        let words = wide.coefficient_words();
        assert!(words.len() <= 2);
        u128::from(words.first().copied().unwrap_or_default())
            | (u128::from(words.get(1).copied().unwrap_or_default()) << 64)
    }

    #[test]
    fn sample_ratio_equals_independent_sum_of_pairwise_squared_differences() {
        for values in [
            &[(1, 0), (2, 0)][..],
            &[(0, -5), (-9, -1), (1, 0), (-23, -1)],
            &[(-15, -1), (-150, -2), (-1500, -3)],
            &[(1, 1), (2, 1), (1, 2)],
            &[(-4, 0), (4, 0), (-2, 0), (2, 0), (0, 0)],
            &[(0, 0), (0, 0), (0, 0)],
        ] {
            let b = values
                .iter()
                .filter_map(|&(v, exp)| (v != 0).then_some(exp))
                .min()
                .unwrap_or_default();
            let aligned: Vec<_> = values
                .iter()
                .map(|&(v, exp)| {
                    if v == 0 {
                        0
                    } else {
                        v * 10_i128.pow((exp - b) as u32)
                    }
                })
                .collect();
            let mut numerator = 0;
            for i in 0..aligned.len() {
                for j in i + 1..aligned.len() {
                    numerator += (aligned[i] - aligned[j]).pow(2);
                }
            }
            let nums: Vec<_> = values.iter().map(|&(v, e)| number(v, e)).collect();
            let (a, d) = exact_sample_ratio(&nums);
            assert_eq!(
                (small(&a), a.exponent()),
                (
                    numerator as u128,
                    if numerator == 0 { 0 } else { 2 * i128::from(b) }
                )
            );
            assert_eq!(d, (nums.len() * (nums.len() - 1)) as u64);
        }
    }

    #[test]
    fn translated_wide_ordinates_cancel_before_the_variance_is_published() {
        for (exponent, lows, expected) in [
            (-38, vec![7, 8, 9], 6),
            (37, [vec![2], vec![1; 17], vec![3; 17]].concat(), 1190),
        ] {
            for negative in [false, true] {
                let values: Vec<_> = lows
                    .iter()
                    .map(|&low| FixedExactDecimal {
                        coefficient: Uint256([low, 1, 2, 1 << 57]),
                        exponent,
                        negative,
                    })
                    .collect();
                let (n, d) = exact_sample_ratio(&values);
                assert_eq!(
                    (small(&n), n.exponent()),
                    (expected, 2 * i128::from(exponent))
                );
                assert_eq!(u128::from(d), expected);
            }
        }
    }

    #[test]
    fn mixed_exponent_wide_neighbors_cancel_to_one_at_the_aligned_radix() {
        for negative in [false, true] {
            // x=(2^192+3)*10^-1, y=(10*2^192+31)*10^-2.
            // The exact pairwise difference is 10^-2 regardless of sign.
            let values = [
                FixedExactDecimal {
                    coefficient: Uint256([3, 0, 0, 1]),
                    exponent: -1,
                    negative,
                },
                FixedExactDecimal {
                    coefficient: Uint256([31, 0, 0, 10]),
                    exponent: -2,
                    negative,
                },
            ];
            let (n, d) = exact_sample_ratio(&values);
            assert_eq!((small(&n), n.exponent(), d), (1, -4, 2));
        }
    }

    #[test]
    fn multiply_propagates_carry_across_33_limbs() {
        let width = 33;
        let input = vec![u64::MAX; width];
        let mut actual = vec![0; width + 1];
        assert_eq!(multiply_into(&[3], &input, &mut actual), width + 1);
        // 3(B^width - 1) = 2B^width + (B^width - 3).
        let mut expected = vec![u64::MAX; width];
        expected[0] -= 2;
        expected.push(2);
        assert_eq!(actual, expected);
    }
}
