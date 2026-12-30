// SPDX-License-Identifier: Apache-2.0

use super::{
    ExactDecimal, ExactDecimalRef, FixedExactError, NarrowDecimal,
    normalized::{Width, normalize},
};
use crate::{
    DecimalScale,
    decimal_limb::{MAX_POWER10_SHIFT, power10_u128, scaled_bit_bound, small_power10},
    fixed_division::{CompactDivisionKind, divide_fixed},
    payload::{read_u64, read_u128},
};
use core::num::NonZeroU64;

pub struct NarrowSum(NarrowDecimal);

impl NarrowSum {
    pub fn exact(self) -> Result<ExactDecimal, FixedExactError> {
        let NarrowDecimal {
            coefficient,
            exponent,
            negative,
        } = self.0;
        normalize(coefficient, i128::from(exponent), negative)
    }

    pub fn rounded(
        self,
        divisor: NonZeroU64,
        scale: DecimalScale,
    ) -> Result<ExactDecimal, FixedExactError> {
        let NarrowDecimal {
            coefficient,
            exponent,
            negative,
        } = self.0;
        let numerator = [coefficient as u64, (coefficient >> 64) as u64];
        let denominator = [divisor.get(), 0];
        divide_fixed(
            ExactDecimalRef::from_narrow(&numerator, exponent, negative),
            ExactDecimalRef::from_narrow(&denominator, 0, false),
            CompactDivisionKind::HalfEven(scale),
        )
        .map_err(|_| FixedExactError::Unrepresentable)
    }
}

pub(super) trait SignedCoefficient: Default + Copy + Ord {
    fn plus(self, other: Self) -> Self;
    fn scaled(operand: ExactDecimalRef<'_>, minimum: i64) -> Self;
    fn magnitude_and_sign(self) -> (u128, bool);
}

macro_rules! scalar_accumulator {
    ($signed:ty, $unsigned:ty, $read:ident, $power:ident) => {
        impl SignedCoefficient for $signed {
            #[inline]
            fn plus(self, other: Self) -> Self {
                self + other
            }

            #[inline]
            fn scaled(operand: ExactDecimalRef<'_>, minimum: i64) -> Self {
                let (words, exponent, negative) = operand.parts();
                if words.is_empty() {
                    return 0;
                }
                let places = (i128::from(exponent) - i128::from(minimum)) as u32;
                let coefficient = $read(words);
                let magnitude = if places == 0 {
                    coefficient
                } else {
                    coefficient * $power(places)
                } as Self;
                if negative { -magnitude } else { magnitude }
            }

            fn magnitude_and_sign(self) -> (u128, bool) {
                let magnitude = if self < 0 { -self } else { self };
                (u128::from(magnitude as $unsigned), self < 0)
            }
        }
    };
}

scalar_accumulator!(i64, u64, read_u64, small_power10);
scalar_accumulator!(i128, u128, read_u128, power10_u128);

#[inline]
fn accumulate<'a, A: SignedCoefficient>(
    operands: impl Iterator<Item = ExactDecimalRef<'a>>,
    minimum: i64,
) -> NarrowSum {
    let mut total = A::default();
    for operand in operands {
        total = total.plus(A::scaled(operand, minimum));
    }
    let (coefficient, negative) = total.magnitude_and_sign();
    NarrowSum(NarrowDecimal {
        coefficient,
        exponent: if coefficient == 0 { 0 } else { minimum },
        negative,
    })
}

pub(super) struct Alignment {
    pub(super) minimum: i64,
    maximum: i64,
    bits: u32,
    nonzero: usize,
}

impl Alignment {
    #[inline]
    pub(super) fn inspect<'a>(operands: impl Iterator<Item = ExactDecimalRef<'a>>) -> Self {
        let mut shape = Self {
            minimum: i64::MAX,
            maximum: i64::MIN,
            bits: 0,
            nonzero: 0,
        };
        for operand in operands {
            if !operand.is_zero() {
                let (_, exponent, _) = operand.parts();
                shape.minimum = shape.minimum.min(exponent);
                shape.maximum = shape.maximum.max(exponent);
                shape.bits = shape.bits.max(operand.bit_len());
                shape.nonzero = shape.nonzero.saturating_add(1);
            }
        }
        shape
    }

    #[inline]
    pub(super) fn width(&self, extra_bits: u32) -> Width {
        if self.nonzero == 0 {
            return Width::Word;
        }
        let gap = i128::from(self.maximum) - i128::from(self.minimum);
        if gap > i128::from(MAX_POWER10_SHIFT) {
            return Width::EightWords;
        }
        Width::for_bits(scaled_bit_bound(self.bits, gap as usize) + extra_bits + 1)
    }
}

pub enum SumPath {
    Scalar(NarrowSum),
    Expanded,
}

#[inline]
pub fn sum_by_width<'a>(operands: impl Iterator<Item = ExactDecimalRef<'a>> + Clone) -> SumPath {
    let alignment = Alignment::inspect(operands.clone());
    if alignment.nonzero == 0 {
        return SumPath::Scalar(NarrowSum(NarrowDecimal {
            coefficient: 0,
            exponent: 0,
            negative: false,
        }));
    }
    let count_bits = usize::BITS - (alignment.nonzero - 1).leading_zeros();
    match alignment.width(count_bits) {
        Width::Word => SumPath::Scalar(accumulate::<i64>(operands, alignment.minimum)),
        Width::DoubleWord => SumPath::Scalar(accumulate::<i128>(operands, alignment.minimum)),
        Width::EightWords => SumPath::Expanded,
    }
}

#[test]
fn same_exponent_sums_use_the_available_signed_width() {
    for (bit, width) in [(61, Width::Word), (125, Width::DoubleWord)] {
        let coefficient = 1u128 << bit;
        let words = [coefficient as u64, (coefficient >> 64) as u64];
        let operand = ExactDecimalRef::from_narrow(&words, 0, false);
        let operands = [operand, operand].into_iter();
        let alignment = Alignment::inspect(operands.clone());
        assert_eq!(alignment.width(1), width);
        let SumPath::Scalar(total) = sum_by_width(operands) else {
            panic!("2^{bit} fits the signed scalar width after doubling");
        };
        let actual = total.exact().unwrap().into_fixed();
        let expected = 1u128 << (bit + 1);
        assert_eq!(
            actual.coefficient.0,
            [expected as u64, (expected >> 64) as u64, 0, 0]
        );
        assert_eq!(actual.exponent, 0);
        assert!(!actual.negative);
    }
}
