// SPDX-License-Identifier: Apache-2.0

use core::cmp::Ordering;

use super::{
    ExactDecimalRef,
    normalized::Width,
    sum::{Alignment, SignedCoefficient},
};
use crate::fixed_compare::exact_decimal_order;

pub struct MedianPositions {
    pub higher: usize,
    pub lower: Option<usize>,
}

trait MedianKey<'a>: Ord {
    fn from_operand(operand: ExactDecimalRef<'a>, minimum: i64) -> Self;
}

impl<'a, K: SignedCoefficient> MedianKey<'a> for K {
    #[inline]
    fn from_operand(operand: ExactDecimalRef<'a>, minimum: i64) -> Self {
        K::scaled(operand, minimum)
    }
}

struct DecimalOrderKey<'a>(ExactDecimalRef<'a>);

impl<'a> MedianKey<'a> for DecimalOrderKey<'a> {
    #[inline]
    fn from_operand(operand: ExactDecimalRef<'a>, _: i64) -> Self {
        Self(operand)
    }
}

impl Ord for DecimalOrderKey<'_> {
    #[inline]
    fn cmp(&self, other: &Self) -> Ordering {
        exact_decimal_order(self.0, other.0).cmp(&0)
    }
}

impl PartialOrd for DecimalOrderKey<'_> {
    #[inline]
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

impl PartialEq for DecimalOrderKey<'_> {
    #[inline]
    fn eq(&self, other: &Self) -> bool {
        self.cmp(other) == Ordering::Equal
    }
}

impl Eq for DecimalOrderKey<'_> {}

#[inline]
fn middle_positions<'a, K: MedianKey<'a>>(
    operands: impl Iterator<Item = ExactDecimalRef<'a>>,
    count: usize,
    minimum: i64,
) -> MedianPositions {
    let mut entries = Vec::with_capacity(count);
    for operand in operands {
        entries.push((K::from_operand(operand, minimum), entries.len()));
    }
    let middle = entries.len() / 2;
    let even = entries.len().is_multiple_of(2);
    let (left, higher, _) = entries.select_nth_unstable(middle);
    let higher = higher.1;
    let lower = if even {
        left.iter().max().map(|entry| entry.1)
    } else {
        None
    };
    MedianPositions { higher, lower }
}

#[inline]
pub fn median_positions<'a>(
    operands: impl Iterator<Item = ExactDecimalRef<'a>> + Clone,
    count: usize,
) -> MedianPositions {
    let alignment = Alignment::inspect(operands.clone());
    match alignment.width(0) {
        Width::Word => middle_positions::<i64>(operands, count, alignment.minimum),
        Width::DoubleWord => middle_positions::<i128>(operands, count, alignment.minimum),
        Width::EightWords => {
            middle_positions::<DecimalOrderKey<'a>>(operands, count, alignment.minimum)
        }
    }
}

#[cfg(kani)]
#[path = "median_kani.rs"]
mod median_kani;
