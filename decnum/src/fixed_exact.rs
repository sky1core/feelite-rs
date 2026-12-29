// SPDX-License-Identifier: Apache-2.0

mod median;
pub(crate) mod normalized;
mod product;
mod sum;

pub use normalized::{
    ExactDecimal, ExactDecimalRef, FixedExactDecimal, FixedExactError, FixedExactOperation,
    NarrowDecimal, exact_arithmetic, separated_exact_sum_cannot_fit,
    separated_fixed_sum_cannot_fit,
};

pub(crate) use normalized::{mul_active, normalize_words, product_coefficient_words};

pub use median::{MedianPositions, median_positions};
pub use product::fixed_product;
pub use sum::{SumPath, sum_by_width};
