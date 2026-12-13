// SPDX-License-Identifier: Apache-2.0

mod normalized;
mod product;

pub use normalized::{
    FixedExactDecimal, FixedExactError, FixedExactOperation, fixed_decimal_arithmetic,
    separated_exact_sum_cannot_fit, separated_fixed_sum_cannot_fit,
};

pub(crate) use normalized::{
    mul_active, normalize_fixed, normalize_words, product_coefficient_words,
};

pub use product::fixed_product;
