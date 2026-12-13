// SPDX-License-Identifier: Apache-2.0
use crate::fixed_exact::FixedExactDecimal;

/// A strictly positive fixed decimal, shared by logarithms and power kernels.
#[derive(Clone, Copy)]
pub struct PositiveDecimal(FixedExactDecimal);

impl PositiveDecimal {
    pub fn new(value: FixedExactDecimal) -> Option<Self> {
        (!value.negative && !value.coefficient.is_zero()).then_some(Self(value))
    }

    /// The magnitude of a fixed decimal, if it is nonzero.
    pub fn magnitude(mut value: FixedExactDecimal) -> Option<Self> {
        value.negative = false;
        Self::new(value)
    }

    pub fn get(self) -> FixedExactDecimal {
        self.0
    }
}
