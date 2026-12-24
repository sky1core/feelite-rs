// SPDX-License-Identifier: Apache-2.0

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
pub(super) const MAX_PUBLIC_FORMAT_BYTES: usize = 78;

#[inline]
#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    ensures out == (written as int + additional as int <= max_bytes as int),
))]
pub(crate) fn fits_output(written: usize, additional: usize, max_bytes: usize) -> bool {
    written <= max_bytes && additional <= max_bytes - written
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum DigitDomain {
    Overflow,
    FractionalPrecision,
    Precision,
}

pub(super) const PUBLIC_DECIMAL_PLACES: i64 = 38;
pub(super) const STORED_DECIMAL_PLACES: i64 = 2 * PUBLIC_DECIMAL_PLACES;
