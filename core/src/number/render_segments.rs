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

pub(super) fn check_digits(digits: &[u8], exponent: i64, places: i64) -> Result<(), DigitDomain> {
    let integer_digits = digits.len() as i128 + i128::from(exponent);
    if integer_digits > i128::from(places) || integer_digits <= -i128::from(places) {
        return Err(DigitDomain::Overflow);
    }
    let exp = exponent.max(-places);
    let strip = i128::from(exp) - i128::from(exponent);
    let keep = digits.len() - strip as usize;
    if digits[keep..].iter().any(|&digit| digit != b'0') {
        return Err(DigitDomain::FractionalPrecision);
    }
    let first = (places as usize).min(keep);
    if digits[first..keep].iter().any(|&digit| digit != b'0') {
        return Err(DigitDomain::Precision);
    }
    Ok(())
}
