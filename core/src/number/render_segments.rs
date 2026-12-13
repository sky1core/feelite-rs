// SPDX-License-Identifier: Apache-2.0
use feelite_decnum::{Uint256, fixed_decimal_coefficient::coefficient_into_decimal};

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
pub(crate) enum DigitDomain {
    Overflow,
    FractionalPrecision,
    Precision,
}

const PUBLIC_DECIMAL_PLACES: i64 = 38;

pub(super) fn scan_public_digits(
    coefficient: Uint256,
    exponent: i64,
    buffer: &mut [u8; MAX_PUBLIC_FORMAT_BYTES],
) -> Result<(), DigitDomain> {
    let first = coefficient_into_decimal(coefficient, buffer);
    let digits = &buffer[first..];
    let places = PUBLIC_DECIMAL_PLACES;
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
