// SPDX-License-Identifier: Apache-2.0

/// Use the default for zero and accept explicit limits only in range.
#[inline]
pub(crate) fn configured_limit(value: i64, default: usize) -> Option<usize> {
    if value == 0 {
        return Some(default);
    }
    usize::try_from(value).ok().filter(|&n| n <= default)
}

#[cfg(kani)]
mod configured_limits_kani {
    use super::configured_limit;

    #[kani::proof]
    fn configured_limits_match_checked_integer_conversions() {
        let value: i64 = kani::any();
        let default: usize = kani::any();
        let limit = configured_limit(value, default);
        if value < 0 {
            assert!(limit.is_none());
        } else if value == 0 {
            assert_eq!(limit, Some(default));
        } else if (value as u128) <= (default as u128) {
            assert_eq!(limit, Some(value as usize));
        } else {
            assert!(limit.is_none());
        }
        kani::cover!(value < 0);
        kani::cover!(value == 0);
    }
}
