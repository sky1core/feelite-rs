// SPDX-License-Identifier: Apache-2.0

/// Increment a little-endian limb slice. Return the carry past its end.
#[inline]
pub(crate) fn add_one(words: &mut [u64]) -> bool {
    for word in words.iter_mut() {
        let (value, overflow) = word.overflowing_add(1);
        *word = value;
        if !overflow {
            return false;
        }
    }
    true
}

/// Multiply a little-endian limb slice by one word and add the incoming carry.
#[inline]
pub(crate) fn multiply_add(words: &mut [u64], factor: u64, incoming: u64) -> u64 {
    let mut carry = incoming;
    for word in words.iter_mut() {
        (*word, carry) = word.carrying_mul_add(factor, carry, 0);
    }
    carry
}

#[derive(Clone, Copy)]
pub(crate) enum LimbOp {
    Add,
    Subtract,
}

#[inline]
pub(crate) fn combine<const N: usize>(
    mut left: [u64; N],
    right: [u64; N],
    op: LimbOp,
) -> ([u64; N], bool) {
    let propagated = combine_equal_width(&mut left, &right, op);
    (left, propagated)
}

#[inline]
pub(crate) fn combine_equal_width(left: &mut [u64], right: &[u64], op: LimbOp) -> bool {
    debug_assert_eq!(left.len(), right.len());
    let mut propagated = false;
    for (word, &rhs) in left.iter_mut().zip(right) {
        (*word, propagated) = combine_word(*word, rhs, propagated, op);
    }
    propagated
}

#[inline]
pub(crate) fn combine_word(left: u64, right: u64, carry: bool, op: LimbOp) -> (u64, bool) {
    match op {
        LimbOp::Add => left.carrying_add(right, carry),
        LimbOp::Subtract => left.borrowing_sub(right, carry),
    }
}

#[cfg(test)]
mod tests {
    use super::{add_one, multiply_add};

    #[test]
    fn binary_carry_crosses_full_limbs_and_stops_at_the_first_room() {
        let mut finite = [u64::MAX, u64::MAX, 7, 43];
        assert!(!add_one(&mut finite));
        assert_eq!(finite, [0, 0, 8, 43]);

        let mut full = [u64::MAX; 3];
        assert!(add_one(&mut full));
        assert_eq!(full, [0; 3]);
        assert!(add_one(&mut []));
    }

    #[test]
    fn decimal_digit_append_preserves_the_radix_value_at_carry_boundaries() {
        // 10(B-1)+1 = 9B+(B-9), where B = 2^64.
        let mut cross = [u64::MAX, 0];
        assert_eq!(multiply_add(&mut cross, 10, 1), 0);
        assert_eq!(cross, [u64::MAX - 8, 9]);

        // 10(B²-1)+9 = 9B²+(B²-1).
        let mut full = [u64::MAX; 2];
        assert_eq!(multiply_add(&mut full, 10, 9), 9);
        assert_eq!(full, [u64::MAX; 2]);
        assert_eq!(multiply_add(&mut [], 10, 7), 7);
    }
}
