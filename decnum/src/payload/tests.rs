// SPDX-License-Identifier: Apache-2.0

use super::*;

#[test]
fn normalized_word_count_and_native_integer_boundary() {
    // Leading zero limbs do not enlarge the mathematical coefficient.
    assert_eq!(integer_words(&[13, 0, 0]), 1);
    for count in 0..=64 {
        let mut words = vec![0; count];
        if count != 0 {
            words[count - 1] = 1;
        }
        assert_eq!(integer_words(&words), count);
        words.extend([0, 0, 0]);
        assert_eq!(integer_words(&words), count);
    }
    let boundary = 10u128.pow(38);
    // 2^128−1 has exactly two nonzero-width 64-bit limbs.
    for n in [boundary - 1, boundary, boundary + 1, u128::MAX] {
        let words = crate::test_support::limbs(n);
        assert_eq!(integer_words(&words), 2);
    }
}

#[test]
fn native_integer_boundary_includes_all_two_word_values() {
    for words in [vec![u64::MAX, u64::MAX], vec![u64::MAX, u64::MAX, 0, 0]] {
        assert_eq!(integer_words(&words), 2);
    }
    for words in [vec![0, 0, 1], vec![1, 0, 1, 0], vec![0, 0, u64::MAX]] {
        assert_eq!(integer_words(&words), 3);
    }
}
