// SPDX-License-Identifier: Apache-2.0
use super::{SignedWords, Wide, add_aligned_to, right_alignment, separated_sum_cannot_fit};

fn band<const N: usize>(words: &[u64; N], exponent: i64, negative: bool) -> Wide {
    let mut value = Wide::default();
    add_aligned_to(&mut value, exponent, SignedWords { words, negative });
    assert_eq!(value.exponent(), exponent);
    assert_eq!(value.read().signed_words().negative, negative);
    assert_eq!(value.coefficient_words().len(), N);
    for (i, word) in words.iter().enumerate() {
        assert_eq!(value.coefficient_words()[i], *word);
    }
    value
}

fn check<const N: usize>() {
    let (lo, hi): (i64, i64) = kani::any();
    kani::assume(lo <= hi);
    let (a, b): (bool, bool) = kani::any();
    let words: [u64; N] = kani::any();
    kani::assume(words[N - 1] != 0);
    let top: u64 = kani::any();
    kani::assume(top != 0);
    let bands = [band(&words, lo, a), band(&[top], hi, b)];
    let alignment = right_alignment(bands[0].read(), bands[1].read());
    let gap = i128::from(hi) - i128::from(lo);
    assert_eq!(alignment.exponent, lo);
    assert_eq!(i128::from(alignment.right_shift), gap);
    let minimum = 77 + 20 * N as i128;
    assert!(!separated_sum_cannot_fit(&[]));
    assert!(!separated_sum_cannot_fit(&bands[..1]));
    assert_eq!(separated_sum_cannot_fit(&bands), gap >= minimum);
    kani::cover!(gap + 1 == minimum);
    kani::cover!(gap == minimum && a != b);
    kani::cover!(gap == minimum + 1);
    kani::cover!(lo == i64::MIN && hi == i64::MAX);
    kani::cover!(gap == 0);
    kani::cover!(gap == minimum && a == b);
}

macro_rules! check_width {
    ($name:ident, $width:literal) => {
        #[kani::proof]
        #[kani::unwind(9)]
        #[kani::solver(kissat)]
        fn $name() {
            check::<$width>();
        }
    };
}

check_width!(separated_bands_width_1, 1);
check_width!(separated_bands_width_2, 2);
check_width!(separated_bands_width_3, 3);
check_width!(separated_bands_width_4, 4);
check_width!(separated_bands_width_5, 5);
check_width!(separated_bands_width_6, 6);
check_width!(separated_bands_width_7, 7);
check_width!(separated_bands_width_8, 8);
