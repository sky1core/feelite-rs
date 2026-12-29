// SPDX-License-Identifier: Apache-2.0

use super::{ExactDecimalRef, median_positions};
use core::sync::atomic::{AtomicUsize, Ordering::Relaxed};

static SELECTED_ENTRY_BYTES: AtomicUsize = AtomicUsize::new(0);

fn reference_decimal_order(a: ExactDecimalRef<'_>, b: ExactDecimalRef<'_>) -> i8 {
    let parts = |operand: ExactDecimalRef<'_>| {
        let (words, exponent, negative) = operand.parts();
        assert_eq!(exponent, 0);
        let words = [
            words.first().copied().unwrap_or(0),
            words.get(1).copied().unwrap_or(0),
            words.get(2).copied().unwrap_or(0),
            words.get(3).copied().unwrap_or(0),
        ];
        (crate::Uint256(words), 0, negative)
    };
    crate::proven_reference::reference_order(parts(a), parts(b))
}

impl Clone for super::DecimalOrderKey<'_> {
    fn clone(&self) -> Self {
        Self(self.0)
    }
}

fn select_nth_model<T: Ord + Clone>(
    entries: &mut [T],
    index: usize,
) -> (&mut [T], &mut T, &mut [T]) {
    let len = entries.len();
    assert!(index < len);
    assert!(len <= 8);
    SELECTED_ENTRY_BYTES.store(core::mem::size_of::<T>(), Relaxed);
    let snapshot = |i| entries.get(i).cloned();
    let mut original = [
        snapshot(0usize),
        snapshot(1),
        snapshot(2),
        snapshot(3),
        snapshot(4),
        snapshot(5),
        snapshot(6),
        snapshot(7),
    ];
    let permutation: [u8; 8] = kani::any();
    let pivot = usize::from(permutation[index]);
    kani::assume(pivot < len);
    let center = original[pivot].as_ref().unwrap().clone();
    let mut used = 0u8;
    for (i, (entry, source)) in entries.iter_mut().zip(permutation).enumerate() {
        kani::assume(usize::from(source) < len);
        let bit = 1 << source;
        kani::assume(used & bit == 0);
        used |= bit;
        let element = original[usize::from(source)].take().unwrap();
        if i < index {
            kani::assume(element <= center);
        } else if i > index {
            kani::assume(element >= center);
        }
        *entry = element;
    }
    let (left, rest) = entries.split_at_mut(index);
    let (selected, right) = rest.split_first_mut().unwrap();
    (left, selected, right)
}

fn check_median_positions<K, const UPPER_WORD: usize, const N: usize>() -> bool {
    let raw = kani::any::<[(bool, bool); N]>().map(|(a, b)| u8::from(a) + u8::from(b));
    let words = raw.map(|rank| {
        [
            256 + u64::from(rank),
            u64::from(UPPER_WORD == 1),
            u64::from(UPPER_WORD == 2),
            0,
        ]
    });
    let operands = words
        .each_ref()
        .map(|words| ExactDecimalRef::from_wide(words, 0, false));
    let i = usize::from(kani::any::<u8>());
    kani::assume(i < N);

    let result = median_positions(operands.into_iter(), N);
    let used_model = SELECTED_ENTRY_BYTES.load(Relaxed) == core::mem::size_of::<(K, usize)>();
    assert!(used_model);
    kani::cover!(used_model, "selection model for this key width");

    let mut rank = 0;
    let mut tied = false;
    for (j, &other) in raw.iter().enumerate() {
        rank += usize::from((other, j) < (raw[i], i));
        tied |= j != i && other == raw[i];
    }
    if rank == N / 2 {
        assert_eq!(result.higher, i);
    }
    if N.is_multiple_of(2) {
        if rank == N / 2 - 1 {
            assert_eq!(result.lower, Some(i));
        }
    } else {
        assert!(result.lower.is_none());
    }
    kani::cover!(true, "checked the named length");
    tied && rank == N / 2
}

macro_rules! median_harnesses {
    ($key:ty, $upper:literal; $singleton:ident, $($name:ident: $length:literal),+ $(,)?) => {
        #[kani::proof]
        #[kani::unwind(9)]
        #[kani::stub(<[(i64, usize)]>::select_nth_unstable, select_nth_model)]
        #[kani::stub(crate::fixed_compare::exact_decimal_order, reference_decimal_order)]
        fn $singleton() {
            check_median_positions::<$key, $upper, 1>();
        }

        $(
            #[kani::proof]
            #[kani::unwind(9)]
            #[kani::stub(<[(i64, usize)]>::select_nth_unstable, select_nth_model)]
            #[kani::stub(crate::fixed_compare::exact_decimal_order, reference_decimal_order)]
            fn $name() {
                let tied = check_median_positions::<$key, $upper, $length>();
                kani::cover!(tied, "selected value is tied");
            }
        )+
    };
}

median_harnesses!(i64, 0;
    median_positions_word_len_1,
    median_positions_word_len_2: 2,
    median_positions_word_len_3: 3,
    median_positions_word_len_4: 4,
    median_positions_word_len_5: 5,
    median_positions_word_len_6: 6,
    median_positions_word_len_7: 7,
    median_positions_word_len_8: 8,
);

median_harnesses!(i128, 1;
    median_positions_double_word_len_1,
    median_positions_double_word_len_2: 2,
    median_positions_double_word_len_3: 3,
    median_positions_double_word_len_4: 4,
    median_positions_double_word_len_5: 5,
    median_positions_double_word_len_6: 6,
    median_positions_double_word_len_7: 7,
    median_positions_double_word_len_8: 8,
);

median_harnesses!(super::DecimalOrderKey<'_>, 2;
    median_positions_wide_len_1,
    median_positions_wide_len_2: 2,
    median_positions_wide_len_3: 3,
    median_positions_wide_len_4: 4,
    median_positions_wide_len_5: 5,
    median_positions_wide_len_6: 6,
    median_positions_wide_len_7: 7,
    median_positions_wide_len_8: 8,
);
