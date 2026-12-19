// SPDX-License-Identifier: Apache-2.0

use super::{FixedExactDecimal, Uint256, nearby_general_value};
use std::cell::RefCell;

#[derive(Default)]
struct Calls {
    watch: usize,
    argument: Option<FixedExactDecimal>,
    pending: Option<FixedExactDecimal>,
    expected: Option<FixedExactDecimal>,
    count: usize,
    accepted: bool,
}

thread_local! {
    static CALLS: RefCell<Calls> = RefCell::new(Calls::default());
}

fn check_words(a: Uint256, b: Uint256) {
    for i in 0..4 {
        assert_eq!(a.0[i], b.0[i]);
    }
}

fn check_decimal(a: FixedExactDecimal, b: FixedExactDecimal) {
    check_words(a.coefficient, b.coefficient);
    assert_eq!(a.exponent, b.exponent);
    assert_eq!(a.negative, b.negative);
}

fn padding(input: FixedExactDecimal) -> FixedExactDecimal {
    CALLS.with_borrow_mut(|trace| {
        assert!(!trace.accepted);
        assert!(trace.pending.is_none());
        let value = FixedExactDecimal {
            coefficient: Uint256(kani::any()),
            exponent: kani::any(),
            negative: kani::any(),
        };
        if trace.watch == trace.count {
            trace.argument = Some(input);
        }
        if trace.count == 0 {
            trace.expected = Some(value);
        }
        trace.pending = Some(value);
        value
    })
}

fn digits(input: Uint256) -> i64 {
    CALLS.with_borrow_mut(|trace| {
        let value = trace.pending.take().unwrap();
        check_words(input, value.coefficient);
        let width: i64 = kani::any();
        if i128::from(width) <= 38 - i128::from(value.exponent.max(0)) {
            trace.expected = Some(value);
            trace.accepted = true;
        }
        trace.count += 1;
        width
    })
}

type Tick = (u128, u128);

fn limbs((hi, lo): Tick) -> [u64; 4] {
    [lo as u64, (lo >> 64) as u64, hi as u64, (hi >> 64) as u64]
}

fn extend<const N: usize>(tick: Tick) -> [u64; N] {
    let mut a = [0; N];
    a[..4].copy_from_slice(&limbs(tick));
    a
}

fn move_by((hi, lo): Tick, offset: i8) -> Option<Tick> {
    if offset < 0 {
        let (l, borrow) = lo.overflowing_sub(u128::from(offset.unsigned_abs()));
        if hi == 0 && borrow {
            return Some((0, 0));
        }
        Some((hi - u128::from(borrow), l))
    } else {
        let (l, carry) = lo.overflowing_add(offset as u128);
        Some((hi.checked_add(u128::from(carry))?, l))
    }
}

fn check<const N: usize>() {
    let low: Tick = kani::any();
    let point: Tick = kani::any();
    let high: Tick = kani::any();
    let scale: i32 = kani::any();
    let negative: bool = kani::any();
    kani::assume(low <= point && point <= high);
    kani::assume((0..=38).contains(&scale));

    let watch: usize = kani::any();
    kani::assume(watch < 5);
    CALLS.set(Calls {
        watch,
        ..Calls::default()
    });
    let actual = nearby_general_value(
        extend::<N>(point),
        extend(low),
        extend(high),
        scale,
        negative,
    );
    let calls = CALLS.take();
    assert!(calls.pending.is_none());
    check_decimal(actual, calls.expected.unwrap());
    let mut size = 0;
    let mut selected = None;
    for (rank, offset) in [0, -1, 1, -2, 2].into_iter().enumerate() {
        if let Some(tick) = move_by(point, offset)
            && low <= tick
            && tick <= high
        {
            if size == watch {
                let zero = tick == (0, 0);
                check_decimal(
                    calls.argument.unwrap(),
                    FixedExactDecimal {
                        coefficient: Uint256(limbs(tick)),
                        exponent: if zero { 0 } else { -i64::from(scale) },
                        negative: !zero && negative,
                    },
                );
            }
            size += 1;
            if calls.accepted && size == calls.count {
                selected = Some(rank);
                break;
            }
        }
    }
    assert_eq!(size, calls.count);
    kani::cover!(selected == Some(0));
    kani::cover!(selected == Some(1));
    kani::cover!(selected == Some(2));
    kani::cover!(selected == Some(3));
    kani::cover!(selected == Some(4));
    kani::cover!(selected.is_none() && size == 5);
    kani::cover!(point == (0, 0) && selected == Some(0));
    kani::cover!(point == (u128::MAX, u128::MAX) && selected.is_none());
}

macro_rules! nearby_harness {
    ($name:ident, $n:literal, $bound:literal) => {
        #[kani::proof]
        #[kani::stub(crate::fixed_exact::FixedExactDecimal::without_padding, padding)]
        #[kani::stub(crate::Uint256::digits, digits)]
        #[kani::unwind($bound)]
        fn $name() {
            check::<$n>();
        }
    };
}

nearby_harness!(nearby_five, 5, 6);
nearby_harness!(nearby_seven, 7, 8);
