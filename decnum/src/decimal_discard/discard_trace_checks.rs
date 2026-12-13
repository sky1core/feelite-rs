// SPDX-License-Identifier: Apache-2.0

use super::discard;
use core::sync::atomic::{AtomicBool, AtomicU32, AtomicU64, AtomicUsize, Ordering::Relaxed};

const N: usize = 8;
const TEN: [u64; 20] = {
    let mut out = [1u64; 20];
    let mut i = 1;
    while i < 20 {
        out[i] = out[i - 1] * 10;
        i += 1;
    }
    out
};
static CALLS: AtomicUsize = AtomicUsize::new(0);
static DIVISOR: [AtomicU64; N] = [const { AtomicU64::new(0) }; N];
static LEN: [AtomicUsize; N] = [const { AtomicUsize::new(0) }; N];
static INPUT: [[AtomicU64; 4]; N] = [const { [const { AtomicU64::new(0) }; 4] }; N];
static OUTPUT: [[AtomicU64; 4]; N] = [const { [const { AtomicU64::new(0) }; 4] }; N];
static REM: [AtomicU64; N] = [const { AtomicU64::new(0) }; N];

static LAST: [AtomicU64; 4] = [const { AtomicU64::new(0) }; 4];
static LAST_REM: AtomicU64 = AtomicU64::new(0);
static LAST_C: AtomicU32 = AtomicU32::new(0);
static SUM: AtomicU32 = AtomicU32::new(0);
static NUM_19: AtomicU32 = AtomicU32::new(0);
static PRIOR_NONZERO: AtomicBool = AtomicBool::new(false);
static MID_18: AtomicBool = AtomicBool::new(false);
static PLACES_LO: AtomicU64 = AtomicU64::new(0);
static PLACES_HI: AtomicU64 = AtomicU64::new(0);

fn save(row: &[AtomicU64; 4], values: [u64; 4]) {
    for i in 0..4 {
        row[i].store(values[i], Relaxed);
    }
}

fn scan(w: [u64; 4]) -> usize {
    for i in (0..4).rev() {
        if w[i] != 0 {
            return i + 1;
        }
    }
    0
}

fn pow10(c: u32) -> u64 {
    TEN[c as usize]
}

fn shr63([a, b, c, d]: [u64; 4]) -> [u64; 4] {
    [
        (a >> 63) | (b << 1),
        (b >> 63) | (c << 1),
        (c >> 63) | (d << 1),
        d >> 63,
    ]
}

fn le(a: [u64; 4], b: [u64; 4]) -> bool {
    (a[3], a[2], a[1], a[0]) <= (b[3], b[2], b[1], b[0])
}

fn load(row: &[AtomicU64; 4]) -> [u64; 4] {
    core::array::from_fn(|i| row[i].load(Relaxed))
}

fn check_words(a: [u64; 4], b: [u64; 4]) {
    for i in 0..4 {
        assert_eq!(a[i], b[i]);
    }
}

fn div_trace(words: &mut [u64], divisor: u64) -> u64 {
    let k = CALLS.load(Relaxed);
    let len = words.len();
    assert!(k < N);
    assert!(len <= 4);
    assert!(divisor > 0);
    let c = places_for(divisor);
    let mut input = [0; 4];
    let mut out: [u64; 4] = kani::any();
    let rem: u64 = kani::any();
    for i in 0..4 {
        if i < len {
            input[i] = words[i];
        } else {
            out[i] = 0;
        }
        INPUT[k][i].store(input[i], Relaxed);
    }
    check_words(input, load(&LAST));
    assert_eq!(len, scan(input));
    assert!(len > 0);
    let sum = SUM.load(Relaxed);
    SUM.store(sum + c, Relaxed);
    if c == 19 {
        NUM_19.fetch_add(1, Relaxed);
    }
    MID_18.store(
        MID_18.load(Relaxed)
            || (c == 18
                && PLACES_HI.load(Relaxed) == 0
                && PLACES_LO.load(Relaxed) == u64::from(sum) + 20),
        Relaxed,
    );
    PRIOR_NONZERO.store(
        PRIOR_NONZERO.load(Relaxed) || LAST_REM.load(Relaxed) != 0,
        Relaxed,
    );
    kani::assume(rem < divisor);
    if divisor == pow10(19) {
        kani::assume(le(out, shr63(input)));
    }
    for i in 0..4 {
        if i < len {
            words[i] = out[i];
        }
        OUTPUT[k][i].store(out[i], Relaxed);
    }
    REM[k].store(rem, Relaxed);
    DIVISOR[k].store(divisor, Relaxed);
    LEN[k].store(len, Relaxed);
    save(&LAST, out);
    LAST_REM.store(rem, Relaxed);
    LAST_C.store(c, Relaxed);
    CALLS.store(k + 1, Relaxed);
    rem
}

fn places_for(divisor: u64) -> u32 {
    let mut lo = 1;
    let mut hi = 20;
    while lo < hi {
        let mid = (lo + hi) / 2;
        if pow10(mid) < divisor {
            lo = mid + 1;
        } else {
            hi = mid;
        }
    }
    assert!(lo <= 19);
    assert_eq!(pow10(lo), divisor);
    lo
}

#[kani::proof]
#[kani::unwind(7)]
#[kani::stub(crate::div_word::div_word_in_place, div_trace)]
fn discard_tracks_leading_digits_and_sticky_bit() {
    let original: [u64; 4] = kani::any();
    let places: u128 = kani::any();
    let mut words = original;
    CALLS.store(0, Relaxed);
    save(&LAST, original);
    LAST_REM.store(0, Relaxed);
    SUM.store(0, Relaxed);
    NUM_19.store(0, Relaxed);
    PRIOR_NONZERO.store(false, Relaxed);
    MID_18.store(false, Relaxed);
    PLACES_LO.store(places as u64, Relaxed);
    PLACES_HI.store((places >> 64) as u64, Relaxed);
    let result = discard(&mut words, places);
    let calls = CALLS.load(Relaxed);
    kani::cover!(calls == 0 && scan(original) != 0);
    if calls == 0 {
        assert!(scan(original) == 0 || places == 0);
        check_words(words, original);
        assert_eq!(result.used, scan(original));
        assert_eq!(result.leading_two, 0);
        assert!(!result.sticky);
        return;
    }
    assert!(calls <= N);
    let m = calls - 1;
    let sum = u128::from(SUM.load(Relaxed));
    let prior_nonzero = PRIOR_NONZERO.load(Relaxed);
    let final_places = LAST_C.load(Relaxed);
    let previous = load(&LAST);
    check_words(previous, load(&OUTPUT[m]));
    assert!(sum <= places);
    let rem = LAST_REM.load(Relaxed);
    assert_eq!(rem, REM[m].load(Relaxed));
    let finished = sum == places;
    if final_places == 1 {
        assert_eq!(places, 1);
        assert_eq!(calls, 1);
    }
    if finished {
        if places >= 2 {
            assert!(final_places >= 2);
        }
        if final_places == 1 {
            assert_eq!(result.leading_two, rem * 10);
            assert!(!result.sticky);
        } else {
            let factor = pow10(final_places - 2);
            assert!(result.leading_two <= 99);
            let lower = u128::from(result.leading_two) * u128::from(factor);
            let rem = u128::from(rem);
            assert!(lower <= rem && rem < lower + u128::from(factor));
            assert_eq!(result.sticky, prior_nonzero || rem != lower);
        }
    } else {
        assert!(sum + 2 <= places);
        assert_eq!(scan(previous), 0);
        assert_eq!(result.leading_two, 0);
        assert_eq!(result.sticky, prior_nonzero || rem != 0);
    }
    check_words(words, previous);
    assert_eq!(result.used, scan(words));

    kani::cover!(NUM_19.load(Relaxed) >= 2);
    kani::cover!(MID_18.load(Relaxed));
    kani::cover!(final_places == 1);
    kani::cover!(!finished);
    kani::cover!(finished && final_places >= 2);
}
