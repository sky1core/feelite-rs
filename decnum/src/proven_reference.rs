// SPDX-License-Identifier: Apache-2.0

// Reference functions in syntax the pinned Verus accepts, each proved against
// an integer specification. The Kani harnesses below compare product functions
// with them; two replace a callee on both sides with one arbitrary function.
use crate::Uint256;
#[cfg(verus_keep_ghost)]
use crate::{magnitude, weight};
#[cfg(verus_keep_ghost)]
use vstd::arithmetic::power::{lemma_pow_adds, lemma_pow_increases, lemma_pow_positive, pow};
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
verus! {
    proof fn word_step(x: u64, f: u64, c: u64)
        ensures
            (x as int) * (f as int) + (c as int) <= 340282366920938463463374607431768211455int,
    {
        assert((x as int) * (f as int) <= 18446744073709551615int * 18446744073709551615int) by (nonlinear_arith)
            requires 0 <= x as int <= 18446744073709551615int, 0 <= f as int <= 18446744073709551615int;
    }

    proof fn split(p: u128)
        ensures
            (p as u64) as int + ((p >> 64u128) as u64) as int * 18446744073709551616int == p as int,
    {
        assert((p as u64) as int == (p as int) % 18446744073709551616int) by (bit_vector);
        assert(p >> 64u128 == p / 18446744073709551616u128) by (bit_vector);
        assert((p >> 64u128) <= 18446744073709551615u128) by (bit_vector);
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    ensures magnitude(Uint256(out.0)) + (out.1 as int) * weight(4) == magnitude(Uint256(x)) * (f as int),
))]
pub(crate) fn reference_mul_word(x: [u64; 4], f: u64) -> ([u64; 4], u64) {
    #[cfg(verus_keep_ghost)]
    proof! { word_step(x[0], f, 0); }
    let p0 = (x[0] as u128) * (f as u128);
    #[cfg(verus_keep_ghost)]
    proof! { split(p0); }
    let w0 = p0 as u64;
    let c0 = (p0 >> 64) as u64;
    #[cfg(verus_keep_ghost)]
    proof! { word_step(x[1], f, c0); }
    let p1 = (x[1] as u128) * (f as u128) + (c0 as u128);
    #[cfg(verus_keep_ghost)]
    proof! { split(p1); }
    let w1 = p1 as u64;
    let c1 = (p1 >> 64) as u64;
    #[cfg(verus_keep_ghost)]
    proof! { word_step(x[2], f, c1); }
    let p2 = (x[2] as u128) * (f as u128) + (c1 as u128);
    #[cfg(verus_keep_ghost)]
    proof! { split(p2); }
    let w2 = p2 as u64;
    let c2 = (p2 >> 64) as u64;
    #[cfg(verus_keep_ghost)]
    proof! { word_step(x[3], f, c2); }
    let p3 = (x[3] as u128) * (f as u128) + (c2 as u128);
    #[cfg(verus_keep_ghost)]
    proof! { split(p3); }
    let w3 = p3 as u64;
    let c3 = (p3 >> 64) as u64;
    let out = [w0, w1, w2, w3];
    #[cfg(verus_keep_ghost)]
    proof! {
        let r = 18446744073709551616int;
        let fi = f as int;
        assert(weight(1) == r && weight(2) == r * r && weight(3) == r * r * r && weight(4) == r * r * r * r);
        assert(magnitude(Uint256(out)) + (c3 as int) * weight(4) == magnitude(Uint256(x)) * fi) by (nonlinear_arith)
            requires
                w0 as int + c0 as int * r == x[0] as int * fi,
                w1 as int + c1 as int * r == x[1] as int * fi + c0 as int,
                w2 as int + c2 as int * r == x[2] as int * fi + c1 as int,
                w3 as int + c3 as int * r == x[3] as int * fi + c2 as int,
                magnitude(Uint256(out)) == w0 as int + w1 as int * r + w2 as int * (r * r) + w3 as int * (r * r * r),
                magnitude(Uint256(x)) == x[0] as int + x[1] as int * r + x[2] as int * (r * r) + x[3] as int * (r * r * r),
                weight(4) == r * r * r * r;
    }
    (out, c3)
}

#[cfg(verus_keep_ghost)]
verus! {
    proof fn ten_pow_78_exceeds_width()
        ensures pow(10, 78) > weight(4),
    {
        assert(pow(10, 78) == 1000000000000000000000000000000000000000000000000000000000000000000000000000000int) by (compute);
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    ensures
        out.1 <==> magnitude(Uint256(x)) * pow(10, n as nat) < weight(4),
        out.1 ==> magnitude(Uint256(out.0)) == magnitude(Uint256(x)) * pow(10, n as nat),
))]
pub(crate) fn reference_scale(x: [u64; 4], n: u64) -> ([u64; 4], bool) {
    #[cfg(verus_keep_ghost)]
    proof! { crate::prefix_range(x, 4); lemma_pow_positive(10, n as nat); }
    if Uint256(x).is_zero() || n == 0 {
        #[cfg(verus_keep_ghost)]
        proof! { assert(pow(10, 0) == 1) by { reveal_with_fuel(pow, 1); } }
        return (x, true);
    }
    if n > 77 {
        #[cfg(verus_keep_ghost)]
        proof! {
            ten_pow_78_exceeds_width();
            lemma_pow_increases(10, 78, n as nat);
            let xv = magnitude(Uint256(x));
            assert(xv * pow(10, n as nat) >= pow(10, n as nat)) by (nonlinear_arith)
                requires xv >= 1, pow(10, n as nat) > 0;
        }
        return ([0; 4], false);
    }
    let mut out = x;
    let mut places = n;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            places <= n,
            n <= 77,
            magnitude(Uint256(x)) * pow(10, n as nat) == magnitude(Uint256(out)) * pow(10, places as nat),
        decreases places,
    ))]
    while places != 0 {
        let chunk: u64 = if places < 19 { places } else { 19 };
        let factor = crate::decimal_limb::small_power10(chunk as u32);
        let (next, carry) = reference_mul_word(out, factor);
        #[cfg(verus_keep_ghost)]
        proof! {
            assert((chunk as u32) as nat == chunk as nat);
            assert(factor as int == pow(10, chunk as nat));
            let rest = (places - chunk) as nat;
            lemma_pow_adds(10, chunk as nat, rest);
            assert(chunk as nat + rest == places as nat);
            lemma_pow_positive(10, rest);
            crate::prefix_range(next, 4);
        }
        if carry != 0 {
            #[cfg(verus_keep_ghost)]
            proof! {
                let rest = (places - chunk) as nat;
                let ov = magnitude(Uint256(out));
                let pc = pow(10, chunk as nat);
                let pr = pow(10, rest);
                assert((carry as int) * weight(4) >= weight(4)) by (nonlinear_arith)
                    requires carry as int >= 1, weight(4) > 0;
                assert(ov * pc >= weight(4));
                assert(ov * pow(10, places as nat) == (ov * pc) * pr) by (nonlinear_arith)
                    requires pow(10, places as nat) == pc * pr;
                assert((ov * pc) * pr >= weight(4)) by (nonlinear_arith)
                    requires ov * pc >= weight(4), pr >= 1, weight(4) > 0;
            }
            return ([0; 4], false);
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            let rest = (places - chunk) as nat;
            let ov = magnitude(Uint256(out));
            let pc = pow(10, chunk as nat);
            let pr = pow(10, rest);
            assert(magnitude(Uint256(next)) == ov * pc);
            assert(ov * pow(10, places as nat) == (ov * pc) * pr) by (nonlinear_arith)
                requires pow(10, places as nat) == pc * pr;
        }
        out = next;
        places = places - chunk;
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(pow(10, 0) == 1) by { reveal_with_fuel(pow, 1); }
        crate::prefix_range(out, 4);
    }
    (out, true)
}

#[cfg(verus_keep_ghost)]
verus! {
    pub open spec fn sgn(v: int) -> i8 { if v < 0 { -1i8 } else if v == 0 { 0i8 } else { 1i8 } }

    proof fn top_word_decides(x: [u64; 4], y: [u64; 4], i: int)
        requires
            0 <= i < 4,
            forall|j: int| i < j < 4 ==> x[j] == y[j],
            x[i] < y[i],
        ensures magnitude(Uint256(x)) < magnitude(Uint256(y)),
    {
        crate::prefix_range(x, i);
        crate::prefix_range(y, i);
        let w = weight(i);
        let r = crate::radix();
        assert(weight(1) == r && weight(2) == r * r && weight(3) == r * r * r && weight(4) == r * r * r * r);
        let hx = magnitude(Uint256(x)) - crate::prefix(x, i + 1);
        let hy = magnitude(Uint256(y)) - crate::prefix(y, i + 1);
        assert(hx == hy) by {
            if i == 0 {} else if i == 1 {} else if i == 2 {} else {}
        }
        crate::prefix_write(x, x, i);
        crate::prefix_write(y, y, i);
        assert(w > 0) by { if i == 0 {} else if i == 1 {} else if i == 2 {} else {} }
        assert(crate::prefix(x, i) + x[i] as int * w < crate::prefix(y, i) + y[i] as int * w) by (nonlinear_arith)
            requires
                0 <= crate::prefix(x, i) < w,
                0 <= crate::prefix(y, i),
                x[i] as int + 1 <= y[i] as int,
                w > 0;
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    ensures out == sgn(magnitude(Uint256(x)) - magnitude(Uint256(y))),
))]
pub(crate) fn reference_cmp(x: [u64; 4], y: [u64; 4]) -> i8 {
    let mut i: usize = 4;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= 4,
            forall|j: int| i <= j < 4 ==> x[j] == y[j],
        decreases i,
    ))]
    while i > 0 {
        i = i - 1;
        if x[i] != y[i] {
            #[cfg(verus_keep_ghost)]
            proof! {
                if x[i as int] < y[i as int] { top_word_decides(x, y, i as int); }
                else { top_word_decides(y, x, i as int); }
            }
            return if x[i] < y[i] { -1 } else { 1 };
        }
    }
    #[cfg(verus_keep_ghost)]
    proof! { assert(x =~= y); }
    0
}

#[cfg(verus_keep_ghost)]
verus! {
    pub open spec fn signed(c: int, negative: bool) -> int { if negative { -c } else { c } }

    // sgn(val(a) − val(b)) for val(x) = (−1)^n · c · 10^e. Both values are
    // multiplied by 10^(−min(ea, eb)) > 0, which keeps the sign of the difference.
    pub open spec fn decimal_order(ca: int, ea: int, na: bool, cb: int, eb: int, nb: bool) -> i8 {
        let m = if ea < eb { ea } else { eb };
        sgn(signed(ca, na) * pow(10, (ea - m) as nat) - signed(cb, nb) * pow(10, (eb - m) as nat))
    }

    proof fn magnitude_order(ca: int, cb: int, p: int, negative: bool, d: i8)
        requires p > 0, ca > 0, cb > 0, d == sgn(ca * p - cb),
        ensures (if negative { -(d as int) } else { d as int }) == sgn(signed(ca, negative) * p - signed(cb, negative)) as int,
    {
        if negative {
            assert(signed(ca, negative) * p - signed(cb, negative) == -(ca * p - cb)) by (nonlinear_arith)
                requires signed(ca, negative) == -ca, signed(cb, negative) == -cb;
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    ensures out == decimal_order(magnitude(a.0), a.1 as int, a.2, magnitude(b.0), b.1 as int, b.2),
))]
pub(crate) fn reference_order(a: (Uint256, i64, bool), b: (Uint256, i64, bool)) -> i8 {
    #[cfg(verus_keep_ghost)]
    proof! {
        crate::prefix_range(a.0.0, 4);
        crate::prefix_range(b.0.0, 4);
        let m = if a.1 < b.1 { a.1 as int } else { b.1 as int };
        lemma_pow_positive(10, (a.1 as int - m) as nat);
        lemma_pow_positive(10, (b.1 as int - m) as nat);
    }
    let a_zero = a.0.is_zero();
    let b_zero = b.0.is_zero();
    let asign: i8 = if a_zero {
        0
    } else if a.2 {
        -1
    } else {
        1
    };
    let bsign: i8 = if b_zero {
        0
    } else if b.2 {
        -1
    } else {
        1
    };
    #[cfg(verus_keep_ghost)]
    proof! {
        let m = if a.1 < b.1 { a.1 as int } else { b.1 as int };
        let pa = pow(10, (a.1 as int - m) as nat);
        let pb = pow(10, (b.1 as int - m) as nat);
        let va = signed(magnitude(a.0), a.2) * pa;
        let vb = signed(magnitude(b.0), b.2) * pb;
        assert(asign == sgn(va)) by (nonlinear_arith)
            requires pa > 0, magnitude(a.0) >= 0,
                asign == (if magnitude(a.0) == 0 { 0i8 } else if a.2 { -1i8 } else { 1i8 }),
                va == signed(magnitude(a.0), a.2) * pa,
                signed(magnitude(a.0), a.2) == (if a.2 { -magnitude(a.0) } else { magnitude(a.0) });
        assert(bsign == sgn(vb)) by (nonlinear_arith)
            requires pb > 0, magnitude(b.0) >= 0,
                bsign == (if magnitude(b.0) == 0 { 0i8 } else if b.2 { -1i8 } else { 1i8 }),
                vb == signed(magnitude(b.0), b.2) * pb,
                signed(magnitude(b.0), b.2) == (if b.2 { -magnitude(b.0) } else { magnitude(b.0) });
    }
    if asign != bsign {
        return if asign < bsign { -1 } else { 1 };
    }
    if asign == 0 {
        return 0;
    }
    let order: i8 = if a.1 == b.1 {
        #[cfg(verus_keep_ghost)]
        proof! { assert(pow(10, 0) == 1) by { reveal_with_fuel(pow, 1); } }
        reference_cmp(a.0.0, b.0.0)
    } else if a.1 > b.1 {
        let shift = (a.1 as i128 - b.1 as i128) as u64;
        let (v, ok) = reference_scale(a.0.0, shift);
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(pow(10, 0) == 1) by { reveal_with_fuel(pow, 1); }
            crate::prefix_range(v, 4);
        }
        if ok { reference_cmp(v, b.0.0) } else { 1 }
    } else {
        let shift = (b.1 as i128 - a.1 as i128) as u64;
        let (v, ok) = reference_scale(b.0.0, shift);
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(pow(10, 0) == 1) by { reveal_with_fuel(pow, 1); }
            crate::prefix_range(v, 4);
        }
        if ok { reference_cmp(a.0.0, v) } else { -1 }
    };
    let result: i8 = if asign < 0 { -order } else { order };
    #[cfg(verus_keep_ghost)]
    proof! {
        let m = if a.1 < b.1 { a.1 as int } else { b.1 as int };
        let pa = pow(10, (a.1 as int - m) as nat);
        let pb = pow(10, (b.1 as int - m) as nat);
        let ca = magnitude(a.0);
        let cb = magnitude(b.0);
        let neg = a.2;
        assert(ca > 0 && cb > 0);
        assert(b.2 == neg);
        assert((asign < 0) == neg);
        if a.1 >= b.1 {
            assert(pb == 1);
            assert(order == sgn(ca * pa - cb));
            magnitude_order(ca, cb, pa, neg, order);
            assert(signed(cb, neg) * pb == signed(cb, neg)) by (nonlinear_arith) requires pb == 1;
            assert(result as int == sgn(signed(ca, neg) * pa - signed(cb, neg) * pb) as int);
        } else {
            assert(pa == 1);
            assert(order == sgn(ca - cb * pb));
            let d = sgn(cb * pb - ca);
            assert(d as int == -(order as int));
            magnitude_order(cb, ca, pb, neg, d);
            let u = signed(cb, neg) * pb - signed(ca, neg);
            assert(signed(ca, neg) * pa == signed(ca, neg)) by (nonlinear_arith) requires pa == 1;
            assert(signed(ca, neg) * pa - signed(cb, neg) * pb == -u);
            assert(sgn(-u) as int == -(sgn(u) as int));
            assert(result as int == sgn(signed(ca, neg) * pa - signed(cb, neg) * pb) as int);
        }
    }
    result
}

// Product functions against the references. Where a harness replaces a callee
// on both sides with one arbitrary function, a call with arguments seen
// before returns the recorded result, so the equivalence holds for every
// callee, including the product one that a separate harness matches to its
// reference.
#[cfg(kani)]
pub(crate) mod product_equivalence {
    use super::{reference_mul_word, reference_order, reference_scale};
    use crate::Uint256;
    use core::sync::atomic::{AtomicBool, AtomicU64, AtomicUsize, Ordering::Relaxed};

    fn same_words(a: [u64; 4], b: [u64; 4]) -> bool {
        a[0] == b[0] && a[1] == b[1] && a[2] == b[2] && a[3] == b[3]
    }

    // The calls scale makes: four words and no incoming carry.
    #[kani::proof]
    fn multiply_add_matches_reference_on_four_words() {
        let x: [u64; 4] = kani::any();
        let factor: u64 = kani::any();
        let mut words = x;
        let carry = crate::radix_carry::multiply_add(&mut words, factor, 0);
        let (expected, expected_carry) = reference_mul_word(x, factor);
        assert!(words == expected && carry == expected_carry);
        kani::cover!(x == [u64::MAX; 4] && factor == 2);
    }

    // Scale makes at most five multiply calls (77 = 4 * 19 + 1); the
    // reference repeats the same calls.
    const MULTIPLY_SLOTS: usize = 6;
    static MULTIPLY_USED: AtomicUsize = AtomicUsize::new(0);
    static MULTIPLY_ARGS: [[AtomicU64; 6]; MULTIPLY_SLOTS] =
        [const { [const { AtomicU64::new(0) }; 6] }; MULTIPLY_SLOTS];
    static MULTIPLY_RESULTS: [[AtomicU64; 5]; MULTIPLY_SLOTS] =
        [const { [const { AtomicU64::new(0) }; 5] }; MULTIPLY_SLOTS];

    fn arbitrary_multiply(x: [u64; 4], factor: u64, incoming: u64) -> ([u64; 4], u64) {
        let args = [x[0], x[1], x[2], x[3], factor, incoming];
        let used = MULTIPLY_USED.load(Relaxed);
        let mut slot = 0;
        while slot < used {
            let seen = &MULTIPLY_ARGS[slot];
            if seen[0].load(Relaxed) == args[0]
                && seen[1].load(Relaxed) == args[1]
                && seen[2].load(Relaxed) == args[2]
                && seen[3].load(Relaxed) == args[3]
                && seen[4].load(Relaxed) == args[4]
                && seen[5].load(Relaxed) == args[5]
            {
                let r = &MULTIPLY_RESULTS[slot];
                let out = [
                    r[0].load(Relaxed),
                    r[1].load(Relaxed),
                    r[2].load(Relaxed),
                    r[3].load(Relaxed),
                ];
                return (out, r[4].load(Relaxed));
            }
            slot += 1;
        }
        assert!(
            used < MULTIPLY_SLOTS,
            "more multiply calls than recorded slots"
        );
        let out: [u64; 4] = kani::any();
        let carry: u64 = kani::any();
        let seen = &MULTIPLY_ARGS[used];
        seen[0].store(args[0], Relaxed);
        seen[1].store(args[1], Relaxed);
        seen[2].store(args[2], Relaxed);
        seen[3].store(args[3], Relaxed);
        seen[4].store(args[4], Relaxed);
        seen[5].store(args[5], Relaxed);
        let r = &MULTIPLY_RESULTS[used];
        r[0].store(out[0], Relaxed);
        r[1].store(out[1], Relaxed);
        r[2].store(out[2], Relaxed);
        r[3].store(out[3], Relaxed);
        r[4].store(carry, Relaxed);
        MULTIPLY_USED.store(used + 1, Relaxed);
        (out, carry)
    }

    fn product_multiply_add_stub(words: &mut [u64], factor: u64, incoming: u64) -> u64 {
        assert!(words.len() == 4, "scale multiplies exactly four words");
        assert!(incoming == 0, "scale passes no incoming carry");
        let (out, carry) =
            arbitrary_multiply([words[0], words[1], words[2], words[3]], factor, incoming);
        words[0] = out[0];
        words[1] = out[1];
        words[2] = out[2];
        words[3] = out[3];
        carry
    }

    fn reference_mul_word_stub(x: [u64; 4], factor: u64) -> ([u64; 4], u64) {
        arbitrary_multiply(x, factor, 0)
    }

    #[kani::proof]
    #[kani::unwind(7)]
    #[kani::stub(crate::radix_carry::multiply_add, product_multiply_add_stub)]
    #[kani::stub(super::reference_mul_word, reference_mul_word_stub)]
    fn scale_matches_reference_for_any_multiply() {
        let x: [u64; 4] = kani::any();
        let n: u64 = kani::any();
        let (actual, fit) = Uint256(x).scale(n);
        let (expected, expected_fit) = reference_scale(x, n);
        assert!(same_words(actual.0, expected) && fit == expected_fit);
        let nonzero = x[0] | x[1] | x[2] | x[3] != 0;
        kani::cover!(fit && n == 77 && nonzero);
        kani::cover!(!fit && n == 38);
        kani::cover!(fit && n == 20 && nonzero);
    }

    static SCALE_RECORDED: AtomicBool = AtomicBool::new(false);
    static SCALE_ARGS: [AtomicU64; 5] = [const { AtomicU64::new(0) }; 5];
    static SCALE_RESULT: [AtomicU64; 4] = [const { AtomicU64::new(0) }; 4];
    static SCALE_FIT: AtomicBool = AtomicBool::new(false);

    fn arbitrary_scale(x: [u64; 4], n: u64) -> ([u64; 4], bool) {
        let args = [x[0], x[1], x[2], x[3], n];
        let repeated = SCALE_RECORDED.load(Relaxed)
            && SCALE_ARGS[0].load(Relaxed) == args[0]
            && SCALE_ARGS[1].load(Relaxed) == args[1]
            && SCALE_ARGS[2].load(Relaxed) == args[2]
            && SCALE_ARGS[3].load(Relaxed) == args[3]
            && SCALE_ARGS[4].load(Relaxed) == args[4];
        if repeated {
            let out = [
                SCALE_RESULT[0].load(Relaxed),
                SCALE_RESULT[1].load(Relaxed),
                SCALE_RESULT[2].load(Relaxed),
                SCALE_RESULT[3].load(Relaxed),
            ];
            return (out, SCALE_FIT.load(Relaxed));
        }
        let out: [u64; 4] = kani::any();
        let fit: bool = kani::any();
        SCALE_ARGS[0].store(args[0], Relaxed);
        SCALE_ARGS[1].store(args[1], Relaxed);
        SCALE_ARGS[2].store(args[2], Relaxed);
        SCALE_ARGS[3].store(args[3], Relaxed);
        SCALE_ARGS[4].store(args[4], Relaxed);
        SCALE_RESULT[0].store(out[0], Relaxed);
        SCALE_RESULT[1].store(out[1], Relaxed);
        SCALE_RESULT[2].store(out[2], Relaxed);
        SCALE_RESULT[3].store(out[3], Relaxed);
        SCALE_FIT.store(fit, Relaxed);
        SCALE_RECORDED.store(true, Relaxed);
        (out, fit)
    }

    fn product_scale_stub(this: Uint256, n: u64) -> (Uint256, bool) {
        if n == 0 {
            return (this, true);
        }
        let (out, fit) = arbitrary_scale(this.0, n);
        (Uint256(out), fit)
    }

    pub(crate) fn reference_scale_stub(x: [u64; 4], n: u64) -> ([u64; 4], bool) {
        arbitrary_scale(x, n)
    }

    #[kani::proof]
    #[kani::unwind(5)]
    #[kani::stub(crate::Uint256::scale, product_scale_stub)]
    #[kani::stub(super::reference_scale, reference_scale_stub)]
    #[kani::stub(
        crate::fixed_compare::scaled_narrow_order,
        crate::fixed_compare::narrow_equivalence::scaled_order_via_reference
    )]
    fn fixed_parts_order_matches_reference_for_any_scale() {
        let a: ([u64; 4], i64, bool) = kani::any();
        let b: ([u64; 4], i64, bool) = kani::any();
        let a = (Uint256(a.0), a.1, a.2);
        let b = (Uint256(b.0), b.1, b.2);
        let order = crate::fixed_compare::fixed_parts_order(a, b);
        assert!(order == reference_order(a, b));
        let nonzero = !a.0.is_zero() && !b.0.is_zero() && a.2 == b.2;
        kani::cover!(nonzero && a.1 > b.1);
        kani::cover!(nonzero && a.1 < b.1);
        kani::cover!(nonzero && a.1 == b.1 && order == 0);
    }

    pub(crate) type Operand = (Uint256, i64, bool);

    #[derive(Clone, Copy, PartialEq, Eq)]
    pub(crate) enum ComparisonCase {
        BySignOrWideShift,
        SameExponent,
        OneWordShift,
        TwoWordShift,
    }

    pub(crate) fn comparison_case(a: Operand, b: Operand) -> ComparisonCase {
        let (Uint256(a_words), ae, an) = a;
        let (Uint256(b_words), be, bn) = b;
        if same_words(a_words, [0; 4]) || same_words(b_words, [0; 4]) || an != bn {
            ComparisonCase::BySignOrWideShift
        } else if ae == be {
            ComparisonCase::SameExponent
        } else if a_words[2] | a_words[3] | b_words[2] | b_words[3] != 0 {
            ComparisonCase::BySignOrWideShift
        } else if a_words[1] | b_words[1] != 0 {
            ComparisonCase::TwoWordShift
        } else {
            ComparisonCase::OneWordShift
        }
    }

    fn any_operand() -> Operand {
        (Uint256(kani::any()), kani::any(), kani::any())
    }

    fn assert_order_matches_reference(a: Operand, b: Operand) -> i8 {
        let order = crate::fixed_compare::fixed_parts_order(a, b);
        assert!(order == reference_order(a, b));
        order
    }

    fn unexpected_word_factor(_: u32) -> u64 {
        panic!("one-word scaling outside the one-word shift case");
    }

    fn unexpected_double_word_factor(_: u32) -> u128 {
        panic!("two-word scaling outside the two-word shift case");
    }

    #[kani::proof]
    #[kani::unwind(6)]
    #[kani::stub(crate::decimal_limb::small_power10, unexpected_word_factor)]
    #[kani::stub(crate::decimal_limb::power10_u128, unexpected_double_word_factor)]
    #[kani::stub(crate::Uint256::scale, product_scale_stub)]
    #[kani::stub(super::reference_scale, reference_scale_stub)]
    fn fixed_order_sign_or_wide_shift_matches_reference() {
        let (a, b) = (any_operand(), any_operand());
        kani::assume(comparison_case(a, b) == ComparisonCase::BySignOrWideShift);
        assert_order_matches_reference(a, b);
        kani::cover!(!a.0.is_zero() && !b.0.is_zero() && a.2 == b.2 && a.1 > b.1);
        kani::cover!(!a.0.is_zero() && !b.0.is_zero() && a.2 == b.2 && a.1 < b.1);
        kani::cover!(a.0.is_zero() && a.2);
        kani::cover!(!a.0.is_zero() && !b.0.is_zero() && a.2 != b.2);
    }

    #[kani::proof]
    #[kani::unwind(6)]
    #[kani::stub(crate::decimal_limb::small_power10, unexpected_word_factor)]
    #[kani::stub(crate::decimal_limb::power10_u128, unexpected_double_word_factor)]
    fn fixed_order_same_exponent_matches_reference() {
        let (a, b) = (any_operand(), any_operand());
        let b = (b.0, a.1, b.2);
        kani::assume(comparison_case(a, b) == ComparisonCase::SameExponent);
        let order = assert_order_matches_reference(a, b);
        let (Uint256(words), _, _) = a;
        kani::cover!(order == 0 && words[2] | words[3] != 0);
    }

    fn any_operand_up_to_two_words() -> Operand {
        (
            Uint256([kani::any(), kani::any(), 0, 0]),
            kani::any(),
            kani::any(),
        )
    }

    #[kani::proof]
    #[kani::unwind(6)]
    fn fixed_order_narrow_shift_above_reference_limit_matches_reference() {
        let (a, b) = (any_operand_up_to_two_words(), any_operand_up_to_two_words());
        let case = comparison_case(a, b);
        kani::assume(matches!(
            case,
            ComparisonCase::OneWordShift | ComparisonCase::TwoWordShift
        ));
        let gap = a.1.abs_diff(b.1);
        kani::assume(gap > 77);
        assert_order_matches_reference(a, b);
        kani::cover!(gap == u64::MAX);
    }
}
