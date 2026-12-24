// SPDX-License-Identifier: Apache-2.0

use super::*;
use core::cmp::Ordering;

// Independent unsigned integers for exact oracle arithmetic. Radix
// 2^32 and schoolbook shift/subtract division keep the oracle free of
// any product coefficient, divider, scanner or normalization helper.
#[derive(Clone, Debug, Default, Eq, PartialEq)]
struct Nat(Vec<u32>);

impl Nat {
    fn from_words(words: [u64; 4]) -> Self {
        let mut limbs = Vec::with_capacity(8);
        for w in words {
            limbs.extend([w as u32, (w >> 32) as u32]);
        }
        let mut n = Self(limbs);
        n.trim();
        n
    }
    fn word(x: u64) -> Self {
        Self::from_words([x, 0, 0, 0])
    }
    fn to_words(&self) -> [u64; 4] {
        assert!(self.fits());
        let mut out = [0; 4];
        for (i, limb) in self.0.iter().enumerate() {
            out[i / 2] |= u64::from(*limb) << (32 * (i % 2));
        }
        out
    }
    fn trim(&mut self) {
        while self.0.last() == Some(&0) {
            self.0.pop();
        }
    }
    fn zero(&self) -> bool {
        self.0.is_empty()
    }
    fn fits(&self) -> bool {
        self.0.len() <= 8
    }
    fn ord(&self, b: &Self) -> Ordering {
        self.0
            .len()
            .cmp(&b.0.len())
            .then_with(|| self.0.iter().rev().cmp(b.0.iter().rev()))
    }
    fn mul_small(&mut self, n: u32) {
        let mut carry = 0u64;
        for x in &mut self.0 {
            let v = u64::from(*x) * u64::from(n) + carry;
            *x = v as u32;
            carry = v >> 32;
        }
        if carry != 0 {
            self.0.push(carry as u32);
        }
        self.trim();
    }
    fn times10(&self, k: usize) -> Self {
        let mut x = self.clone();
        for _ in 0..k {
            x.mul_small(10);
        }
        x
    }
    fn sub(&mut self, b: &Self) {
        assert!(self.ord(b) != Ordering::Less);
        let mut borrow = 0i64;
        for (i, x) in self.0.iter_mut().enumerate() {
            let v = i64::from(*x) - i64::from(b.0.get(i).copied().unwrap_or(0)) - borrow;
            *x = v as u32;
            borrow = i64::from(v < 0);
        }
        assert_eq!(borrow, 0);
        self.trim();
    }
    fn div_rem(&self, b: &Self) -> (Self, Self) {
        assert!(!b.zero());
        if let [d] = b.0.as_slice() {
            let (q, r) = self.div_small(*d);
            return (q, Self::word(r as u64));
        }
        let mut q = Self(vec![0; self.0.len()]);
        let mut r = Self::default();
        for i in (0..self.0.len() * 32).rev() {
            r.mul_small(2);
            let bit = (self.0[i / 32] >> (i % 32)) & 1;
            if bit != 0 {
                if r.zero() {
                    r.0.push(1);
                } else {
                    r.0[0] |= 1;
                }
            }
            if r.ord(b) != Ordering::Less {
                r.sub(b);
                q.0[i / 32] |= 1 << (i % 32);
            }
        }
        q.trim();
        (q, r)
    }
    fn div_small(&self, d: u32) -> (Self, u32) {
        let mut q = self.clone();
        let mut r = 0u64;
        for w in q.0.iter_mut().rev() {
            let x = (r << 32) | u64::from(*w);
            *w = (x / u64::from(d)) as u32;
            r = x % u64::from(d);
        }
        q.trim();
        (q, r as u32)
    }
}

#[derive(Clone, Debug, Eq, PartialEq)]
struct Packet {
    coefficient: [u64; 4],
    exponent: i128,
    midpoint: Ordering,
    inexact: bool,
}

fn packet(q: Nat, e: i128, r: Nat, d: &Nat) -> Packet {
    let mut twice = r.clone();
    twice.mul_small(2);
    Packet {
        coefficient: q.to_words(),
        exponent: e,
        midpoint: twice.ord(d),
        inexact: !r.zero(),
    }
}

fn mathematical_f(n: &Nat, d: &Nat, delta: i128, quantum: i128) -> Option<Packet> {
    let shift = delta - quantum;
    if shift <= -79 {
        // D>=1 and 10^79 > 2*(2^256-1); the rational quotient
        // truncates to zero strictly below the midpoint.
        return Some(Packet {
            coefficient: [0; 4],
            exponent: quantum,
            midpoint: Ordering::Less,
            inexact: true,
        });
    }
    if shift < 0 {
        let denominator = d.times10((-shift) as usize);
        let (q, r) = n.div_rem(&denominator);
        return Some(packet(q, quantum, r, &denominator));
    }
    let mut numerator = n.clone();
    for places in 0..=shift {
        let (q, r) = numerator.div_rem(d);
        if !q.fits() {
            return None;
        }
        if r.zero() || places == shift {
            return Some(packet(q, delta - places, r, d));
        }
        numerator.mul_small(10);
    }
    unreachable!()
}

fn actual(n: [u64; 4], d: [u64; 4], delta: i128, quantum: i128) -> Option<Packet> {
    match quantum_quotient(
        Uint256(n),
        NonzeroDivisor::new(Uint256(d)).unwrap(),
        delta,
        quantum,
    ) {
        Ok(q) => Some(Packet {
            coefficient: q.coefficient.0,
            exponent: q.exponent,
            midpoint: q.midpoint,
            inexact: q.inexact,
        }),
        Err(CompactDivisionError::Unrepresentable) => None,
        Err(e) => {
            panic!("unexpected error {e:?} for n={n:?} d={d:?} delta={delta} quantum={quantum}")
        }
    }
}

fn check_quotient(n: [u64; 4], d: [u64; 4], delta: i128, quantum: i128) -> bool {
    let expected = mathematical_f(&Nat::from_words(n), &Nat::from_words(d), delta, quantum);
    assert_eq!(
        actual(n, d, delta, quantum),
        expected,
        "Quotient: n={n:?} d={d:?} delta={delta} quantum={quantum}"
    );
    expected.is_some()
}

fn check_single_digit_fraction_packet(
    n: u64,
    d: u64,
    shift: i128,
    quantum: i128,
    digit: u64,
) -> Packet {
    let (coefficient, exponent, midpoint, inexact) = match shift.cmp(&0) {
        Ordering::Less => (0, quantum, Ordering::Less, true),
        Ordering::Equal => (0, quantum, (2 * n).cmp(&d), true),
        Ordering::Greater => (digit, quantum + shift - 1, Ordering::Less, false),
    };
    let expected = Packet {
        coefficient: [coefficient, 0, 0, 0],
        exponent,
        midpoint,
        inexact,
    };
    let out = actual([n, 0, 0, 0], [d, 0, 0, 0], quantum + shift, quantum);
    assert_eq!(
        out.as_ref(),
        Some(&expected),
        "n={n} d={d} shift={shift} quantum={quantum}"
    );
    out.unwrap()
}

#[test]
fn quantum_half_all_shifts() {
    let mut covers = [0; 3];
    for shift in -19..=19 {
        for quantum in -38..=0 {
            let out = check_single_digit_fraction_packet(1, 2, shift, quantum, 5);
            covers[0] += usize::from(
                shift == -19 && quantum == -38 && out.inexact && out.midpoint == Ordering::Less,
            );
            covers[1] += usize::from(shift == 0 && out.inexact && out.midpoint == Ordering::Equal);
            covers[2] += usize::from(shift == 19 && quantum == 0 && !out.inexact);
        }
    }
    assert_eq!(covers, [1, 39, 1]);
}

#[test]
fn quantum_tenths_all_shifts() {
    let mut covers = [0; 4];
    for n in 1..=9 {
        for shift in -19..=19 {
            for quantum in -38..=0 {
                let out = check_single_digit_fraction_packet(n, 10, shift, quantum, n);
                covers[0] += usize::from(
                    shift == -19 && quantum == -38 && out.inexact && out.midpoint == Ordering::Less,
                );
                covers[1] +=
                    usize::from(shift == 0 && out.inexact && out.midpoint == Ordering::Equal);
                covers[2] +=
                    usize::from(shift == 0 && out.inexact && out.midpoint == Ordering::Greater);
                covers[3] += usize::from(shift == 19 && quantum == 0 && !out.inexact);
            }
        }
    }
    assert_eq!(covers, [9, 39, 156, 9]);
}

#[test]
fn quantum_above_midpoint() {
    let mut covered = 0;
    for quantum in -38..=0 {
        let out = check_single_digit_fraction_packet(9, 10, 0, quantum, 9);
        covered += usize::from(out.inexact && out.midpoint == Ordering::Greater && quantum == -38);
    }
    assert_eq!(covered, 1);
}

#[test]
fn quantum_one_digit_lt_small() {
    let mut covers = [0; 4];
    for d in 2..=15 {
        for n in 1..d {
            let numerator = [n, 0, 0, 0];
            let denominator = [d, 0, 0, 0];
            for quantum in -38..=0 {
                let expected = mathematical_f(&Nat::word(n), &Nat::word(d), quantum + 1, quantum);
                let out = actual(numerator, denominator, quantum + 1, quantum);
                assert_eq!(out, expected, "n={n} d={d} shift=1 quantum={quantum}");
                let out = out.unwrap();
                let index = match (out.inexact, out.midpoint) {
                    (true, Ordering::Less) => 0,
                    (true, Ordering::Equal) => 1,
                    (true, Ordering::Greater) => 2,
                    (false, _) => 3,
                };
                covers[index] += 1;
            }
        }
    }
    assert_eq!(covers, [1482, 234, 1482, 897]);
}

#[test]
fn quantum_fixed_top_four_edges() {
    let mut covers = [0; 4];
    for offset in [7, 8, 9, 0] {
        let n = [u64::MAX - offset, u64::MAX, u64::MAX, u64::MAX];
        let remainder = (19 - offset % 11) % 11;
        let second_digit = 10 * ((10 * remainder) % 11) / 11;
        let expected = (remainder == 0).then(|| Packet {
            coefficient: Nat::from_words(n).div_small(11).0.to_words(),
            exponent: 2,
            midpoint: (2 * remainder).cmp(&11),
            inexact: remainder != 0,
        });
        assert_eq!(actual(n, [11, 0, 0, 0], 2, 0), expected, "offset={offset}");
        covers[0] += usize::from(remainder == 0);
        covers[1] += usize::from(remainder != 0 && second_digit == 0);
        covers[2] += usize::from(remainder != 0 && second_digit == 9);
        covers[3] += usize::from(expected.is_none() && second_digit != 0 && second_digit != 9);
    }
    assert_eq!(covers, [1; 4]);
}

#[test]
#[ignore = "opt-in exact arithmetic checks"]
fn quotient_exhaustive_small_operands() {
    let mut count = 0;
    for n in 1..=255 {
        for d in 1..=255 {
            for delta in -8..=8 {
                for quantum in -4..=0 {
                    check_quotient([n, 0, 0, 0], [d, 0, 0, 0], delta, quantum);
                    count += 1;
                }
            }
        }
    }
    println!("Quotient exhaustive finite domain: {count} tuples");
}

#[test]
#[ignore = "opt-in exact arithmetic checks"]
fn quotient_small_operands_at_every_quantum() {
    let mut count = 0;
    for n in 1..=255 {
        for d in 1..=255 {
            for quantum in -38..=0 {
                for offset in -8..=8 {
                    check_quotient([n, 0, 0, 0], [d, 0, 0, 0], quantum + offset, quantum);
                    count += 1;
                }
            }
        }
    }
    println!("Quotient exhaustive full quantum and relative shift domain: {count} tuples");
}

#[test]
#[ignore = "opt-in exact arithmetic checks"]
fn quotient_carry_and_tail_boundaries() {
    let m = [u64::MAX; 4];
    let near = |offset| [u64::MAX - offset, u64::MAX, u64::MAX, u64::MAX];
    assert!(!check_quotient(near(7), [11, 0, 0, 0], 2, 0));
    assert!(!check_quotient(near(9), [11, 0, 0, 0], 2, 0));
    assert!(!check_quotient(m, [2, 0, 0, 0], 1, 0));
    let wide_d = [1, 0, 0, 1 << 63];
    let mut counts = [0u64; 2];
    for offset in 0..24 {
        for d in [
            [2, 0, 0, 0],
            [3, 0, 0, 0],
            [11, 0, 0, 0],
            [29, 0, 0, 0],
            wide_d,
            m,
        ] {
            for shift in [
                -128, -78, -77, -39, -38, -20, -19, -1, 0, 1, 2, 3, 4, 19, 20, 38, 39, 77, 78,
            ] {
                count_result(&mut counts, check_quotient(near(offset), d, shift, 0));
            }
        }
    }
    println!("Quotient wide boundary matrix fit/reject: {counts:?}");
}

fn stripped(mut n: Nat, mut e: i128) -> (Nat, i128) {
    if n.zero() {
        return (n, 0);
    }
    loop {
        let (q, r) = n.div_small(10);
        if r != 0 {
            return (n, e);
        }
        n = q;
        e += 1;
    }
}

fn check_normalization(c: [u64; 4], e: i128, negative: bool) {
    let cap = i128::from(i64::MAX);
    let (n, en) = stripped(Nat::from_words(c), e);
    let possible = if n.zero() {
        true
    } else if en < i128::from(i64::MIN) {
        false
    } else if en <= cap {
        true
    } else if en - cap > 77 {
        false
    } else {
        n.times10((en - cap) as usize).fits()
    };
    let actual = crate::fixed_exact::normalize_fixed(Uint256(c), e, negative);
    match actual {
        Ok(a) => {
            assert!(
                possible,
                "Normalization: success out of range c={c:?} e={e}"
            );
            let recovered = stripped(Nat::from_words(a.coefficient.0), i128::from(a.exponent));
            assert_eq!(
                a.negative,
                !n.zero() && negative,
                "Normalization: sign c={c:?} e={e}"
            );
            assert_eq!(
                recovered,
                (n, en),
                "Normalization: wrong stored value c={c:?} e={e}"
            );
        }
        Err(crate::fixed_exact::FixedExactError::Unrepresentable) => {
            assert!(
                !possible,
                "Normalization: false rejection c={c:?} e={e} negative={negative}"
            );
        }
    }
}

#[test]
#[ignore = "opt-in exact arithmetic checks"]
fn normalization_value_and_exact_storage_refusal() {
    let m = Nat::from_words([u64::MAX; 4]);
    let (cut, rem) = m.div_small(100);
    assert_eq!(rem, 35);
    let mut next = cut.clone();
    // The least limb of this constant is not full.
    next.0[0] += 1;
    assert!(cut.times10(2).fits());
    assert!(!next.times10(2).fits());
    let max = i128::from(i64::MAX);
    for v in [cut, next] {
        for shift in 0..=1 {
            for sign in [false, true] {
                check_normalization(v.times10(shift).to_words(), max + 2 - (shift as i128), sign);
            }
        }
    }

    let mut count = 0;
    storage_matrix(|c, e, negative| {
        check_normalization(c, e, negative);
        count += 1;
    });
    println!(
        "Normalization exact value/storage matrix: {count} inputs plus 8 adjacent-cutoff controls"
    );
}

const MIN_EXP: i128 = i64::MIN as i128;
const MAX_EXP: i128 = i64::MAX as i128;
const EXP_BOUND: i128 = (1i128 << 64) + 512;
const STORAGE_EXPONENTS: [i128; 19] = [
    -EXP_BOUND,
    MIN_EXP - 77,
    MIN_EXP - 20,
    MIN_EXP - 1,
    MIN_EXP,
    MIN_EXP + 1,
    -1,
    0,
    1,
    MAX_EXP - 20,
    MAX_EXP - 1,
    MAX_EXP,
    MAX_EXP + 1,
    MAX_EXP + 2,
    MAX_EXP + 19,
    MAX_EXP + 76,
    MAX_EXP + 77,
    MAX_EXP + 78,
    EXP_BOUND,
];

fn storage_matrix(mut visit: impl FnMut([u64; 4], i128, bool)) {
    let mut rng = 0xa17a_29e4_53fe_aae9u64;
    let mut next_word = || {
        rng ^= rng << 13;
        rng ^= rng >> 7;
        rng ^= rng << 17;
        rng
    };
    for width in 0..=4 {
        for i in 0..256 {
            let mut base = [0; 4];
            for w in &mut base[..width] {
                *w = next_word();
            }
            if width != 0 {
                base[width - 1] >>= i % 64;
                if base[width - 1] == 0 {
                    base[width - 1] = 1;
                }
            }
            let core = Nat::from_words(base);
            for padding in [0, 1, 2, 18, 19, 20, 38, 76, 77] {
                let c = core.times10(padding);
                if !c.fits() {
                    continue;
                }
                for e in STORAGE_EXPONENTS {
                    for sign in [false, true] {
                        visit(c.to_words(), e, sign);
                    }
                }
            }
        }
    }
}

#[test]
#[ignore = "opt-in exact arithmetic checks"]
fn quotient_at_extreme_exponent_differences() {
    use Ordering::{Equal, Less};
    let n = |x| [x, 0, 0, 0];
    let dmax = i128::from(u64::MAX);
    for quantum in [-38, 0] {
        for delta in [-dmax, dmax] {
            if delta < 0 {
                // D*10^k is larger than twice any four-word N.
                let expected = Some(Packet {
                    coefficient: [0; 4],
                    exponent: quantum,
                    midpoint: Less,
                    inexact: true,
                });
                assert_eq!(actual([u64::MAX; 4], n(1), delta, quantum), expected);
            } else {
                let expected = Some(Packet {
                    coefficient: n(5),
                    exponent: delta - 1,
                    midpoint: Less,
                    inexact: false,
                });
                assert_eq!(actual(n(1), n(2), delta, quantum), expected);
                assert_eq!(actual(n(1), n(3), delta, quantum), None);
            }
        }
    }
    // Exact halfway at the requested quantum verifies the midpoint.
    assert_eq!(actual(n(1), n(2), 0, 0).unwrap().midpoint, Equal);
}

#[test]
#[ignore = "opt-in exact arithmetic checks"]
fn quotient_wide_exponent_matrix() {
    let mut seed = 0xaaa6_66a1_6010_22dfu64;
    let mut next = || {
        seed ^= seed << 13;
        seed ^= seed >> 7;
        seed ^= seed << 17;
        seed
    };
    let bound = i128::from(u64::MAX);
    let mut count = 0;
    for i in 0..32 {
        let mut n = core::array::from_fn(|_| next());
        let mut d = core::array::from_fn(|_| next());
        if i % 4 == 0 {
            n[i / 4 % 4] = 0;
        }
        if i % 4 == 1 {
            d[2..].fill(0);
        }
        if i % 4 == 2 {
            d = n;
        }
        if i % 4 == 3 {
            d[1..].fill(0);
        }
        for (delta, quantum) in [
            (-bound, -38),
            (-bound, 0),
            (bound, -38),
            (bound, 0),
            (-38, -38),
            (-39, -38),
            (-37, -38),
            (-79, 0),
            (-78, 0),
            (78, -38),
            (118, -38),
            (156, 0),
            (0, 0),
            (0, -38),
            (1, 0),
        ] {
            check_quotient(n, d, delta, quantum);
            count += 1;
        }
    }
    println!("Quotient wide-exponent matrix: {count} tuples");
}

type StoredResult = Result<([u64; 4], i64, bool), crate::fixed_exact::FixedExactError>;

fn observed_storage(c: [u64; 4], e: i128, negative: bool) -> StoredResult {
    crate::fixed_exact::normalize_fixed(Uint256(c), e, negative)
        .map(|x| (x.coefficient.0, x.exponent, x.negative))
}

fn check_storage_family(c: [u64; 4], e: i128, negative: bool) -> (u64, u64) {
    let original = Nat::from_words(c);
    assert!(!original.zero());
    assert!((-EXP_BOUND..=EXP_BOUND).contains(&e));
    let expected = observed_storage(c, e, negative);
    let mut forward = 0;
    let mut backward = 0;
    let mut x = original.clone();
    let mut adjusted = e;
    while adjusted > -EXP_BOUND {
        x.mul_small(10);
        if !x.fits() {
            break;
        }
        adjusted -= 1;
        let alternate = x.to_words();
        assert_eq!(
            observed_storage(alternate, adjusted, negative),
            expected,
            "Normalization equivalence: c={c:?}, e={e}, negative={negative}, alternate={alternate:?}, alternate_e={adjusted}"
        );
        forward += 1;
    }
    x = original;
    adjusted = e;
    while adjusted < EXP_BOUND {
        let (q, r) = x.div_small(10);
        if r != 0 {
            break;
        }
        x = q;
        adjusted += 1;
        let alternate = x.to_words();
        assert_eq!(
            observed_storage(alternate, adjusted, negative),
            expected,
            "Normalization equivalence: c={c:?}, e={e}, negative={negative}, alternate={alternate:?}, alternate_e={adjusted}"
        );
        backward += 1;
    }
    (forward, backward)
}

#[test]
#[ignore = "opt-in exact arithmetic checks"]
fn normalization_equivalent_encodings() {
    let canonical_zero = Ok(([0; 4], 0, false));
    let mut zero_count = 0;
    for e in STORAGE_EXPONENTS {
        for negative in [false, true] {
            assert_eq!(observed_storage([0; 4], e, negative), canonical_zero);
            zero_count += 1;
        }
    }
    let (mut anchors, mut forward, mut backward) = (0, 0, 0);
    let mut check = |c, e, negative| {
        if c != [0; 4] {
            let (up, down) = check_storage_family(c, e, negative);
            anchors += 1;
            forward += up;
            backward += down;
        }
    };
    storage_matrix(&mut check);
    let (center, _) = Nat::from_words([u64::MAX; 4]).div_small(100);
    let mut valued = 0;
    for adjustment in -8..=8 {
        let mut c = center.to_words();
        c[0] = c[0].checked_add_signed(adjustment).unwrap();
        for e in [
            MIN_EXP - 2,
            MIN_EXP - 1,
            MIN_EXP,
            MIN_EXP + 1,
            MIN_EXP + 2,
            MAX_EXP - 1,
            MAX_EXP,
            MAX_EXP + 1,
            MAX_EXP + 2,
            MAX_EXP + 3,
        ] {
            for negative in [false, true] {
                check_normalization(c, e, negative);
                valued += 1;
                check(c, e, negative);
            }
        }
    }
    println!(
        "Normalization exact Result equivalence: anchors={anchors}, forward={forward}, backward={backward}, zero={zero_count}, near-capacity anchors with value oracle={valued}"
    );
}

impl Nat {
    fn add(&mut self, other: &Self) {
        let count = self.0.len().max(other.0.len());
        self.0.resize(count, 0);
        let mut carry = 0u64;
        for (i, w) in self.0.iter_mut().enumerate() {
            let v = u64::from(*w) + u64::from(other.0.get(i).copied().unwrap_or(0)) + carry;
            *w = v as u32;
            carry = v >> 32;
        }
        if carry != 0 {
            self.0.push(carry as u32);
        }
    }

    fn decimal_len(&self) -> usize {
        let mut x = self.clone();
        let mut n = 0;
        while !x.zero() {
            x = x.div_small(10).0;
            n += 1;
        }
        n
    }
}

struct ReplayRng(u64);

impl ReplayRng {
    fn next(&mut self) -> u64 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        self.0
    }

    fn words(&mut self, width: usize) -> [u64; 4] {
        let mut a = [0; 4];
        for x in &mut a[..width] {
            *x = self.next();
        }
        let high_bit = (self.next() % 64) as u32;
        a[width - 1] >>= 63 - high_bit;
        a[width - 1] |= 1u64 << high_bit;
        a
    }
}

fn count_result(counts: &mut [u64; 2], fits: bool) {
    counts[usize::from(!fits)] += 1;
}

fn inverse_radix_shift(mut residue: Nat, d: &Nat, steps: usize) -> Nat {
    let d10 = d.div_small(10).1;
    assert!(matches!(d10, 1 | 3 | 7 | 9));
    // Pick b in 0..9 with r + b*d divisible by ten. The new
    // residue is (r+b*d)/10, which is < d, and 10*r' ≡ r (mod d).
    for _ in 0..steps {
        let r10 = residue.div_small(10).1;
        let b = (0..10)
            .find(|b| (r10 + b * d10).is_multiple_of(10))
            .unwrap();
        let mut extra = d.clone();
        extra.mul_small(b);
        residue.add(&extra);
        let (next, remainder) = residue.div_small(10);
        assert_eq!(remainder, 0);
        assert_eq!(next.ord(d), Ordering::Less);
        residue = next;
    }
    residue
}

#[derive(Clone, Copy, Debug)]
enum TailTarget {
    InexactZeroes,
    Nines,
    NineThenOther,
    ZeroThenNine,
}

fn constructed_tail(
    rng: &mut ReplayRng,
    width: usize,
    target: TailTarget,
    length: u32,
) -> ([u64; 4], [u64; 4], usize) {
    let max = Nat::from_words([u64::MAX; 4]);
    let decade = 10u32.pow(length);
    let denominator = 100 * decade;
    let digits = match target {
        TailTarget::InexactZeroes => 0,
        TailTarget::Nines => decade - 1,
        TailTarget::NineThenOther => decade - 10 + (1 + rng.next() % 8) as u32,
        TailTarget::ZeroThenNine => {
            (0..length).fold(0, |out, i| out * 10 + if i % 2 == 0 { 0 } else { 9 })
        }
    };
    for _ in 0..128 {
        let words = rng.words(width);
        let d = Nat::from_words(words);
        if d.ord(&Nat::word(u64::from(denominator))) == Ordering::Less
            || !matches!(d.div_small(10).1, 1 | 3 | 7 | 9)
        {
            continue;
        }
        let first_overflow = d.decimal_len();
        let chosen = 100 * digits + 15 + (rng.next() % 71) as u32;
        let mut r = d.clone();
        r.mul_small(chosen);
        let want = r.div_small(denominator).0;
        if want.zero() {
            continue;
        }
        let residue = inverse_radix_shift(want.clone(), &d, first_overflow - 1);
        let mut distance = max.clone();
        distance.sub(&residue);
        let (_, remainder) = distance.div_rem(&d);
        let mut n = max.clone();
        n.sub(&remainder);
        let previous = n.times10(first_overflow - 1);
        let (p, r) = previous.div_rem(&d);
        assert_eq!(r, want);
        if !p.fits() || previous.times10(1).div_rem(&d).0.fits() {
            continue;
        }

        let (observed_digits, terminal_r) = want.times10(length as usize).div_rem(&d);
        assert_eq!(observed_digits, Nat::word(u64::from(digits)));
        assert!(!terminal_r.zero());
        return (n.to_words(), words, first_overflow - 1 + length as usize);
    }
    panic!("insufficient width-boundary witnesses for {target:?} at width {width}");
}

#[test]
#[ignore = "opt-in exact arithmetic checks"]
fn quotient_constructed_tails() {
    let mut rng = ReplayRng(0xdf37_9dfd_792c_5dc1);
    let mut chosen_inputs = std::collections::HashSet::new();
    for target in [
        TailTarget::InexactZeroes,
        TailTarget::Nines,
        TailTarget::NineThenOther,
        TailTarget::ZeroThenNine,
    ] {
        let mut counts = [0; 2];
        let mut tested_quantum = [false; 39];
        for i in 0..2000 {
            let width = 1 + i % 4;
            let length = 2 + ((i / 39) % 3) as u32;
            let (n, d, steps) = loop {
                let (n, d, steps) = constructed_tail(&mut rng, width, target, length);
                if chosen_inputs.insert((n, d)) {
                    break (n, d, steps);
                }
            };
            let quantum = -38 + (i % 39) as i128;
            let delta = quantum + steps as i128;
            let out = check_quotient(n, d, delta, quantum);
            assert!(!out, "{target:?} at {quantum}");
            tested_quantum[i % 39] = true;
            count_result(&mut counts, out);
        }
        assert!(tested_quantum.into_iter().all(|x| x));
        println!(
            "Quotient constructed {target:?}: fit/reject={counts:?}; widths=[500;4], quantum=39/39"
        );
    }

    let mut exact_counts = [0; 2];
    for quantum in -38i128..=0 {
        let offset = 2 * (rng.next() % 1024);
        let odd = [u64::MAX - offset, u64::MAX, u64::MAX, u64::MAX];
        assert!(check_quotient(odd, [10, 0, 0, 0], quantum + 2, quantum));
        assert!(!check_quotient(odd, [2, 0, 0, 0], quantum + 1, quantum));
        exact_counts[0] += 1;
        exact_counts[1] += 1;
    }
    println!("Quotient exact stop before width / at width rejection: {exact_counts:?}");
}

#[test]
#[ignore = "opt-in exact arithmetic checks"]
fn quotient_wide_random_operands() {
    let mut rng = ReplayRng(0x8229_e308_149d_24ca);
    let mut counts = [0u64; 2];
    let mut widths = [[0u64; 4]; 4];
    let mut shifts = [0u64; 411];
    let mut quantum_values = [0u64; 39];
    for i in 0..100_000usize {
        let wn = 1 + i % 4;
        let wd = 1 + (i / 4) % 4;
        let n = rng.words(wn);
        let d = rng.words(wd);
        let shift_index = i % 411;
        let quantum_index = (i / 411) % 39;
        let shift = shift_index as i128 - 90;
        let quantum = quantum_index as i128 - 38;
        count_result(&mut counts, check_quotient(n, d, quantum + shift, quantum));
        widths[wn - 1][wd - 1] += 1;
        shifts[shift_index] += 1;
        quantum_values[quantum_index] += 1;
    }
    let mut endpoint_counts = [0; 2];
    for q in -38i128..=0 {
        for delta in [-i128::from(u64::MAX), i128::from(u64::MAX)] {
            for i in 0..16 {
                count_result(
                    &mut endpoint_counts,
                    check_quotient(rng.words(1 + i % 4), rng.words(1 + i / 4), delta, q),
                );
            }
        }
    }
    assert!(widths.iter().flatten().all(|n| *n == 6250));
    assert!(shifts.iter().all(|n| matches!(n, 243 | 244)));
    assert!(quantum_values.iter().all(|&n| n > 0));
    println!("Quotient random grid 100000: fit/reject={counts:?}; all widths={widths:?}");
    println!("Quotient delta endpoint matrix 1248: fit/reject={endpoint_counts:?}");
}

#[test]
#[ignore = "opt-in 256-bit width-boundary grid"]
fn quotient_width_boundary_grid() {
    const DIVISORS: [[u64; 4]; 8] = [
        [3, 0, 0, 0],
        [21, 0, 0, 0],
        [118, 0, 0, 0],
        [119, 0, 0, 0],
        [1, 1, 0, 0],
        [1, 0, 1, 0],
        [u64::MAX, u64::MAX, u64::MAX, (1 << 63) - 1],
        [1, 0, 0, 1 << 63],
    ];
    const SHIFTS: [i128; 15] = [
        -79, -78, -20, -19, -1, 0, 1, 2, 19, 20, 38, 77, 78, 154, 155,
    ];
    let mut counts = [0; 2];
    let mut negative_shortcut_checks = 0;
    for offset in 0..128 {
        let n = [u64::MAX - offset, u64::MAX, u64::MAX, u64::MAX];
        for d in DIVISORS {
            let lhs = Nat::from_words(n);
            let rhs = Nat::from_words(d);
            for quantum in [-38, -19, 0] {
                for shift in SHIFTS {
                    let delta = quantum + shift;
                    if shift == -79 {
                        let denominator = rhs.times10(79);
                        let (q, r) = lhs.div_rem(&denominator);
                        let full = packet(q, quantum, r, &denominator);
                        assert_eq!(
                            mathematical_f(&lhs, &rhs, delta, quantum),
                            Some(full),
                            "negative shortcut: n={n:?}, d={d:?}, quantum={quantum}",
                        );
                        negative_shortcut_checks += 1;
                    }
                    count_result(&mut counts, check_quotient(n, d, delta, quantum));
                }
            }
        }
    }
    assert_eq!(counts.iter().sum::<u64>(), 46_080);
    assert_eq!(negative_shortcut_checks, 3_072);
    assert!(counts.iter().all(|&count| count != 0));
    println!(
        "Quotient width grid fit/reject={counts:?}, full negative shortcut comparisons={negative_shortcut_checks}"
    );
}
