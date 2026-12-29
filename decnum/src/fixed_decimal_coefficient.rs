// SPDX-License-Identifier: Apache-2.0
pub use crate::decimal_factors::strip_u128_trailing_zeros;

use crate::{Uint256, decimal_limb::digits_u128};

#[doc(hidden)]
pub trait DecimalCoefficient: Copy {
    fn is_zero(self) -> bool;
    fn digits(self) -> i64;
    fn trailing_decimal_zeros(self, limit: u64) -> u32;
}

impl DecimalCoefficient for u128 {
    #[inline]
    fn is_zero(self) -> bool {
        self == 0
    }

    #[inline]
    fn digits(self) -> i64 {
        digits_u128(self)
    }

    #[inline]
    fn trailing_decimal_zeros(self, limit: u64) -> u32 {
        strip_u128_trailing_zeros(self, limit).1
    }
}

impl DecimalCoefficient for Uint256 {
    #[inline]
    fn is_zero(self) -> bool {
        self.is_zero()
    }

    #[inline]
    fn digits(self) -> i64 {
        self.digits()
    }

    #[inline]
    fn trailing_decimal_zeros(self, limit: u64) -> u32 {
        self.trailing_decimal_zeros(limit)
    }
}

#[doc(hidden)]
pub fn significant_digit_range(input: Uint256, out: &mut [u8; 78]) -> core::ops::Range<usize> {
    let first = coefficient_into_decimal(input, out);
    let end = out[first..]
        .iter()
        .rposition(|&byte| byte != b'0')
        .map_or(first, |index| first + index + 1);
    first..end
}

pub(crate) fn coefficient_into_decimal(input: Uint256, out: &mut [u8; 78]) -> usize {
    let mut first = out.len();
    let mut top = input.split_decimal_blocks(|mut word| {
        let end = first;
        first -= 19;
        for digit in out[first..end].iter_mut().rev() {
            *digit = b'0' + (word % 10) as u8;
            word /= 10;
        }
    });
    loop {
        first -= 1;
        out[first] = b'0' + (top % 10) as u8;
        top /= 10;
        if top == 0 {
            return first;
        }
    }
}

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
verus! {
    pub open spec fn decimal_block_value(blocks: Seq<u64>, top: u64) -> int
        decreases blocks.len(),
    {
        if blocks.len() == 0 {
            top as int
        } else {
            blocks[0] as int + 10_000_000_000_000_000_000int
                * decimal_block_value(blocks.drop_first(), top)
        }
    }

    pub proof fn compose_decimal_blocks(states: Seq<int>, blocks: Seq<u64>, top: u64)
        requires
            states.len() == blocks.len() + 1,
            states[blocks.len() as int] == top as int,
            forall |i: int| 0 <= i < blocks.len() ==>
                #[trigger] states[i] == 10_000_000_000_000_000_000int * states[i + 1] + blocks[i] as int,
        ensures states[0] == decimal_block_value(blocks, top),
        decreases blocks.len(),
    {
        if blocks.len() > 0 {
            let s = states.drop_first();
            let b = blocks.drop_first();
            assert forall |i: int| 0 <= i < b.len() implies
                #[trigger] s[i] == 10_000_000_000_000_000_000int * s[i + 1] + b[i] as int by {
                assert(states[i + 1] == 10_000_000_000_000_000_000int * states[i + 2] + blocks[i + 1] as int);
            }
            compose_decimal_blocks(s, b, top);
            assert(states[0] == 10_000_000_000_000_000_000int * states[1] + blocks[0] as int);
        }
    }

    pub proof fn decimal_block_quotient_bound(value: int, quotient: int, rem: int, previous_max: int, next_max: int)
        requires
            10_000_000_000_000_000_000int <= value <= previous_max,
            value == quotient * 10_000_000_000_000_000_000int + rem,
            0 <= rem < 10_000_000_000_000_000_000int,
            previous_max < (next_max + 1) * 10_000_000_000_000_000_000int,
        ensures 1 <= quotient <= next_max, quotient <= value,
    {
    }

    pub proof fn decimal_block_caps()
        ensures
            crate::div_word::word_value(seq![18446744073709551615u64, 18446744073709551615u64, 18446744073709551615u64, 18446744073709551615u64]) == 115792089237316195423570985008687907853269984665640564039457584007913129639935int,
            crate::div_word::word_value(seq![4345028120788062185u64, 6225051964306646474u64, 15581492618384294730u64, 1u64]) == 11579208923731619542357098500868790785326998466564056403945int,
            crate::div_word::word_value(seq![6601983304575035524u64, 7430785132738152790u64, 3u64, 0u64]) == 1157920892373161954235709850086879078532int,
            crate::div_word::word_value(seq![5111624795058885727u64, 6u64, 0u64, 0u64]) == 115792089237316195423int,
            crate::div_word::word_value(seq![11u64, 0u64, 0u64, 0u64]) == 11int,
            crate::big_decimal::radix() * crate::big_decimal::radix() * crate::big_decimal::radix() * crate::big_decimal::radix() == 115792089237316195423570985008687907853269984665640564039457584007913129639936int,
            115792089237316195423570985008687907853269984665640564039457584007913129639935int == 11579208923731619542357098500868790785326998466564056403945int * 10_000_000_000_000_000_000int + 7584007913129639935int,
            11579208923731619542357098500868790785326998466564056403945int == 1157920892373161954235709850086879078532int * 10_000_000_000_000_000_000int + 6998466564056403945int,
            1157920892373161954235709850086879078532int == 115792089237316195423int * 10_000_000_000_000_000_000int + 5709850086879078532int,
            115792089237316195423int == 11int * 10_000_000_000_000_000_000int + 5792089237316195423int,
            11int < 100,
            11int < 10_000_000_000_000_000_000int,
            115792089237316195423570985008687907853269984665640564039457584007913129639935int < 100int * 10_000_000_000_000_000_000int * 10_000_000_000_000_000_000int * 10_000_000_000_000_000_000int * 10_000_000_000_000_000_000int,
    {
        reveal_with_fuel(crate::div_word::word_value, 5);
    }
    pub proof fn decimal_block_input_bound(w: Seq<u64>)
        requires w.len() == 4,
        ensures crate::div_word::word_value(w) <= 115792089237316195423570985008687907853269984665640564039457584007913129639935int,
    {
        reveal_with_fuel(crate::div_word::word_value, 5);
    }

    pub open spec fn decimal_power10(n: nat) -> int
        decreases n,
    {
        if n == 0 { 1 } else { 10 * decimal_power10((n - 1) as nat) }
    }

    pub open spec fn decimal_digits_le(w: int, n: nat) -> Seq<int>
        decreases n,
    {
        if n == 0 {
            Seq::empty()
        } else {
            seq![w % 10] + decimal_digits_le(w / 10, (n - 1) as nat)
        }
    }

    pub open spec fn decimal_digit_at(w: int, i: nat) -> int
        decreases i,
    {
        if i == 0 { w % 10 } else { decimal_digit_at(w / 10, (i - 1) as nat) }
    }

    pub open spec fn decimal_digits_value(digits: Seq<int>) -> int
        decreases digits.len(),
    {
        if digits.len() == 0 {
            0
        } else {
            digits[0] + 10 * decimal_digits_value(digits.drop_first())
        }
    }

    pub open spec fn top_width(w: int) -> nat
        decreases w,
    {
        if w < 10 { 1 } else { 1 + top_width(w / 10) }
    }

    pub proof fn padded_digits(w: int, n: nat)
        requires 0 <= w < decimal_power10(n),
        ensures
            decimal_digits_le(w, n).len() == n,
            forall |i: int| 0 <= i < n ==>
                0 <= #[trigger] decimal_digits_le(w, n)[i] < 10
                && decimal_digits_le(w, n)[i] == decimal_digit_at(w, i as nat),
            decimal_digits_value(decimal_digits_le(w, n)) == w,
            n > 0 && w >= decimal_power10((n - 1) as nat) ==>
                decimal_digits_le(w, n)[n - 1] != 0,
        decreases n,
    {
        reveal_with_fuel(decimal_power10, 2);
        reveal_with_fuel(decimal_digits_le, 2);
        reveal_with_fuel(decimal_digits_value, 2);
        if n > 0 {
            let m = (n - 1) as nat;
            let q = w / 10;
            let low = w % 10;
            vstd::arithmetic::div_mod::lemma_fundamental_div_mod(w, 10);
            assert(0 <= q < decimal_power10(m));
            assert(0 <= low < 10);
            padded_digits(q, m);
            let tail = decimal_digits_le(q, m);
            let digits = decimal_digits_le(w, n);
            assert(digits =~= seq![low] + tail);
            assert(digits.drop_first() =~= tail);
            assert forall |i: int| 0 <= i < n implies
                0 <= #[trigger] digits[i] < 10 && digits[i] == decimal_digit_at(w, i as nat) by {
                if i == 0 {
                    assert(digits[i] == low);
                } else {
                    assert(digits[i] == tail[i - 1]);
                    assert(decimal_digit_at(w, i as nat) == decimal_digit_at(q, (i - 1) as nat));
                }
            }
            if w >= decimal_power10(m) {
                if m == 0 {
                    assert(w == low);
                    assert(w >= 1);
                } else {
                    assert(q >= decimal_power10((m - 1) as nat));
                    assert(digits[n - 1] == tail[m - 1]);
                }
            }
        }
    }

    pub proof fn top_bounds(w: int)
        requires 0 < w,
        ensures
            top_width(w) > 0,
            decimal_power10((top_width(w) - 1) as nat) <= w < decimal_power10(top_width(w)),
        decreases w,
    {
        reveal_with_fuel(decimal_power10, 2);
        reveal_with_fuel(top_width, 2);
        if w >= 10 {
            let q = w / 10;
            let m = top_width(q);
            assert(0 < q < w);
            top_bounds(q);
            vstd::arithmetic::div_mod::lemma_fundamental_div_mod(w, 10);
            assert(decimal_power10(m) == 10 * decimal_power10((m - 1) as nat));
            assert(decimal_power10(m + 1) == 10 * decimal_power10(m));
        }
    }

    pub proof fn top_digits(w: int)
        requires 0 < w,
        ensures
            0 < top_width(w),
            decimal_power10((top_width(w) - 1) as nat) <= w < decimal_power10(top_width(w)),
            decimal_digits_le(w, top_width(w)).len() == top_width(w),
            forall |i: int| 0 <= i < top_width(w) ==>
                0 <= #[trigger] decimal_digits_le(w, top_width(w))[i] < 10,
            decimal_digits_le(w, top_width(w))[top_width(w) - 1] != 0,
            decimal_digits_value(decimal_digits_le(w, top_width(w))) == w,
    {
        top_bounds(w);
        padded_digits(w, top_width(w));
    }

    pub proof fn append_digit_values(a: Seq<int>, b: Seq<int>)
        ensures
            decimal_digits_value(a + b)
                == decimal_digits_value(a) + decimal_power10(a.len()) * decimal_digits_value(b),
        decreases a.len(),
    {
        if a.len() > 0 {
            let tail = a.drop_first();
            assert((a + b).drop_first() =~= tail + b);
            append_digit_values(tail, b);
            let p = decimal_power10(tail.len());
            let v = decimal_digits_value(b);
            assert(10 * (p * v) == (10 * p) * v) by (nonlinear_arith);
        } else {
            assert(a + b =~= b);
        }
    }

    pub open spec fn writer_digits_le(blocks: Seq<u64>, top: u64) -> Seq<int>
        decreases blocks.len(),
    {
        if blocks.len() == 0 {
            decimal_digits_le(top as int, top_width(top as int))
        } else {
            decimal_digits_le(blocks[0] as int, 19) + writer_digits_le(blocks.drop_first(), top)
        }
    }

    pub proof fn writer_digit_composition(blocks: Seq<u64>, top: u64)
        requires
            top < 10_000_000_000_000_000_000u64,
            blocks.len() <= 4,
            blocks.len() > 0 ==> top > 0,
            blocks.len() == 4 ==> top < 100,
            forall |i: int| 0 <= i < blocks.len() ==>
                #[trigger] blocks[i] < 10_000_000_000_000_000_000u64,
        ensures
            writer_digits_le(blocks, top).len() == 19 * blocks.len() + top_width(top as int),
            forall |i: int| 0 <= i < writer_digits_le(blocks, top).len() ==>
                0 <= #[trigger] writer_digits_le(blocks, top)[i] < 10,
            decimal_digits_value(writer_digits_le(blocks, top)) == decimal_block_value(blocks, top),
            decimal_block_value(blocks, top) >= 0,
            top > 0 ==> decimal_block_value(blocks, top) > 0,
            decimal_block_value(blocks, top) > 0 ==>
                writer_digits_le(blocks, top).last() != 0,
            decimal_block_value(blocks, top) == 0 ==>
                writer_digits_le(blocks, top) =~= seq![0int],
        decreases blocks.len(),
    {
        let d = writer_digits_le(blocks, top);
        if blocks.len() == 0 {
            if top == 0 {
                reveal_with_fuel(decimal_digits_le, 2);
                reveal_with_fuel(decimal_digits_value, 2);
                assert(top_width(0) == 1);
                assert(d =~= seq![0int]);
                assert(decimal_digits_value(d) == 0);
            } else {
                top_digits(top as int);
            }
        } else {
            let more = blocks.drop_first();
            assert forall |i: int| 0 <= i < more.len() implies
                #[trigger] more[i] < 10_000_000_000_000_000_000u64 by {
                assert(more[i] == blocks[i + 1]);
            }
            writer_digit_composition(more, top);
            let head = decimal_digits_le(blocks[0] as int, 19);
            let rest = writer_digits_le(more, top);
            assert(decimal_power10(19) == 10_000_000_000_000_000_000int) by (compute_only);
            padded_digits(blocks[0] as int, 19);
            append_digit_values(head, rest);
            assert(rest.len() > 0) by {
                top_bounds(top as int);
            }
            assert(d.last() == rest.last());
            assert(top > 0);
            assert(decimal_block_value(more, top) > 0);
            assert(rest.last() != 0);
            assert(decimal_digits_value(d) == blocks[0] as int
                + 10_000_000_000_000_000_000int * decimal_block_value(more, top));
            assert forall |i: int| 0 <= i < d.len() implies
                0 <= #[trigger] d[i] < 10 by {
                if i < 19 {
                    assert(d[i] == head[i]);
                } else {
                    assert(d[i] == rest[i - 19]);
                }
            }
        }
    }

    pub open spec fn reverse_digits(d: Seq<int>) -> Seq<int> {
        Seq::new(d.len(), |i: int| d[(d.len() as int) - 1 - i])
    }

    pub open spec fn decimal_value_be(d: Seq<int>) -> int
        decreases d.len(),
    {
        if d.len() == 0 {
            0
        } else {
            10 * decimal_value_be(d.drop_last()) + d.last()
        }
    }

    pub proof fn reverse_preserves_value(d: Seq<int>)
        ensures decimal_value_be(reverse_digits(d)) == decimal_digits_value(d),
        decreases d.len(),
    {
        if d.len() > 0 {
            let r = reverse_digits(d);
            let tail = d.drop_first();
            assert(r.last() == d[0]);
            assert(r.drop_last() =~= reverse_digits(tail));
            reverse_preserves_value(tail);
        }
    }

    pub proof fn canonical_writer_digits(blocks: Seq<u64>, top: u64)
        requires
            top < 10_000_000_000_000_000_000u64,
            blocks.len() <= 4,
            blocks.len() > 0 ==> top > 0,
            blocks.len() == 4 ==> top < 100,
            forall |i: int| 0 <= i < blocks.len() ==>
                #[trigger] blocks[i] < 10_000_000_000_000_000_000u64,
        ensures
            reverse_digits(writer_digits_le(blocks, top)).len()
                == 19 * blocks.len() + top_width(top as int),
            reverse_digits(writer_digits_le(blocks, top)).len() > 0,
            forall |i: int| 0 <= i < reverse_digits(writer_digits_le(blocks, top)).len() ==>
                0 <= #[trigger] reverse_digits(writer_digits_le(blocks, top))[i] < 10,
            decimal_value_be(reverse_digits(writer_digits_le(blocks, top)))
                == decimal_block_value(blocks, top),
            decimal_block_value(blocks, top) > 0 ==>
                reverse_digits(writer_digits_le(blocks, top))[0] != 0,
            decimal_block_value(blocks, top) == 0 ==>
                reverse_digits(writer_digits_le(blocks, top)) =~= seq![0int],
    {
        writer_digit_composition(blocks, top);
        let d = writer_digits_le(blocks, top);
        let r = reverse_digits(d);
        if top > 0 {
            top_bounds(top as int);
        }
        assert(r.len() > 0);
        reverse_preserves_value(d);
        assert(r[0] == d.last());
        assert forall |i: int| 0 <= i < r.len() implies
            0 <= #[trigger] r[i] < 10 by {
            assert(r[i] == d[d.len() - 1 - i]);
        }
    }

    pub open spec fn writer_loop_width(t: int) -> nat
        decreases t when 0 <= t
    {
        if t / 10 == 0 { 1 } else { 1 + writer_loop_width(t / 10) }
    }

    pub proof fn writer_loop_width_matches(t: int)
        requires 0 <= t,
        ensures writer_loop_width(t) == top_width(t),
        decreases t,
    {
        if t >= 10 {
            let q = t / 10;
            assert(0 < q < t);
            writer_loop_width_matches(q);
        }
    }

}

#[cfg(all(test, not(verus_keep_ghost)))]
#[test]
fn fixed_decimal_digits_match_integer_formatting_at_inline_boundaries() {
    for value in [
        0,
        1,
        9,
        10,
        99,
        10u128.pow(19) - 1,
        10u128.pow(19),
        10u128.pow(38),
        u128::MAX,
    ] {
        let coefficient = Uint256([value as u64, (value >> 64) as u64, 0, 0]);
        let mut bytes = [0; 78];
        let start = coefficient_into_decimal(coefficient, &mut bytes);
        assert_eq!(&bytes[start..], value.to_string().as_bytes());
    }
}

#[cfg(all(test, not(verus_keep_ghost)))]
#[test]
fn fixed_decimal_converts_the_entire_256_bit_magnitude() {
    let mut bytes = [0; 78];
    let start = coefficient_into_decimal(Uint256([u64::MAX; 4]), &mut bytes);
    // 2^256 - 1, computed independently of the decimal formatter.
    assert_eq!(
        &bytes[start..],
        b"115792089237316195423570985008687907853269984665640564039457584007913129639935",
    );
}

#[test]
fn narrow_decimal_digits_and_padding_match_decimal_text() {
    let mut coefficients = vec![0, 1, u64::MAX as u128, 1 << 64, u128::MAX];
    for exponent in 1..=38 {
        let power = 10u128.pow(exponent);
        coefficients.extend([power - 1, power, power + 1]);
    }
    for coefficient in coefficients {
        let text = coefficient.to_string();
        let digits = text.len() as i64;
        let zeros = if coefficient == 0 {
            0
        } else {
            (text.len() - text.trim_end_matches('0').len()) as u32
        };
        let wide = Uint256([coefficient as u64, (coefficient >> 64) as u64, 0, 0]);
        assert_eq!(digits_u128(coefficient), digits);
        assert_eq!(wide.digits(), digits);
        for limit in (0..=40).chain([u64::MAX]) {
            let expected = u64::from(zeros).min(limit) as u32;
            assert_eq!(coefficient.trailing_decimal_zeros(limit), expected);
            assert_eq!(wide.trailing_decimal_zeros(limit), expected);
        }
    }
}
