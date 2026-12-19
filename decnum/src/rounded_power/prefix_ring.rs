// SPDX-License-Identifier: Apache-2.0
use super::prefix_diagonal::power10_add;
use super::prefix_spec::*;
use super::{power10, residual_end, residual_step, residual_value};
use crate::big_decimal::{power_monotone, power_step, power_zero};
use vstd::arithmetic::div_mod::*;
use vstd::prelude::*;

verus! {
    proof fn append_mod_pow(low: int, d: int, n: int, i: int)
        requires 0 <= i <= n,
        ensures (low + d * power10(n as nat)) % power10(i as nat)
            == low % power10(i as nat),
    {
        power10_add(i as nat, (n - i) as nat);
        power_monotone(i as nat, i as nat);
        let p = power10(i as nat);
        let rest = power10((n - i) as nat);
        assert(low + d * power10(n as nat) == p * (d * rest) + low)
            by (nonlinear_arith)
            requires power10(n as nat) == p * rest;
        lemma_mod_multiples_vanish(d * rest, low, p);
    }

    proof fn append_preserves_digit(low: int, d: int, n: int, i: int)
        requires 0 <= low, 0 <= i < n,
        ensures (low + d * power10(n as nat)) / power10(i as nat) % 10
            == low / power10(i as nat) % 10,
    {
        power10_add(i as nat, (n - i) as nat);
        power_monotone(i as nat, i as nat);
        power_step((n - i - 1) as nat);
        let p = power10(i as nat);
        let rest = power10((n - i) as nat);
        let q = low / p;
        let r = low % p;
        lemma_mod_bound(low, p);
        lemma_fundamental_div_mod(low, p);
        assert(low + d * power10(n as nat) == (q + d * rest) * p + r)
            by (nonlinear_arith)
            requires power10(n as nat) == p * rest, low == p * q + r;
        lemma_fundamental_div_mod_converse(
            low + d * power10(n as nat), p, q + d * rest, r,
        );
        assert(q + d * rest == 10 * (d * power10((n - i - 1) as nat)) + q)
            by (nonlinear_arith)
            requires rest == 10 * power10((n - i - 1) as nat);
        lemma_mod_multiples_vanish(d * power10((n - i - 1) as nat), q, 10);
    }

    proof fn distinct_slots(i: int, n: int, capacity: int)
        requires 0 < capacity, 0 <= i < n, n - capacity < i,
        ensures i % capacity != n % capacity,
    {
        lemma_fundamental_div_mod(i, capacity);
        lemma_fundamental_div_mod(n, capacity);
        if i % capacity == n % capacity {
            let difference = n / capacity - i / capacity;
            assert(n - i == capacity * difference) by (nonlinear_arith)
                requires
                    n == capacity * (n / capacity) + n % capacity,
                    i == capacity * (i / capacity) + i % capacity,
                    n % capacity == i % capacity,
                    difference == n / capacity - i / capacity;
            if difference <= 0 {
                assert(n - i <= 0) by (nonlinear_arith)
                    requires capacity > 0, difference <= 0,
                        n - i == capacity * difference;
            } else {
                assert(n - i >= capacity) by (nonlinear_arith)
                    requires capacity > 0, difference > 0,
                        n - i == capacity * difference;
            }
        }
    }

    proof fn discarded_next(ring: Seq<u8>, n: int, low: int, lost: bool, d: int)
        requires packed(ring, n, low, lost),
        ensures
            (lost || (n >= ring.len() && ring[n % ring.len() as int] != 0))
                == ((low + d * power10(n as nat))
                    % power10(cut(n + 1, ring.len() as int) as nat) != 0),
    {
        let capacity = ring.len() as int;
        let before = cut(n, capacity);
        let after = cut(n + 1, capacity);
        assert(0 <= after <= n);
        append_mod_pow(low, d, n, after);
        if n < capacity {
            assert(before == 0 && after == 0);
        } else {
            let t = n - capacity;
            assert(before == t && after == t + 1);
            assert(0 <= t < n);
            lemma_mod_bound(n, capacity);
            lemma_mod_bound(t, capacity);
            lemma_mod_sub_multiples_vanish(n, capacity);
            assert(t % capacity == n % capacity);
            assert(ring[t % capacity] as int == (low / power10(t as nat)) % 10);
            let p = power10(t as nat);
            let q = (low / p) % 10;
            let r = low % p;
            power_monotone(t as nat, t as nat);
            power_step(t as nat);
            lemma_mod_bound(low / p, 10);
            lemma_mod_bound(low, p);
            lemma_mod_breakdown(low, p, 10);
            assert(power10((t + 1) as nat) == p * 10);
            assert(low % power10((t + 1) as nat) == p * q + r);
            assert((p * q + r != 0) == (q != 0 || r != 0))
                by (nonlinear_arith)
                requires p > 0, q >= 0, r >= 0;
        }
    }

    pub(super) proof fn packed_zero(ring: Seq<u8>)
        requires ring.len() > 0,
        ensures packed(ring, 0, 0, false),
    {
        power_zero();
    }

    pub(super) proof fn packed_next(ring: Seq<u8>, n: int, low: int, lost: bool, d: int)
        requires packed(ring, n, low, lost), 0 <= d < 10,
        ensures packed(
            ring.update(n % ring.len() as int, d as u8),
            n + 1,
            low + d * power10(n as nat),
            lost || (n >= ring.len() && ring[n % ring.len() as int] != 0),
        ),
    {
        let capacity = ring.len() as int;
        let next = ring.update(n % capacity, d as u8);
        let added = low + d * power10(n as nat);
        power_monotone(n as nat, n as nat);
        power_step(n as nat);
        assert(0 <= added < power10((n + 1) as nat)) by (nonlinear_arith)
            requires 0 <= low < power10(n as nat), 0 <= d < 10,
                0 < power10(n as nat), added == low + d * power10(n as nat),
                power10((n + 1) as nat) == 10 * power10(n as nat);
        lemma_mod_bound(n, capacity);
        assert(next.len() == capacity);
        assert forall|i: int| cut(n + 1, capacity) <= i < n + 1 implies
            #[trigger] next[i % capacity] as int
                == (added / power10(i as nat)) % 10 by {
            assert(0 <= i <= n);
            lemma_mod_bound(i, capacity);
            if i == n {
                lemma_fundamental_div_mod_converse(
                    added, power10(n as nat), d, low,
                );
                lemma_small_mod(d as nat, 10);
            } else {
                assert(cut(n, capacity) <= i < n);
                assert(n - capacity < i);
                distinct_slots(i, n, capacity);
                assert(ring[i % capacity] as int == (low / power10(i as nat)) % 10);
                append_preserves_digit(low, d, n, i);
            }
        };
        discarded_next(ring, n, low, lost, d);
    }

    proof fn retained_reconstruct(ring: Seq<u8>, n: int, low: int, lost: bool, i: int)
        requires
            packed(ring, n, low, lost),
            0 <= i <= n - cut(n, ring.len() as int),
        ensures
            residual_value(
                Seq::new((n - cut(n, ring.len() as int)) as nat,
                    |j: int| ring[(cut(n, ring.len() as int) + j) % ring.len() as int]),
                i,
            ) == low / power10((cut(n, ring.len() as int) + i) as nat),
        decreases n - cut(n, ring.len() as int) - i,
    {
        let start = cut(n, ring.len() as int);
        let length = n - start;
        let digits = Seq::new(length as nat,
            |j: int| ring[(start + j) % ring.len() as int]);
        assert(0 <= start <= n);
        assert(digits.len() == length);
        if i == length {
            residual_end(digits);
            power_monotone(n as nat, n as nat);
            lemma_basic_div(low, power10(n as nat));
        } else {
            retained_reconstruct(ring, n, low, lost, i + 1);
            assert(0 <= start + i < n);
            lemma_mod_bound(start + i, ring.len() as int);
            assert(digits[i] as int == (low / power10((start + i) as nat)) % 10);
            let p = power10((start + i) as nat);
            power_monotone((start + i) as nat, (start + i) as nat);
            power_step((start + i) as nat);
            lemma_div_denominator(low, p, 10);
            let q = low / p;
            lemma_fundamental_div_mod(q, 10);
            residual_step(digits, i);
            assert(power10((start + i + 1) as nat) == p * 10);
        }
    }

    pub(super) proof fn packed_retained(ring: Seq<u8>, n: int, low: int, lost: bool)
        requires packed(ring, n, low, lost), n > 0,
        ensures retained(ring, n) == low / power10(cut(n, ring.len() as int) as nat),
    {
        retained_reconstruct(ring, n, low, lost, 0);
    }
}
