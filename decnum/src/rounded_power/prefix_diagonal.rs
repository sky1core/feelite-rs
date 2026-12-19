// SPDX-License-Identifier: Apache-2.0
use super::prefix_spec::{diagonal, diagonal_prefix, digit, positive, shorter, value};
use super::{decimal_digits, power10, residual_top_nonzero, residual_width};
use vstd::prelude::*;

verus! {
    pub(super) proof fn power10_add(m: nat, n: nat)
        ensures power10(m + n) == power10(m) * power10(n),
        decreases m,
    {
        if m == 0 {
            crate::big_decimal::power_zero();
        } else {
            power10_add((m - 1) as nat, n);
            crate::big_decimal::power_step((m - 1) as nat);
            crate::big_decimal::power_step((m + n - 1) as nat);
            assert(10 * (power10((m - 1) as nat) * power10(n))
                == (10 * power10((m - 1) as nat)) * power10(n)) by (nonlinear_arith);
        }
    }

    proof fn prefix_before_window(a: Seq<u8>, b: Seq<u8>, k: int, start: int, n: nat)
        requires
            0 <= k,
            start == (if k + 1 > b.len() { k + 1 - b.len() } else { 0 }),
            n <= start,
        ensures diagonal_prefix(a, b, k, n) == 0,
        decreases n,
    {
        reveal(diagonal_prefix);
        if n > 0 {
            prefix_before_window(a, b, k, start, (n - 1) as nat);
            assert(k - (n - 1) >= b.len());
            assert(digit(b, k - (n - 1)) == 0);
        }
    }

    proof fn prefix_after_window(a: Seq<u8>, b: Seq<u8>, k: int, low: nat, n: nat)
        requires low <= n <= a.len(), low == a.len() || k < low,
        ensures diagonal_prefix(a, b, k, n) == diagonal_prefix(a, b, k, low),
        decreases n - low,
    {
        if n > low {
            prefix_after_window(a, b, k, low, (n - 1) as nat);
            reveal(diagonal_prefix);
            assert(k - (n - 1) < 0);
            assert(digit(b, k - (n - 1)) == 0);
        }
    }

    pub(super) proof fn diagonal_window(
        a: Seq<u8>, b: Seq<u8>, k: int, start: int, end: int,
    )
        requires
            positive(a), positive(b),
            0 <= k < a.len() + b.len() - 1,
            start == (if k + 1 > b.len() { k + 1 - b.len() } else { 0 }),
            end == (if k < a.len() - 1 { k } else { a.len() - 1 }),
        ensures
            0 <= start <= end < a.len(),
            0 <= k - end <= k - start < b.len(),
            end - start + 1 <= shorter(a, b),
            diagonal_prefix(a, b, k, start as nat) == 0,
            diagonal_prefix(a, b, k, (end + 1) as nat) == diagonal(a, b, k),
    {
        prefix_before_window(a, b, k, start, start as nat);
        assert(end + 1 == a.len() || k < end + 1);
        prefix_after_window(a, b, k, (end + 1) as nat, a.len());
    }

    pub(super) proof fn product_bounds(a: Seq<u8>, b: Seq<u8>)
        requires positive(a), positive(b),
        ensures
            power10((a.len() + b.len() - 2) as nat) <= value(a) * value(b),
            value(a) * value(b) < power10(a.len() + b.len()),
    {
        residual_width(a, 0);
        residual_width(b, 0);
        residual_top_nonzero(a, 0);
        residual_top_nonzero(b, 0);
        crate::big_decimal::power_monotone(0, (a.len() - 1) as nat);
        crate::big_decimal::power_monotone(0, (b.len() - 1) as nat);
        power10_add((a.len() - 1) as nat, (b.len() - 1) as nat);
        power10_add(a.len(), b.len());
        assert(power10((a.len() - 1) as nat) * power10((b.len() - 1) as nat)
            <= value(a) * value(b)) by (nonlinear_arith)
            requires
                0 < power10((a.len() - 1) as nat) <= value(a),
                0 < power10((b.len() - 1) as nat) <= value(b);
        assert(value(a) * value(b) < power10(a.len()) * power10(b.len())) by (nonlinear_arith)
            requires
                0 <= value(a) < power10(a.len()),
                0 <= value(b) < power10(b.len());
    }
}
