// SPDX-License-Identifier: Apache-2.0
use super::prefix_diagonal::power10_add;
use super::prefix_spec::*;
use super::{power10, residual_end, residual_step, residual_value};
use vstd::prelude::*;

verus! {
    pub(super) closed spec fn low_value(xs: Seq<u8>, n: nat) -> int
        decreases n,
    {
        if n == 0 { 0 }
        else { low_value(xs, (n - 1) as nat) + digit(xs, n - 1) * power10((n - 1) as nat) }
    }

    pub(super) proof fn low_value_split(xs: Seq<u8>, n: nat)
        requires n <= xs.len(),
        ensures low_value(xs, n) + residual_value(xs, n as int) * power10(n) == value(xs),
        decreases n,
    {
        reveal(low_value);
        if n == 0 {
            crate::big_decimal::power_zero();
        } else {
            low_value_split(xs, (n - 1) as nat);
            residual_step(xs, n - 1);
            crate::big_decimal::power_step((n - 1) as nat);
            assert(low_value(xs, n) + residual_value(xs, n as int) * power10(n) == value(xs))
                by (nonlinear_arith)
                requires
                    low_value(xs, (n - 1) as nat)
                        + residual_value(xs, n - 1) * power10((n - 1) as nat) == value(xs),
                    residual_value(xs, n - 1) == 10 * residual_value(xs, n as int) + digit(xs, n - 1),
                    power10(n) == 10 * power10((n - 1) as nat),
                    low_value(xs, n) == low_value(xs, (n - 1) as nat)
                        + digit(xs, n - 1) * power10((n - 1) as nat);
        }
    }

    pub(super) proof fn low_value_after(xs: Seq<u8>, n: nat)
        requires xs.len() <= n,
        ensures low_value(xs, n) == value(xs),
        decreases n,
    {
        if n == xs.len() {
            low_value_split(xs, n);
            residual_end(xs);
        } else {
            low_value_after(xs, (n - 1) as nat);
            reveal(low_value);
        }
    }

    closed spec fn weighted_row(xs: Seq<u8>, offset: nat, count: nat) -> int
        decreases count,
    {
        if count == 0 { 0 }
        else {
            weighted_row(xs, offset, (count - 1) as nat)
                + digit(xs, count - 1 - offset) * power10((count - 1) as nat)
        }
    }

    proof fn weighted_row_shift(xs: Seq<u8>, offset: nat, count: nat)
        ensures weighted_row(xs, offset, count)
            == if count <= offset { 0 }
                else { power10(offset) * low_value(xs, (count - offset) as nat) },
        decreases count,
    {
        reveal(weighted_row);
        if count != 0 {
            weighted_row_shift(xs, offset, (count - 1) as nat);
            if count > offset {
                let length = (count - offset) as nat;
                reveal(low_value);
                power10_add(offset, (length - 1) as nat);
                if count - 1 == offset {
                    assert(low_value(xs, (length - 1) as nat) == 0);
                }
                assert(weighted_row(xs, offset, count)
                    == power10(offset) * low_value(xs, length)) by (nonlinear_arith)
                    requires
                        weighted_row(xs, offset, (count - 1) as nat)
                            == power10(offset) * low_value(xs, (length - 1) as nat),
                        weighted_row(xs, offset, count)
                            == weighted_row(xs, offset, (count - 1) as nat)
                                + digit(xs, length - 1) * power10((count - 1) as nat),
                        power10((count - 1) as nat)
                            == power10(offset) * power10((length - 1) as nat),
                        low_value(xs, length) == low_value(xs, (length - 1) as nat)
                            + digit(xs, length - 1) * power10((length - 1) as nat);
            }
        }
    }

    closed spec fn partial_rows(a: Seq<u8>, b: Seq<u8>, count: nat, rows: nat) -> int
        decreases count,
    {
        if count == 0 { 0 }
        else {
            partial_rows(a, b, (count - 1) as nat, rows)
                + diagonal_prefix(a, b, count - 1, rows) * power10((count - 1) as nat)
        }
    }

    proof fn partial_rows_full(a: Seq<u8>, b: Seq<u8>, count: nat)
        ensures partial_rows(a, b, count, a.len()) == partial_product(a, b, count),
        decreases count,
    {
        reveal(partial_rows);
        reveal(partial_product);
        if count > 0 { partial_rows_full(a, b, (count - 1) as nat); }
    }

    proof fn partial_rows_empty(a: Seq<u8>, b: Seq<u8>, count: nat)
        ensures partial_rows(a, b, count, 0) == 0,
        decreases count,
    {
        reveal(partial_rows);
        reveal(diagonal_prefix);
        if count > 0 { partial_rows_empty(a, b, (count - 1) as nat); }
    }

    proof fn partial_rows_step(a: Seq<u8>, b: Seq<u8>, count: nat, rows: nat)
        requires rows > 0,
        ensures partial_rows(a, b, count, rows)
            == partial_rows(a, b, count, (rows - 1) as nat)
                + digit(a, rows - 1) * weighted_row(b, (rows - 1) as nat, count),
        decreases count,
    {
        reveal(partial_rows);
        reveal(weighted_row);
        if count > 0 {
            partial_rows_step(a, b, (count - 1) as nat, rows);
            reveal(diagonal_prefix);
            assert(partial_rows(a, b, count, rows)
                == partial_rows(a, b, count, (rows - 1) as nat)
                    + digit(a, rows - 1) * weighted_row(b, (rows - 1) as nat, count))
                by (nonlinear_arith)
                requires
                    partial_rows(a, b, (count - 1) as nat, rows)
                        == partial_rows(a, b, (count - 1) as nat, (rows - 1) as nat)
                            + digit(a, rows - 1) * weighted_row(b, (rows - 1) as nat, (count - 1) as nat),
                    partial_rows(a, b, count, rows)
                        == partial_rows(a, b, (count - 1) as nat, rows)
                            + diagonal_prefix(a, b, count - 1, rows) * power10((count - 1) as nat),
                    partial_rows(a, b, count, (rows - 1) as nat)
                        == partial_rows(a, b, (count - 1) as nat, (rows - 1) as nat)
                            + diagonal_prefix(a, b, count - 1, (rows - 1) as nat) * power10((count - 1) as nat),
                    diagonal_prefix(a, b, count - 1, rows)
                        == diagonal_prefix(a, b, count - 1, (rows - 1) as nat)
                            + digit(a, rows - 1) * digit(b, count - rows),
                    weighted_row(b, (rows - 1) as nat, count)
                        == weighted_row(b, (rows - 1) as nat, (count - 1) as nat)
                            + digit(b, count - rows) * power10((count - 1) as nat);
        }
    }

    proof fn all_rows_value(a: Seq<u8>, b: Seq<u8>, count: nat, rows: nat)
        requires count + 1 >= rows + b.len(),
        ensures partial_rows(a, b, count, rows) == low_value(a, rows) * value(b),
        decreases rows,
    {
        if rows == 0 {
            partial_rows_empty(a, b, count);
            reveal(low_value);
        } else {
            all_rows_value(a, b, count, (rows - 1) as nat);
            partial_rows_step(a, b, count, rows);
            weighted_row_shift(b, (rows - 1) as nat, count);
            if count >= rows {
                low_value_after(b, (count - (rows - 1)) as nat);
            } else {
                assert(b.len() == 0);
                residual_end(b);
            }
            reveal(low_value);
            assert(partial_rows(a, b, count, rows) == low_value(a, rows) * value(b))
                by (nonlinear_arith)
                requires
                    partial_rows(a, b, count, rows)
                        == partial_rows(a, b, count, (rows - 1) as nat)
                            + digit(a, rows - 1) * weighted_row(b, (rows - 1) as nat, count),
                    partial_rows(a, b, count, (rows - 1) as nat)
                        == low_value(a, (rows - 1) as nat) * value(b),
                    weighted_row(b, (rows - 1) as nat, count) == power10((rows - 1) as nat) * value(b),
                    low_value(a, rows) == low_value(a, (rows - 1) as nat)
                        + digit(a, rows - 1) * power10((rows - 1) as nat);
        }
    }

    pub(super) proof fn product_identity(a: Seq<u8>, b: Seq<u8>)
        requires positive(a), positive(b),
        ensures partial_product(a, b, (a.len() + b.len() - 1) as nat) == value(a) * value(b),
    {
        let count = (a.len() + b.len() - 1) as nat;
        partial_rows_full(a, b, count);
        all_rows_value(a, b, count, a.len());
        low_value_after(a, a.len());
    }
}
