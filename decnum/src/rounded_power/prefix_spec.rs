// SPDX-License-Identifier: Apache-2.0
use super::{decimal_digits, power10, residual_value};
use vstd::prelude::*;

verus! {
    pub(super) open spec fn digit(xs: Seq<u8>, i: int) -> int {
        if 0 <= i < xs.len() { xs[i] as int } else { 0 }
    }

    pub(super) open spec fn value(xs: Seq<u8>) -> int {
        residual_value(xs, 0)
    }

    pub(super) open spec fn positive(xs: Seq<u8>) -> bool {
        xs.len() > 0 && decimal_digits(xs) && xs.last() > 0
    }

    pub(super) open spec fn shorter(a: Seq<u8>, b: Seq<u8>) -> int {
        if a.len() < b.len() { a.len() as int } else { b.len() as int }
    }

    pub(super) open spec fn inputs(a: Seq<u8>, b: Seq<u8>, capacity: int) -> bool {
        positive(a) && positive(b) && capacity > 0
            && a.len() + b.len() <= usize::MAX
            && 90 * shorter(a, b) <= u64::MAX
    }

    pub(super) open spec fn diagonal_prefix(a: Seq<u8>, b: Seq<u8>, k: int, n: nat) -> int
        decreases n,
    {
        if n == 0 { 0 }
        else {
            diagonal_prefix(a, b, k, (n - 1) as nat)
                + digit(a, n - 1) * digit(b, k - (n - 1))
        }
    }

    pub(super) open spec fn diagonal(a: Seq<u8>, b: Seq<u8>, k: int) -> int {
        diagonal_prefix(a, b, k, a.len())
    }

    pub(super) open spec fn partial_product(a: Seq<u8>, b: Seq<u8>, n: nat) -> int
        decreases n,
    {
        if n == 0 { 0 }
        else {
            partial_product(a, b, (n - 1) as nat)
                + diagonal(a, b, n - 1) * power10((n - 1) as nat)
        }
    }

    pub(super) open spec fn cut(n: int, capacity: int) -> int {
        if n > capacity { n - capacity } else { 0 }
    }

    pub(super) open spec fn packed(ring: Seq<u8>, n: int, low: int, lost: bool) -> bool {
        0 < ring.len() && 0 <= n
            && 0 <= low < power10(n as nat)
            && (forall|i: int| cut(n, ring.len() as int) <= i < n
                ==> #[trigger] ring[i % ring.len() as int] as int
                    == (low / power10(i as nat)) % 10)
            && lost == (low % power10(cut(n, ring.len() as int) as nat) != 0)
    }

    pub(super) open spec fn retained(ring: Seq<u8>, n: int) -> int {
        let start = cut(n, ring.len() as int);
        value(Seq::new((n - start) as nat, |i: int| ring[(start + i) % ring.len() as int]))
    }

    pub(super) open spec fn correct(
        product: int, capacity: int, n: int, lost: bool, ring: Seq<u8>,
    ) -> bool {
        ring.len() == capacity
            && 0 < n
            && power10((n - 1) as nat) <= product < power10(n as nat)
            && (forall|i: int| cut(n, capacity) <= i < n
                ==> #[trigger] ring[i % capacity] as int == (product / power10(i as nat)) % 10)
            && retained(ring, n) == product / power10(cut(n, capacity) as nat)
            && lost == (product % power10(cut(n, capacity) as nat) != 0)
    }
}
