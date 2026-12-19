// SPDX-License-Identifier: Apache-2.0

use crate::payload::integer_words;
use crate::radix_carry::LimbOp;

use core::cmp::Ordering;

#[derive(Clone, Copy)]
pub struct SignedWords<'a> {
    pub words: &'a [u64],
    pub negative: bool,
}

// Shift by powers of ten in native radix chunks; the caller owns output size.

/// Output has room for the input and one additional limb per 19 decimal places.
pub fn scale_into(words: &[u64], shift: u64, output: &mut [u64]) -> usize {
    let used = integer_words(words);
    output[..used].copy_from_slice(&words[..used]);
    if used == 0 {
        return 0;
    }
    let (used, carry) = crate::decimal_limb::scale_words(output, used, shift);
    assert_eq!(carry, 0);
    used
}

// Both signed inputs are normalized (zero is the empty prefix).
pub fn add_into(a: SignedWords<'_>, b: SignedWords<'_>, output: &mut [u64]) -> (usize, bool) {
    let (order, op) = signed_order(a, b);
    let (a, b) = if matches!(order, Ordering::Less) {
        (b, a)
    } else {
        (a, b)
    };
    let used = combine_ordered(a.words, b.words, op, output);
    (used, used != 0 && a.negative)
}

#[inline]
fn signed_order(a: SignedWords<'_>, b: SignedWords<'_>) -> (Ordering, LimbOp) {
    let op = if a.negative == b.negative {
        LimbOp::Add
    } else {
        LimbOp::Subtract
    };
    let order = a.words.len().cmp(&b.words.len());
    let order = if matches!(op, LimbOp::Subtract) && order == Ordering::Equal {
        crate::payload::compare_equal_width(a.words, b.words)
    } else {
        order
    };
    (order, op)
}

#[inline]
pub(super) fn add_to(a: &mut Vec<u64>, negative: bool, b: SignedWords<'_>) -> bool {
    let (order, op) = signed_order(SignedWords { words: a, negative }, b);
    let reversed = order == Ordering::Less;
    let width = a.len().max(b.words.len());
    a.resize(width, 0);
    let words = a.iter_mut().enumerate().map(|(i, target)| {
        let (x, y) = (*target, b.words.get(i).copied().unwrap_or(0));
        let (x, y) = if reversed && matches!(op, LimbOp::Subtract) {
            (y, x)
        } else {
            (x, y)
        };
        (x, y, target)
    });
    let carry = combine(words, op);
    if carry {
        debug_assert!(matches!(op, LimbOp::Add));
    }
    if carry && matches!(op, LimbOp::Add) {
        a.push(1);
    } else {
        a.truncate(integer_words(a));
    }
    !a.is_empty() && if reversed { b.negative } else { negative }
}

/// Add normalized magnitudes into a buffer one limb longer than the longer input.
pub fn add_magnitudes(a: &[u64], b: &[u64], output: &mut [u64]) -> usize {
    let (longer, shorter) = if a.len() < b.len() { (b, a) } else { (a, b) };
    combine_ordered(longer, shorter, LimbOp::Add, output)
}

fn combine_ordered(a: &[u64], b: &[u64], op: LimbOp, output: &mut [u64]) -> usize {
    let width = a.len();
    let words = a
        .iter()
        .zip(&mut output[..width])
        .enumerate()
        .map(|(i, (&x, target))| (x, b.get(i).copied().unwrap_or(0), target));
    let carry = combine(words, op);
    if carry {
        debug_assert!(matches!(op, LimbOp::Add));
    }

    if matches!(op, LimbOp::Add) && carry {
        output[width] = 1;

        width + 1
    } else {
        integer_words(&output[..width])
    }
}

fn combine<'a>(words: impl Iterator<Item = (u64, u64, &'a mut u64)>, op: LimbOp) -> bool {
    let mut carry = false;
    for (x, y, target) in words {
        (*target, carry) = crate::radix_carry::combine_word(x, y, carry, op);
    }
    carry
}

/// For nonempty inputs the output length covers both operand lengths.
pub fn multiply_into(a: &[u64], b: &[u64], output: &mut [u64]) -> usize {
    if a.is_empty() || b.is_empty() {
        return 0;
    }
    let width = a.len() + b.len();

    let output = &mut output[..width];
    output.fill(0);
    crate::fixed_exact::mul_active(b, a, output);
    integer_words(output)
}

/// Subtract normalized magnitudes with a >= b into a buffer covering a.
pub fn subtract_ordered_magnitudes(a: &[u64], b: &[u64], output: &mut [u64]) -> usize {
    combine_ordered(a, b, LimbOp::Subtract, output)
}

#[cfg(kani)]
mod add_to_checks;
