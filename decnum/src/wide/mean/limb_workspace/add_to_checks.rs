// SPDX-License-Identifier: Apache-2.0

use super::{SignedWords, add_to};

// Two's-complement residue of a signed magnitude modulo 2^384. The outputs
// checked here have at most five words, so equal residues mean equal integers.
fn residue(words: &[u64], negative: bool) -> [u64; 6] {
    let mut out = [0; 6];
    let mut carry = u128::from(negative);
    for (i, digit) in out.iter_mut().enumerate() {
        let word = if i < words.len() { words[i] } else { 0 };
        let x = if negative { !word } else { word };
        let sum = u128::from(x) + carry;
        *digit = sum as u64;
        carry = sum >> 64;
    }
    out
}

fn check<const AN: usize, const BN: usize>() -> (bool, usize) {
    let a: [u64; AN] = kani::any();
    let b: [u64; BN] = kani::any();
    if AN != 0 {
        kani::assume(a[AN - 1] != 0);
    }
    if BN != 0 {
        kani::assume(b[BN - 1] != 0);
    }
    let minus_a: bool = kani::any();
    let minus_b: bool = kani::any();
    let lhs = residue(&a, minus_a);
    let rhs = residue(&b, minus_b);
    let mut expected = [0; 6];
    let mut carry = 0u128;
    for i in 0..6 {
        let sum = u128::from(lhs[i]) + u128::from(rhs[i]) + carry;
        expected[i] = sum as u64;
        carry = sum >> 64;
    }

    let mut output = a.to_vec();
    let sign = add_to(
        &mut output,
        minus_a,
        SignedWords {
            words: &b,
            negative: minus_b,
        },
    );
    assert!(output.len() <= AN.max(BN) + 1);
    assert!(!output.is_empty() || !sign);
    assert!(output.last().is_none_or(|word| *word != 0));
    let observed = residue(&output, sign);
    for i in 0..6 {
        assert_eq!(observed[i], expected[i]);
    }
    kani::cover!(true);
    (sign, output.len())
}

macro_rules! case {
    (@negative $outcome:ident, $an:literal, $bn:literal) => {
        kani::cover!($outcome.0 && $outcome.1 != 0);
    };
    (@carry $outcome:ident, $an:literal, $bn:literal) => {
        kani::cover!($outcome.1 == usize::max($an, $bn) + 1);
    };
    ($name:ident, $an:literal, $bn:literal $(, $cover:ident)*) => {
        #[kani::proof]
        #[kani::solver(kissat)]
        #[kani::unwind(10)]
        fn $name() {
            let _outcome = check::<$an, $bn>();
            $(case!(@$cover _outcome, $an, $bn);)*
        }
    };
}
case!(add_to_lengths_0_0, 0, 0);
case!(add_to_lengths_0_1, 0, 1, negative);
case!(add_to_lengths_0_2, 0, 2, negative);
case!(add_to_lengths_0_3, 0, 3, negative);
case!(add_to_lengths_0_4, 0, 4, negative);
case!(add_to_lengths_1_0, 1, 0, negative);
case!(add_to_lengths_1_1, 1, 1, negative, carry);
case!(add_to_lengths_1_2, 1, 2, negative, carry);
case!(add_to_lengths_1_3, 1, 3, negative, carry);
case!(add_to_lengths_1_4, 1, 4, negative, carry);
case!(add_to_lengths_2_0, 2, 0, negative);
case!(add_to_lengths_2_1, 2, 1, negative, carry);
case!(add_to_lengths_2_2, 2, 2, negative, carry);
case!(add_to_lengths_2_3, 2, 3, negative, carry);
case!(add_to_lengths_2_4, 2, 4, negative, carry);
case!(add_to_lengths_3_0, 3, 0, negative);
case!(add_to_lengths_3_1, 3, 1, negative, carry);
case!(add_to_lengths_3_2, 3, 2, negative, carry);
case!(add_to_lengths_3_3, 3, 3, negative, carry);
case!(add_to_lengths_3_4, 3, 4, negative, carry);
case!(add_to_lengths_4_0, 4, 0, negative);
case!(add_to_lengths_4_1, 4, 1, negative, carry);
case!(add_to_lengths_4_2, 4, 2, negative, carry);
case!(add_to_lengths_4_3, 4, 3, negative, carry);
case!(add_to_lengths_4_4, 4, 4, negative, carry);
