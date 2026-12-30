// SPDX-License-Identifier: Apache-2.0

use super::*;
use crate::{payload::read_uint256, test_support::decimal_limbs};
use FixedExactOperation::Add;

type Decimal<'a> = (&'a str, i64);

fn coefficient(text: &str) -> (Vec<u64>, bool) {
    match text.strip_prefix('-') {
        Some(magnitude) => (decimal_limbs(magnitude), true),
        None => (decimal_limbs(text), false),
    }
}

fn evaluate(
    operation: FixedExactOperation,
    a: Decimal<'_>,
    b: Decimal<'_>,
) -> Result<ExactDecimal, FixedExactError> {
    let (aw, an) = coefficient(a.0);
    let (bw, bn) = coefficient(b.0);
    exact_arithmetic(
        operation,
        ExactDecimalRef::from_wide(&read_uint256(&aw).0, a.1, an),
        ExactDecimalRef::from_wide(&read_uint256(&bw).0, b.1, bn),
    )
}

fn check(operation: FixedExactOperation, a: Decimal<'_>, b: Decimal<'_>, expected: Decimal<'_>) {
    let result = evaluate(operation, a, b).unwrap();
    let (words, negative) = coefficient(expected.0);
    assert_eq!(matches!(result, ExactDecimal::Wide(_)), words.len() > 2);
    let actual = result.into_fixed();
    let mut expected_words = [0; 4];
    expected_words[..words.len()].copy_from_slice(&words);
    assert_eq!(
        (actual.coefficient.0, actual.exponent, actual.negative),
        (expected_words, expected.1, negative),
        "{operation:?} {a:?} {b:?}",
    );
}

#[test]
fn exact_arithmetic_width_boundaries_have_exact_results() {
    let rows = [
        (
            Add,
            ("9223372036854775807", 0),
            ("9223372036854775807", 0),
            ("18446744073709551614", 0),
        ),
        (
            Add,
            ("18446744073709551615", 0),
            ("18446744073709551615", 0),
            ("3689348814741910323", 1),
        ),
        (
            Add,
            ("170141183460469231731687303715884105727", 0),
            ("170141183460469231731687303715884105727", 0),
            ("340282366920938463463374607431768211454", 0),
        ),
        (
            Add,
            ("340282366920938463463374607431768211455", 0),
            ("1", 0),
            ("340282366920938463463374607431768211456", 0),
        ),
        (
            Subtract,
            ("18446744073709551614", 0),
            ("18446744073709551613", 0),
            ("1", 0),
        ),
        (
            Subtract,
            ("18446744073709551616", 0),
            ("18446744073709551615", 0),
            ("1", 0),
        ),
        (
            Subtract,
            ("340282366920938463463374607431768211455", 0),
            ("1", 0),
            ("340282366920938463463374607431768211454", 0),
        ),
        (
            Subtract,
            ("340282366920938463463374607431768211456", 0),
            ("340282366920938463463374607431768211455", 0),
            ("1", 0),
        ),
        (
            Multiply,
            ("4294967295", 0),
            ("4294967295", 0),
            ("18446744065119617025", 0),
        ),
        (
            Multiply,
            ("4294967295", 0),
            ("8589934591", 0),
            ("36893488134534201345", 0),
        ),
        (
            Multiply,
            ("18446744073709551615", 0),
            ("18446744073709551615", 0),
            ("340282366920938463426481119284349108225", 0),
        ),
        (
            Multiply,
            ("18446744073709551615", 0),
            ("18446744073709551617", 0),
            ("340282366920938463463374607431768211455", 0),
        ),
        (
            Multiply,
            ("18446744073709551615", 0),
            ("18446744073709551618", 0),
            ("34028236692093846348182135150547776307", 1),
        ),
    ];
    for (op, a, b, expected) in rows {
        check(op, a, b, expected);
    }

    for (bits, width) in [
        (64, Width::Word),
        (65, Width::DoubleWord),
        (128, Width::DoubleWord),
        (129, Width::EightWords),
    ] {
        assert_eq!(sum_width(bits - 1, 1, 0, LimbOp::Add), width);
        assert_eq!(sum_width(bits, 1, 0, LimbOp::Subtract), width);
        let a = [4_294_967_295, 0];
        let mut b = [0; 4];
        b[(bits as usize - 33) / 64] = 1 << ((bits - 33) % 64);
        assert_eq!(
            product_width(
                ExactDecimalRef::from_narrow(&a, 0, false),
                ExactDecimalRef::from_wide(&b, 0, false),
            ),
            width
        );
    }
    assert_eq!(sum_width(1, 1, 19, LimbOp::Add), Width::DoubleWord);
    assert_eq!(sum_width(1, 1, 38, LimbOp::Add), Width::EightWords);
    assert_eq!(sum_width(1, 1, 38, LimbOp::Subtract), Width::DoubleWord);
}

#[test]
fn exact_arithmetic_preserves_alignment_sign_and_exponent_edges() {
    let rows = [
        (Add, ("12", 0), ("8", 0), ("2", 1)),
        (Add, ("-12", 0), ("-8", 0), ("-2", 1)),
        (Add, ("12", 1), ("-2", 0), ("118", 0)),
        (Add, ("-12", 1), ("2", 0), ("-118", 0)),
        (Subtract, ("12", 1), ("-2", 0), ("122", 0)),
        (Subtract, ("-12", 1), ("-2", 0), ("-118", 0)),
        (Subtract, ("1", 19), ("1", 0), ("9999999999999999999", 0)),
        (
            Add,
            ("1", 38),
            ("1", 0),
            ("100000000000000000000000000000000000001", 0),
        ),
        (
            Add,
            ("1", 39),
            ("1", 0),
            ("1000000000000000000000000000000000000001", 0),
        ),
        (Subtract, ("1", 39), ("1", 39), ("0", 0)),
        (
            Subtract,
            ("1", 78),
            (
                "100000000000000000000000000000000000000000000000000000000000000000000000000000",
                0,
            ),
            ("9", 77),
        ),
        (Add, ("1200", -2), ("-0", i64::MIN), ("12", 0)),
        (Subtract, ("-0", i64::MAX), ("1200", -2), ("-12", 0)),
        (Add, ("-0", i64::MIN), ("-0", i64::MAX), ("0", 0)),
        (Multiply, ("0", i64::MIN), ("-5", i64::MAX), ("0", 0)),
        (Multiply, ("-4", 0), ("25", 0), ("-1", 2)),
        (
            Multiply,
            ("1", i64::from(i32::MAX)),
            ("1", 1),
            ("1", i64::from(i32::MAX) + 1),
        ),
        (
            Multiply,
            ("1", i64::from(i32::MIN)),
            ("1", -1),
            ("1", i64::from(i32::MIN) - 1),
        ),
        (Multiply, ("2", i64::MIN), ("5", -1), ("1", i64::MIN)),
        (Multiply, ("1", i64::MAX), ("1", 1), ("10", i64::MAX)),
        (
            Multiply,
            ("1", i64::MAX),
            ("1", 19),
            ("10000000000000000000", i64::MAX),
        ),
        (
            Multiply,
            ("1", i64::MAX),
            ("1", 38),
            ("100000000000000000000000000000000000000", i64::MAX),
        ),
        (
            Multiply,
            ("1", i64::MAX),
            ("1", 39),
            ("1000000000000000000000000000000000000000", i64::MAX),
        ),
        (
            Add,
            ("10", i64::MAX - 1),
            ("20", i64::MAX - 1),
            ("3", i64::MAX),
        ),
        (Add, ("10", i64::MAX), ("20", i64::MAX), ("30", i64::MAX)),
    ];
    for (op, a, b, expected) in rows {
        check(op, a, b, expected);
    }

    for (op, a, b) in [
        (Add, ("1", i64::MAX), ("1", i64::MIN)),
        (Subtract, ("1", i64::MIN), ("1", i64::MAX)),
        (Multiply, ("1", i64::MIN), ("1", -1)),
        (Multiply, ("1", i64::MAX), ("1", 78)),
        (Multiply, ("1", i64::MAX), ("1", i64::MAX)),
    ] {
        assert!(matches!(evaluate(op, a, b), Err(Unrepresentable)));
    }
}

#[test]
fn exact_arithmetic_results_support_each_stored_digit_bound() {
    use crate::decimal_limb::digits_u128;

    let rows = [
        (Add, ("1", 37), ("1", -38), (75, -38), true),
        (Add, ("1", 0), ("1", -75), (75, -75), true),
        (Add, ("1", 0), ("1", -76), (76, -76), false),
        (Subtract, ("1", 76), ("1", 0), (76, 0), true),
        (Multiply, ("1", 75), ("1", 0), (0, 75), true),
        (Multiply, ("1", 76), ("1", 0), (0, 76), false),
        (Multiply, ("1", -76), ("1", 0), (0, -76), true),
        (Multiply, ("1", -77), ("1", 0), (0, -77), false),
    ];
    for (op, a, b, (places, exponent), stored) in rows {
        let expected = match op {
            Add => format!("1{}1", "0".repeat(places - 1)),
            Subtract => "9".repeat(places),
            Multiply => "1".to_owned(),
        };
        check(op, a, b, (&expected, exponent));
        let (digits, exponent) = match evaluate(op, a, b).unwrap() {
            ExactDecimal::Narrow(n) => (digits_u128(n.coefficient), n.exponent),
            ExactDecimal::Wide(w) => (w.coefficient.digits(), w.exponent),
        };
        assert_eq!(digits, expected.len() as i64);
        assert_eq!(
            digits <= 76 && digits + exponent <= 76 && exponent >= -76,
            stored
        );
    }
}

#[test]
fn scalar_product_width_is_independent_of_upper_exponent_padding() {
    let a = FixedExactDecimal::from_u64(9);
    let b = FixedExactDecimal::from_parts(Uint256([1, 0, 0, 0]), i64::MAX, true);
    for (places, expected) in [(18, true), (19, true), (38, false)] {
        let a = FixedExactDecimal::from_parts(a.coefficient, places, false);
        let result = exact_arithmetic(Multiply, a.as_operand(), b.as_operand()).unwrap();
        assert_eq!(matches!(result, ExactDecimal::Narrow(_)), expected);
        let stored = result.into_fixed();
        let digits = format!("9{}", "0".repeat(places as usize));
        assert_eq!(
            stored.coefficient.0,
            read_uint256(&crate::test_support::decimal_limbs(&digits)).0
        );
        assert_eq!((stored.exponent, stored.negative), (i64::MAX, true));
    }
}

#[test]
fn exhaustive_median_split_inputs() {
    use crate::fixed_exact::{median_positions, sum::Alignment};

    let mut cases = 0;
    for (word, width) in [
        (0, Width::Word),
        (1, Width::DoubleWord),
        (2, Width::EightWords),
    ] {
        for cohort in [false, true] {
            for n in 1usize..=8 {
                let independent = n.min(3);
                for code in 0..3usize.pow(independent as u32) {
                    let mut words = [[0; 4]; 8];
                    let mut exponents = [0; 8];
                    let mut labels = [0; 8];
                    for i in 0..n {
                        let choice = code / 3usize.pow((i % independent) as u32) % 3;
                        let (factor, exponent, label) = if cohort {
                            [(10, -1, 1), (1, 0, 1), (2, 0, 2)][choice]
                        } else {
                            [(1, 0, -1), (0, 0, 0), (1, 0, 1)][choice]
                        };
                        words[i][word] = factor;
                        exponents[i] = exponent;
                        labels[i] = label;
                    }
                    if word != 0 && labels[..n].iter().all(|&label| label == 0) {
                        continue;
                    }
                    let operands = (0..n).map(|i| {
                        ExactDecimalRef::from_wide(&words[i], exponents[i], labels[i] < 0)
                    });
                    assert_eq!(Alignment::inspect(operands.clone()).width(0), width);
                    let result = median_positions(operands, n);
                    let mut expected: Vec<_> = (0..n).map(|i| (labels[i], i)).collect();
                    expected.sort_unstable();
                    assert_eq!(result.higher, expected[n / 2].1);
                    assert_eq!(
                        result.lower,
                        n.is_multiple_of(2).then(|| expected[n / 2 - 1].1)
                    );
                    cases += 1;
                }
            }
        }
    }
    assert_eq!(cases, 1028);
}
