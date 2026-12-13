// SPDX-License-Identifier: Apache-2.0

use feelite::{Environment, EvaluationOutcome, Value};

fn split_at_scale_38(text: &str) -> (u128, u128) {
    let (whole, fraction) = text.split_once('.').unwrap_or((text, ""));
    assert!(fraction.len() <= 38);
    (
        whole.parse().unwrap(),
        fraction.parse::<u128>().unwrap_or(0) * 10u128.pow((38 - fraction.len()) as u32),
    )
}

#[test]
fn inexact_roots_publish_a_representable_two_ulp_neighbor() {
    let env = Environment::from_declarations_with_automatic_rounding_scale([], 38).unwrap();
    // Independent integer square-root floors of exact radicands at scale 38.
    for (source, whole, floor) in [
        ("sqrt(10)", 3, 16227766016837933199889354443271853371),
        ("sqrt(1.5)", 1, 22474487139158904909864203735294569598),
        (
            "stddev([1.00000,-0.5,1.5])",
            1,
            4083299973306636764114885348996574351,
        ),
        (
            "stddev([0.99999999999999999999999999999999999999,-0.5,-2.5])",
            1,
            75594229214212314140023411031661124611,
        ),
        (
            "stddev([-0.5,-99.99,1.00000])",
            57,
            87845050909132046693856485930594572800,
        ),
        (
            "stddev([0.1,0,-2.5,10,-2.5])",
            5,
            17947873825156270425612047428269099941,
        ),
    ] {
        let result = env.compile(source).unwrap().evaluate().unwrap();
        let EvaluationOutcome::Value(Value::Number(number)) = result else {
            panic!("{source}: {result:?}");
        };
        let (integer, fraction) = split_at_scale_38(&number.to_decimal_text(78).unwrap());
        // An inexact root is strictly between floor and floor+1. This
        // is the entire admissible 2-ULP grid range, not a pinned value.
        assert_eq!(integer, whole, "{source}");
        assert!((floor - 1..=floor + 2).contains(&fraction), "{source}");
    }
}

// An exact root uses half-even rounding. Publication rejects 39 significant digits.
#[test]
fn exact_roots_are_not_substituted_with_a_smaller_neighbor() {
    let env = Environment::from_declarations_with_automatic_rounding_scale([], 38).unwrap();
    let tiny = "0.00000000000000000000000000000000000001";
    for source in [
        format!("{{d:1+{tiny},result:sqrt(d*d)}}.result"),
        format!("{{d:1+{tiny},result:stddev([-d,0,d])}}.result"),
        // Exact off-grid root rounds to 1 + 10^-38, which still requires
        // 39 significant digits. It must not be changed to the nearby 1.
        format!("{{d:1+{tiny}+{tiny}*0.2,result:stddev([-d,0,d])}}.result"),
    ] {
        assert!(
            matches!(
                env.compile(&source).unwrap().evaluate(),
                Ok(EvaluationOutcome::NullWithError(d)) if d.code == "NUMBER_OVERFLOW"
            ),
            "{source}"
        );
    }
}

// GENERAL: an independent integer-grid check finds no 256-bit candidate for d=15, but an
// admissible normalized tick for d=17.
#[test]
fn a_general_root_can_keep_a_storable_nonpublic_intermediate() {
    let env = Environment::from_declarations_with_automatic_rounding_scale([], 38).unwrap();
    let max = "99999999999999999999999999999999999999";
    for (d, fits) in [(15, false), (17, true)] {
        let source = format!("{{m:{max},result:sqrt((10*m*m+{d})*100)*0}}.result");
        let result = env.compile(&source).unwrap().evaluate().unwrap();
        if fits {
            assert!(
                matches!(result, EvaluationOutcome::Value(Value::Number(number)) if number.to_decimal_text(78).unwrap() == "0")
            );
        } else {
            assert!(
                matches!(result, EvaluationOutcome::NullWithError(d) if d.code == "NUMBER_OVERFLOW")
            );
        }
    }
}

#[test]
fn inexact_standard_deviation_can_use_the_maximum_fixed_coefficient() {
    let env = Environment::from_declarations_with_automatic_rounding_scale([], 0).unwrap();
    // Let B=2^256. hi=B+4 is stored by its trailing zero; lo=B-k
    // fits four limbs. The exact variance of [-lo,0,hi] is
    // ((lo+hi)/2)^2 + (hi-lo)^2/12. Thus at k=3 the floor is B,
    // and at k=5 it is B−1 but half-even prefers B.
    // The fitting GENERAL ticks are B−1 for k=3 and B−2..B−1
    // for k=5; the test admits the whole certified fitting set.
    for (k, lower_gap) in [(3, 1), (5, 2)] {
        let source = format!(
            "{{p:2**126,t:p*p*8,hi:(t+2)*2,lo:t+(t-{k}),v:stddev([-lo,0,hi]),result:v>=t+(t-{lower_gap}) and v<=t+(t-1)}}.result"
        );
        assert!(
            matches!(
                env.compile(&source).unwrap().evaluate(),
                Ok(EvaluationOutcome::Value(Value::Boolean(true))),
            ),
            "{source}",
        );
    }
}
