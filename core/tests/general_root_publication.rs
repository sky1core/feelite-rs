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
fn inexact_roots_are_a_publishable_two_ulp_neighbor_or_overflow() {
    let env = Environment::from_declarations_with_automatic_rounding_scale([], 38).unwrap();
    // Independent integer square-root floors of exact radicands at scale 38.
    for (source, whole, floor) in [
        ("sqrt(10)", 3, 16227766016837933199889354443271853371),
        ("sqrt(1.5)", 1, 22474487139158904909864203735294569598),
        ("sqrt(23)", 4, 79583152331271954159743806416269391999),
        ("sqrt(52)", 7, 21110255092797858623844253494099189250),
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
        // The stored root is publishable without its whole part.
        let rest = env.compile(&format!("({source})-{whole}")).unwrap();
        let rest = rest.evaluate_value().unwrap();
        let rest = rest.as_number().unwrap().to_decimal_text().unwrap();
        let (integer, stored) = split_at_scale_38(&rest);
        assert_eq!(integer, 0, "{source}");
        // An inexact root is strictly between floor and floor+1, so the
        // admissible grid range is floor-1..=floor+2.
        assert!((floor - 1..=floor + 2).contains(&stored), "{source}");
        let past_38_digits = 10u128.pow(whole.to_string().len() as u32);
        let publishable = stored % past_38_digits == 0;
        match env.compile(source).unwrap().evaluate().unwrap() {
            EvaluationOutcome::Value(Value::Number(number)) => {
                assert!(publishable, "{source}: more than 38 significant digits");
                let text = number.to_decimal_text().unwrap();
                assert_eq!(split_at_scale_38(&text), (whole, stored), "{source}");
            }
            EvaluationOutcome::NullWithError(d) => {
                assert_eq!(d.code, "NUMBER_OVERFLOW", "{source}");
                assert!(!publishable, "{source}: publication refused {stored}");
            }
            other => panic!("{source}: {other:?}"),
        }
    }
}

// An exact root uses half-even rounding. Publication rejects 39 significant digits.
#[test]
fn exact_roots_are_not_substituted_with_a_smaller_neighbor() {
    let env = Environment::from_declarations_with_automatic_rounding_scale([], 38).unwrap();
    let tiny = "0.00000000000000000000000000000000000001";
    for (source, operation) in [
        (format!("{{d:1+{tiny},result:sqrt(d*d)}}.result"), "*"),
        (format!("stddev([-(1+{tiny}),0,1+{tiny}])"), "stddev"),
        (
            format!("stddev([-(1+{tiny}*1.2),0,1+{tiny}*1.2])"),
            "stddev",
        ),
    ] {
        assert!(
            matches!(
                env.compile(&source).unwrap().evaluate(),
                Ok(EvaluationOutcome::NullWithError(d)) if d.code == "NUMBER_OVERFLOW" && d.operation.as_ref() == operation
            ),
            "{source}"
        );
    }
}

#[test]
fn a_general_root_can_keep_a_storable_nonpublic_intermediate() {
    let env = Environment::from_declarations_with_automatic_rounding_scale([], 38).unwrap();
    let max = "99999999999999999999999999999999999999";
    for d in [15, 17] {
        let source = format!("{{m:{max},result:sqrt((10*m*m+{d})*100)*0}}.result");
        assert!(
            matches!(
                env.compile(&source).unwrap().evaluate(),
                Ok(EvaluationOutcome::NullWithError(d))
                    if d.code == "NUMBER_OVERFLOW" && d.operation.as_ref() == "*"
            ),
            "{source}"
        );
    }
    for scale in [19, 38] {
        let env = Environment::from_declarations_with_automatic_rounding_scale([], scale).unwrap();
        let source = "sqrt(2*10**37*10**37)*0";
        assert_eq!(
            env.compile(source)
                .unwrap()
                .evaluate_value()
                .unwrap()
                .to_json(usize::MAX)
                .unwrap(),
            b"0"
        );
    }
}

#[test]
fn inexact_standard_deviation_respects_the_largest_stored_integer() {
    let env = Environment::from_declarations_with_automatic_rounding_scale([], 0).unwrap();
    let max = "99999999999999999999999999999999999999";
    for (k, lower_gap, upper_gap) in [(3, 3, 0), (5, 4, 1)] {
        let source = format!(
            "{{p:{max},hi:p*(p+2),lo:hi-{k},v:stddev([-lo,0,hi]),result:v>=hi-{lower_gap} and v<=hi-{upper_gap}}}.result"
        );
        assert!(
            matches!(
                env.compile(&source).unwrap().evaluate(),
                Ok(EvaluationOutcome::Value(Value::Boolean(true))),
            ),
            "{source}",
        );
    }
    let source = format!("{{p:{max},hi:p*(p+2),v:stddev([-hi,hi])*0}}.v");
    assert!(matches!(
        env.compile(&source).unwrap().evaluate(),
        Ok(EvaluationOutcome::NullWithError(d))
            if d.code == "NUMBER_OVERFLOW" && d.operation.as_ref()=="stddev"
    ));
}
