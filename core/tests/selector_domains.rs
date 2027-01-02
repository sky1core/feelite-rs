// SPDX-License-Identifier: Apache-2.0

use feelite::{Environment, EvaluationOutcome, Value};

#[test]
fn fractional_selectors_are_rejected() {
    let env = Environment::new(["i"]).unwrap();
    let input = env
        .prepare_input([("i", Value::new_number("1.25").unwrap())])
        .unwrap();

    // Numeric indexes and range endpoints must be integers.
    for expression in [
        "[1][i]",
        "sublist([1], i)",
        "substring(\"x\", i)",
        "for j in 1..i return j",
        "for j in i..1 return j",
    ] {
        let program = env.compile(expression).unwrap();
        let outcome = program.evaluate_prepared(&input).unwrap();
        assert!(
            matches!(
                &outcome,
                EvaluationOutcome::Invalid { error, .. } if error.code == "SUBSET_UNSUPPORTED"
            ),
            "{expression}: {outcome:?}"
        );
    }
}

#[test]
fn range_keeps_exact_integers_within_the_magnitude_domain() {
    let env = Environment::new(["lo", "hi"]).unwrap();
    let program = env.compile("for j in lo..hi return j").unwrap();
    let limit = 10i128.pow(18);
    let prior_limit = 10i128.pow(38);
    for (lo, hi) in [
        (limit - 1, limit),
        (-limit, -limit + 1),
        (prior_limit - 3, prior_limit - 1),
        (-prior_limit + 1, -prior_limit + 3),
    ] {
        let input = env
            .prepare_input([
                ("lo", Value::new_number(&lo.to_string()).unwrap()),
                ("hi", Value::new_number(&hi.to_string()).unwrap()),
            ])
            .unwrap();
        assert!(
            matches!(program.evaluate_prepared(&input),Ok(EvaluationOutcome::Invalid{error,..}) if error.code=="SUBSET_UNSUPPORTED")
        );
    }
    for (lo, hi) in [(limit - 3, limit - 1), (-limit + 1, -limit + 3)] {
        let input = env
            .prepare_input([
                ("lo", Value::new_number(&lo.to_string()).unwrap()),
                ("hi", Value::new_number(&hi.to_string()).unwrap()),
            ])
            .unwrap();
        let values = program.evaluate_prepared_value(&input).unwrap();
        let json = values.to_json(usize::MAX).unwrap();
        assert_eq!(json, format!("[{lo},{},{hi}]", lo + 1).as_bytes());
    }
}

#[test]
fn fractional_integer_arguments_keep_domain_errors() {
    let env = Environment::new(["i"]).unwrap();
    let input = env
        .prepare_input([("i", Value::new_number("1.25").unwrap())])
        .unwrap();
    // Decimal scale, parity arguments and power exponents must be integers.
    for (expression, expected) in [
        ("decimal(1, i)", "SUBSET_UNSUPPORTED"),
        ("odd(i)", "INVALID_ARGUMENT"),
        ("2 ** i", "INVALID_ARGUMENT"),
    ] {
        let program = env.compile(expression).unwrap();
        let outcome = program.evaluate_prepared(&input).unwrap();
        let code = match &outcome {
            EvaluationOutcome::Invalid { error, .. } | EvaluationOutcome::NullWithError(error) => {
                error.code.as_ref()
            }
            _ => panic!("{expression}: expected semantic rejection, got {outcome:?}"),
        };
        assert_eq!(code, expected, "{expression}");
    }
}
