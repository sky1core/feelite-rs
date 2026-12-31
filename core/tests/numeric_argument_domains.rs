// SPDX-License-Identifier: Apache-2.0
use feelite::{EvaluationOutcome, compile};

// An integer outside the exponent domain is rejected even if its low bits are zero.
#[test]
fn power_rejects_integer_exponents_that_do_not_fit_the_index_projection() {
    for source in [
        "2 ** 18446744073709551616",
        "2 ** ((10000000000000000000000000000000000001 * 10000000000000000000000000000000000003) * 10)",
    ] {
        let result = compile(source).unwrap().evaluate().unwrap();
        assert!(
            matches!(result, EvaluationOutcome::NullWithError(ref d)
                if d.code == "INVALID_ARGUMENT" && d.operation.as_ref() == "**"),
            "{source}: {result:?}"
        );
    }
}

// Range endpoints must have absolute value strictly below 10^38.
// 18446744073709551616² = 2^128; dropping its high word would give zero.
#[test]
fn range_rejects_exact_large_endpoints_before_iteration() {
    let source =
        "{x:18446744073709551616 * 18446744073709551616, y:count(for i in x..x return 0)}.y";
    let result = compile(source).unwrap().evaluate().unwrap();
    assert!(
        matches!(result, EvaluationOutcome::Invalid { ref error, .. }
            if error.code == "SUBSET_UNSUPPORTED" && error.operation.as_ref() == "for"),
        "{source}: {result:?}"
    );
}

// Numerical limits and results follow logical values regardless of stored
// padding. A successful evaluation has the independent half-even result
// 600 / 2 = 300 or 8000 / 2 = 4000 at the default quantum;
// the tiny positive term cannot change that rounded result.
#[test]
fn wide_mean_treats_exactly_equal_spellings_alike() {
    use feelite::{Environment, RuntimeFailure, Value};
    for (places, left, right, expected) in [
        (76usize, "600", "600.0", b"300".as_slice()),
        (75usize, "8000", "8000.0", b"4000".as_slice()),
    ] {
        let q = format!("0.{}1", "0".repeat(37));
        let unit = format!("0.{}1", "0".repeat(places - 39));
        let source = format!("mean([{q}*{unit},sample])");
        let environment = Environment::new(["sample"]).unwrap();
        let program = environment.compile(&source).unwrap();
        let evaluate = |spelling: &str| {
            let input = environment
                .prepare_input([("sample", Value::new_number(spelling).unwrap())])
                .unwrap();
            match program.evaluate_prepared(&input) {
                Ok(EvaluationOutcome::Value(value)) => {
                    assert_eq!(value.to_json(usize::MAX).unwrap(), expected, "{source}");
                    true
                }
                Err(RuntimeFailure::Diagnostic(d)) if d.code == "RESOURCE_LIMIT" => false,
                other => panic!("{source}: {other:?}"),
            }
        };
        // No fixed throughput requirement: both may succeed or both
        // may be refused. The representation alone must not decide.
        assert_eq!(
            evaluate(left),
            evaluate(right),
            "{places}: {left} vs {right}"
        );
    }
}
