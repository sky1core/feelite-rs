// SPDX-License-Identifier: Apache-2.0
#[path = "support/rounded_slash.rs"]
mod rounded_slash;
use feelite::{EvaluationOutcome, Value};
use rounded_slash::compile_rounded as compile;

const M: &str = "99999999999999999999999999999999999999";
const T: &str = "0.00000000000000000000000000000000000001";

fn assert_number(source: &str, expected: &str) {
    let actual = compile(source).unwrap().evaluate_value().unwrap();
    let Value::Number(actual) = actual else {
        panic!("{source}: not a number: {actual:?}");
    };
    assert_eq!(actual.to_decimal_text().unwrap(), expected, "{source}");
}

#[test]
fn sum_can_intermediately_exceed_public_magnitude() {
    assert_number(&format!("sum([{M},{M}])/2"), M);
}

#[test]
fn product_can_intermediately_exceed_public_magnitude() {
    assert_number(&format!("product([{M},2])/2"), M);
}

#[test]
fn mean_can_intermediately_exceed_public_magnitude() {
    assert_number(&format!("mean([{M}*2,{M}*2])/2"), M);
}

#[test]
fn even_median_can_intermediately_exceed_public_magnitude() {
    assert_number(&format!("median([{M}*2,{M}*2])/2"), M);
}

// Only publication rejects a final nonzero magnitude below 10^-38.
#[test]
fn tiny_aggregate_results_reach_the_consumer_before_publication() {
    for expression in [format!("product([{T},0.1])"), format!("sum([{T}*0.1])")] {
        let source = format!("({expression})*100");
        let actual = compile(&source).unwrap().evaluate_value().unwrap();
        let text = actual.as_number().unwrap().to_decimal_text().unwrap();
        assert_eq!(
            text.trim_end_matches('0'),
            format!("0.{}1", "0".repeat(36)),
            "{source}"
        );
        let program = compile(&expression).unwrap();
        let outcome = program.evaluate().unwrap();
        let EvaluationOutcome::NullWithError(diagnostic) = outcome else {
            panic!("{expression}: expected exact range error, got {outcome:?}");
        };
        assert_eq!(diagnostic.code, "NUMBER_OVERFLOW", "{expression}");
        assert!(
            matches!(program.evaluate_value(), Err(feelite::ValueEvaluationError::Diagnostic(observed)) if observed == diagnostic)
        );
    }
}

// A final nonzero magnitude of at least 10^38 is a semantic NUMBER_OVERFLOW.
#[test]
fn terminal_aggregate_range_violation_is_still_rejected() {
    for (op, source) in [
        ("sum", format!("sum([{M},{M}])")),
        ("product", format!("product([{M},2])")),
        ("mean", format!("mean([{M}*2,{M}*2])")),
        ("median", format!("median([{M}*2,{M}*2])")),
    ] {
        let outcome = compile(&source).unwrap().evaluate().unwrap();
        let EvaluationOutcome::NullWithError(d) = outcome else {
            panic!("{source}: expected overflow, got {outcome:?}");
        };
        assert_eq!(d.code, "NUMBER_OVERFLOW", "{source}");
        assert_eq!(d.operation.as_ref(), op, "{source}");
        assert_eq!((d.span.start, d.span.end), (0, source.len()), "{source}");
    }
}

// Publication checks every contained numeric result at the public compound boundary.
#[test]
fn compound_publication_owns_the_terminal_range_diagnostic() {
    let source = format!("[sum([{M},{M}])]");
    let outcome = compile(&source).unwrap().evaluate().unwrap();
    let EvaluationOutcome::NullWithError(d) = outcome else {
        panic!("{source}: expected overflow, got {outcome:?}");
    };
    assert_eq!(d.code, "NUMBER_OVERFLOW");
    assert_eq!(d.operation.as_ref(), "[");
    assert_eq!((d.span.start, d.span.end), (0, source.len()));
}

// The value after scaling is representable, but the unconsumed 76-place product is not.
#[test]
fn stored_decimal_zero_padding_does_not_overflow_exact_aggregate() {
    let x = "(2/3)*(2/3)*(2/3)*(2/3)";
    let source = format!("div(product([{x},1.00]), ({x}))");
    assert_number(&source, "1");

    // The raw operand is valid internally but cannot be published or supplied
    // as a host value before the aggregate consumes it.
    let feelite::ValueEvaluationError::Diagnostic(raw) =
        compile(x).unwrap().evaluate_value().unwrap_err()
    else {
        panic!("expected a semantic error")
    };
    assert_eq!(raw.code, "NUMBER_OVERFLOW");
}

#[test]
fn extreme_tiny_products_and_singleton_mean_have_no_fabricated_zero_alignment() {
    let q = format!("0.{}1", "0".repeat(37));
    for expression in ["mean([tiny])", "(10*tiny)*0.1*0", "(tiny/0.1)*0.1*0"] {
        assert_number(&format!("{{q:{q},tiny:q*q,out:{expression}}}.out"), "0");
    }
    assert_number(
        "mean([1000000000000000000000000000000])",
        "1000000000000000000000000000000",
    );
}
