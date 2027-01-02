// SPDX-License-Identifier: Apache-2.0
#[path = "../../decnum/src/test_support/general_decimal.rs"]
mod general_decimal;

use feelite::{Diagnostic, DivisionMode, Environment, EvaluationOutcome, Program};

const EXTREMA: &str = "{q:0.00000000000000000000000000000000000001,t:q*q,h:ceiling(1,-75)";

fn program(prefix: &str, expression: &str) -> Program {
    feelite::compile(&format!("{prefix},result:{expression}}}.result")).unwrap()
}

fn range(program: &Program, expression: &str) -> Diagnostic {
    let outcome = program.evaluate();
    let Ok(EvaluationOutcome::NullWithError(diagnostic)) = outcome else {
        panic!("{expression}: expected semantic overflow, got {outcome:?}");
    };
    assert_eq!(diagnostic.code, "NUMBER_OVERFLOW", "{expression}");
    // The diagnostic must identify a range failure. Its exact wording may vary.
    assert!(
        diagnostic.message.contains("range"),
        "{expression}: {diagnostic:?}"
    );
    assert_eq!(
        diagnostic.cause.as_ref(),
        "DMN-1.6/numeric-semantics",
        "{expression}"
    );
    assert!(
        matches!(program.evaluate_value(), Err(feelite::ValueEvaluationError::Diagnostic(strict)) if strict == diagnostic),
        "{expression}: Strict must retain the same diagnostic"
    );
    diagnostic
}

fn value(program: &Program, expression: &str, expected: &[u8]) {
    let value = program
        .evaluate_value()
        .unwrap_or_else(|e| panic!("{expression}: {e:?}"));
    assert_eq!(value.to_json(usize::MAX).unwrap(), expected, "{expression}");
}

// Both unstorable exponent directions are semantic range failures with truthful diagnostics.
#[test]
fn exact_storage_errors_are_symmetric_in_code_channel_and_message() {
    for (small, large, operation) in [
        ("t*0.1", "h*10", "*"),
        ("t/10", "h/0.1", "/"),
        ("div(t,10)", "div(h,0.1)", "div"),
        ("product([t,0.1])", "product([h,10])", "product"),
        ("exp(t*0.1)", "exp(h*10)", "*"),
        ("sum([t,-t,t*0.1])", "sum([h,-h,h*10])", "*"),
        ("t*0.1=0", "h*10=0", "*"),
        ("sum([1,t])", "sum([h,0.1])", "sum"),
    ] {
        let small_error = range(&program(EXTREMA, small), small);
        let large_error = range(&program(EXTREMA, large), large);
        assert_eq!(small_error.operation.as_ref(), operation, "{small}");
        assert_eq!(large_error.operation.as_ref(), operation, "{large}");
        assert_eq!(
            small_error.message, large_error.message,
            "{small} versus {large}"
        );
        for (error, opposite) in [
            (&small_error, ["larger", "too large", "above"]),
            (&large_error, ["smaller", "too small", "below"]),
        ] {
            assert!(
                opposite.iter().all(|word| !error.message.contains(word)),
                "{error:?}"
            );
        }
    }
}

#[test]
fn equivalent_unstorable_results_report_the_same_range_message() {
    let [multiply, slash, divide] =
        ["t*0.1", "t/10", "div(t,10)"].map(|expr| range(&program(EXTREMA, expr), expr));
    assert_eq!(multiply.message, slash.message);
    assert_eq!(multiply.message, divide.message);
}

// Operation-defined rounding may yield zero; exact final out-of-range values may not.
#[test]
fn rounding_and_publication_keep_their_own_domains_at_storage_endpoints() {
    // Rounding defined by an operator can yield zero at the tiny end. Exactly storable
    // intermediate values must survive for later consumers.
    for (expression, expected) in [
        ("t*0", b"0".as_slice()),
        ("(t/1)*0", b"0".as_slice()),
        ("divround(t,10)", b"0".as_slice()),
        ("floor(t)", b"0".as_slice()),
        ("ceiling(t)", b"1".as_slice()),
        ("mean([t,t])", b"0".as_slice()),
        ("sqrt(t)", b"0".as_slice()),
        ("decimal(t,38)", b"0".as_slice()),
        ("divround(h,1)*0", b"0".as_slice()),
        ("floor(h)*0", b"0".as_slice()),
        ("mean([h,h])*0", b"0".as_slice()),
        ("sqrt(h)*0", b"0".as_slice()),
        ("sqrt(2*h)*0", b"0".as_slice()),
        ("modulo(-1,h)*0", b"0".as_slice()),
    ] {
        value(&program(EXTREMA, expression), expression, expected);
    }
    let expression = "exp(t)";
    let actual = program(EXTREMA, expression).evaluate_value().unwrap();
    general_decimal::assert_general(
        std::str::from_utf8(&actual.to_json(usize::MAX).unwrap()).unwrap(),
        "1.000000000000000000000000000000000000000000000000",
        19,
        expression,
    );
    // Unrounded tiny/huge results also fail symmetrically at publication or at a conversion to
    // publicly representable text.
    for expression in [
        "modulo(t,2*t)",
        "modulo(h,2*h)",
        "string(t)",
        "string(h)",
        "mean([h,h])",
        "sqrt(h)*10",
        "sqrt(10*h)*0",
        "divround(h,0.1)*0",
        "mean([h,0,0])*0",
        "modulo(-0.01,h)*0",
    ] {
        let error = range(&program(EXTREMA, expression), expression);
        let opposite = match expression {
            "modulo(t,2*t)" | "string(t)" => ["larger", "too large", "above"],
            "modulo(h,2*h)" | "string(h)" => ["smaller", "too small", "below"],
            _ => continue,
        };
        assert!(
            opposite.iter().all(|word| !error.message.contains(word)),
            "{expression}: {error:?}"
        );
    }

    // Each alternate / mode rounds once, not after exact-division storage has already failed. A
    // huge quotient still cannot be stored.
    for (mode, rounded) in [
        (DivisionMode::DivRound, b"0".as_slice()),
        (DivisionMode::Floor, b"0".as_slice()),
        (DivisionMode::Ceil, b"1".as_slice()),
    ] {
        let env = Environment::from_declarations_with_division([], mode, 19).unwrap();
        let compile = |expr: &str| {
            env.compile(&format!("{EXTREMA},result:{expr}}}.result"))
                .unwrap()
        };
        value(&compile("t/10"), "t/10", rounded);
        range(&compile("h/0.1"), "h/0.1");
    }
}
