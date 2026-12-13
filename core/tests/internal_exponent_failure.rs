// SPDX-License-Identifier: Apache-2.0
#[path = "../../decnum/src/test_support/general_decimal.rs"]
mod general_decimal;

use feelite::{Diagnostic, DivisionMode, Environment, EvaluationOutcome, Program};
use std::fmt::Write as _;

fn extrema() -> String {
    let mut source = String::from("{t0:0.1,b0:10");
    for i in 1..=63 {
        let prev = i - 1;
        write!(source, ",t{i}:t{prev}*t{prev}").unwrap();
        if i <= 62 {
            write!(source, ",b{i}:b{prev}*b{prev}").unwrap();
        }
    }
    // t63 = 10^MIN, h = 10^MAX, u = 10^(MIN+78), v = 10^(MAX-78).
    source.push_str(",h:b62*(b62*0.1),u:t63*b6*b3*b2*100,v:h*t6*t3*t2*0.01,H:h*b6*b3*b2*10");
    source
}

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
        matches!(program.evaluate_value(), Err(strict) if strict == diagnostic),
        "{expression}: Strict must retain the same diagnostic"
    );
    diagnostic
}

fn value(program: &Program, expression: &str, expected: &[u8]) {
    let value = program
        .evaluate_value()
        .unwrap_or_else(|e| panic!("{expression}: {e:?}"));
    assert_eq!(value.to_json().unwrap(), expected, "{expression}");
}

// Both unstorable exponent directions are semantic range failures with truthful diagnostics.
#[test]
fn exact_storage_errors_are_symmetric_in_code_channel_and_message() {
    let prefix = extrema();
    // Neither exponent padding nor a smaller coefficient can represent these exact results.
    // Large and small use one diagnostic. The false comparisons would never run even if
    // publishing were skipped.
    for (small, large, operation) in [
        ("t63*0.1", "b62*b62*b62", "*"),
        ("t63/10", "h/t7", "/"),
        ("div(t63,10)", "div(h,t7)", "div"),
        ("product([t63,0.1])", "product([b62,b62,b62])", "product"),
        ("exp(t63*0.1)", "exp(b62*b62*b62)", "*"),
        ("sum([t63,-t63,t63*0.1])", "sum([h,-h,b62*b62*b62])", "*"),
        ("t63*0.1=0", "b62*b62*b62=0", "*"),
        ("sum([u,t63])", "sum([h,v])", "sum"),
    ] {
        let small_error = range(&program(&prefix, small), small);
        let large_error = range(&program(&prefix, large), large);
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

// These three exact expressions all produce 10^(i64::MIN - 1). Neither the arithmetic lane nor
// padding changes the numeric range diagnostic.
#[test]
fn equivalent_unstorable_results_report_the_same_range_message() {
    let prefix = extrema();
    let [multiply, slash, divide] =
        ["t63*0.1", "t63/10", "div(t63,10)"].map(|expr| range(&program(&prefix, expr), expr));
    assert_eq!(multiply.message, slash.message);
    assert_eq!(multiply.message, divide.message);
}

// Operation-defined rounding may yield zero; exact final out-of-range values may not.
#[test]
fn rounding_and_publication_keep_their_own_domains_at_storage_endpoints() {
    let prefix = extrema();
    // Rounding defined by an operator can yield zero at the tiny end. Exactly storable
    // intermediate values must survive for later consumers.
    for (expression, expected) in [
        ("t63*0", b"0".as_slice()),
        ("(t63/1)*0", b"0".as_slice()),
        ("divround(t63,10)", b"0".as_slice()),
        ("floor(t63)", b"0".as_slice()),
        ("ceiling(t63)", b"1".as_slice()),
        ("mean([t63,t63])", b"0".as_slice()),
        ("sqrt(t63)", b"0".as_slice()),
        ("decimal(t63,38)", b"0".as_slice()),
        ("divround(h,1)*0", b"0".as_slice()),
        ("floor(h)*0", b"0".as_slice()),
        ("mean([h,h])*0", b"0".as_slice()),
        ("sqrt(10*h)*0", b"0".as_slice()),
    ] {
        value(&program(&prefix, expression), expression, expected);
    }
    // exp(10^i64::MIN) lies strictly between 1 and 1+10^-100.
    let expression = "exp(t63)";
    let actual = program(&prefix, expression).evaluate_value().unwrap();
    general_decimal::assert_general(
        std::str::from_utf8(&actual.to_json().unwrap()).unwrap(),
        "1.000000000000000000000000000000000000000000000000",
        19,
        expression,
    );
    // Unrounded tiny/huge results also fail symmetrically at publication or at a conversion to
    // publicly representable text.
    for expression in [
        "modulo(t63,2*t63)",
        "modulo(h,2*h)",
        "string(t63)",
        "string(h)",
        "mean([h,h])",
        "sqrt(10*h)",
        "sqrt(2*h)*0",
        "divround(H,0.1)*0",
        "mean([H,0,0])*0",
        "modulo(-1,h)*0",
    ] {
        let error = range(&program(&prefix, expression), expression);
        let opposite = match expression {
            "modulo(t63,2*t63)" | "string(t63)" => ["larger", "too large", "above"],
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
            env.compile(&format!("{prefix},result:{expr}}}.result"))
                .unwrap()
        };
        value(&compile("t63/10"), "t63/10", rounded);
        range(&compile("h/t7"), "h/t7");
    }
}
