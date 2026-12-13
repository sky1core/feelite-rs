// SPDX-License-Identifier: Apache-2.0

use feelite::{EvaluationOutcome, RuntimeFailure, Value};

fn exact_number(source: &str) -> String {
    let outcome = feelite::compile(source).unwrap().evaluate().unwrap();
    let EvaluationOutcome::Value(Value::Number(result)) = outcome else {
        panic!("{source}: {outcome:?}");
    };
    result.to_decimal_text(78).unwrap()
}

#[test]
fn sum_mean_and_even_median_share_exact_unbounded_intermediate_coefficients() {
    // T is 2^255. Its double needs five limbs, but each tested exact
    // result is representable. The sum is exact before mean or median takes its quotient.
    let programs = [
        ("sum([1,T,T,-T,-T])", "1"),
        ("sum([1,T,-T,T,-T])", "1"),
        ("sum([-T,1,T,-T,T])", "1"),
        ("mean([1,T,T,-T,-T])", "0.2"),
        ("mean([-T,1,T,-T,T])", "0.2"),
    ];
    for (expression, expected) in programs {
        let source = format!("{{p:2**126, T:p*p*8, result:{expression}}}.result");
        assert_eq!(exact_number(&source), expected, "{expression}");
    }
    for expression in ["sum([T,T,-T])=T", "median([T,T])=T"] {
        let source = format!("{{p:2**126, T:p*p*8, result:{expression}}}.result");
        assert!(matches!(
            feelite::compile(&source).unwrap().evaluate(),
            Ok(EvaluationOutcome::Value(Value::Boolean(true)))
        ));
    }

    // The final exact coefficient 2^256 is too wide and has no
    // removable decimal zero; the storage limit applies here.
    assert!(matches!(
        feelite::compile("{p:2**126, T:p*p*8, result:sum([T,T])*0}.result")
            .unwrap()
            .evaluate(),
        Ok(EvaluationOutcome::NullWithError(d)) if d.code == "NUMBER_OVERFLOW"
    ));
}

fn exponent_limits() -> String {
    let mut prefix = "{t0:0.1,b0:10".to_owned();
    for n in 1..=63 {
        let prior = n - 1;
        prefix.push_str(&format!(",t{n}:t{prior}*t{prior}"));
        if n <= 62 {
            prefix.push_str(&format!(",b{n}:b{prior}*b{prior}"));
        }
    }
    prefix.push_str(",q:b62*0.1,h:b62*q");
    prefix
}

#[test]
fn sum_cancels_distant_terms_before_deciding_alignment() {
    let prefix = exponent_limits();
    for expression in [
        "sum([h,t63,-h])=t63",
        "sum([h,-h,t63])=t63",
        "sum([t63,-h,h])=t63",
        "{mh:99999999999999999999999999999999999999*h,result:sum([mh,t63,-mh])=t63}.result",
    ] {
        let source = format!("{prefix},result:{expression}}}.result");
        let actual = feelite::compile(&source).unwrap().evaluate();
        assert!(
            matches!(&actual, Ok(EvaluationOutcome::Value(Value::Boolean(true)))),
            "{expression}: {actual:?}",
        );
    }

    // Exact sum cannot store the surviving groups' joint coefficient,
    // rather than needing alignment work merely to discover that limit.
    // Sum and '+' use the same exact storage domain.
    for expression in [
        "(t63+1)*0",
        "sum([t63,1])*0",
        "sum([h,t63])*0",
        "sum([t63,h,1])*0",
        "sum([99999999999999999999999999999999999999*h,t63])*0",
    ] {
        let source = format!("{prefix},result:{expression}}}.result");
        let actual = feelite::compile(&source).unwrap().evaluate();
        assert!(
            matches!(&actual, Ok(EvaluationOutcome::NullWithError(d)) if d.code == "NUMBER_OVERFLOW"),
            "{expression}: {actual:?}",
        );
    }

    // Rounded aggregates still need the exact accumulator for later
    // rounding. If admitted, the exact result rounds to 0.5. The alignment may exceed the work
    // limit.
    for expression in ["mean([t63,1])", "median([t63,1])"] {
        let source = format!("{prefix},result:{expression}}}.result");
        let actual = feelite::compile(&source).unwrap().evaluate();
        assert!(
            matches!(&actual, Err(RuntimeFailure::Diagnostic(d)) if d.code == "RESOURCE_LIMIT")
                || matches!(&actual, Ok(EvaluationOutcome::Value(Value::Number(n)))
                    if n.to_decimal_text(41).unwrap() == "0.5"),
            "{expression}: {actual:?}",
        );
    }
}

#[test]
fn sparse_cancellation_also_groups_overlapping_nonidentical_exponents() {
    // b is 10^128, and the lower surviving term is 10^(-2^63).
    // 5b + 5b cancels -10b despite their different normalized exponents.
    // A subsequent comparison keeps the very small result internal.
    let prefix = exponent_limits();
    let source = format!("{prefix},b:b7,result:sum([5*b,t63,-(10*b),5*b])=t63}}.result");
    let actual = feelite::compile(&source).unwrap().evaluate();
    assert!(
        matches!(&actual, Ok(EvaluationOutcome::Value(Value::Boolean(true)))),
        "{actual:?}",
    );
}

#[test]
fn separated_groups_are_not_overflow_when_padding_makes_the_exact_value_fit() {
    // (10^77 − 1) + 1 forms a lower group with 77 exact trailing zeros.
    // The combined exact coefficient at exponent 77 is 10^21 + 1,
    // within 256 bits even though original group exponents differ by 98.
    assert!(matches!(
        feelite::compile(
            "{a:10**37*10**37*1000,b:a*10**21,result:sum([a-1,1,b])=a*(10**21+1)}.result"
        )
        .unwrap()
        .evaluate(),
        Ok(EvaluationOutcome::Value(Value::Boolean(true)))
    ));
}
