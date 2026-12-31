// SPDX-License-Identifier: Apache-2.0
#[path = "../../decnum/src/test_support/general_decimal.rs"]
mod general_decimal;

use feelite::{Environment, EvaluationOutcome, Value};

fn decimal_result(env: &Environment, source: &str) -> String {
    let outcome = env.compile(source).unwrap().evaluate().unwrap();
    let EvaluationOutcome::Value(Value::Number(number)) = outcome else {
        panic!("{source}: {outcome:?}");
    };
    number.to_decimal_text().unwrap()
}

#[test]
fn general_log_obeys_the_error_bound_at_an_enclosure_midpoint() {
    const REFERENCE: &str = "0.45691767855316200317384129770203631226499999999999999999999999999";

    let source = concat!(
        "log(1.5791988769619238862049474783901016516 + ",
        "0.46859803871713159530291185756754094379 * 0.0000000000000000000000000000000000001)",
    );

    let env = Environment::from_declarations_with_automatic_rounding_scale([], 38).unwrap();
    general_decimal::assert_general(&decimal_result(&env, source), REFERENCE, 38, source);
}

#[test]
fn exact_general_special_values_are_not_perturbed() {
    let env = Environment::from_declarations_with_automatic_rounding_scale([], 38).unwrap();
    for (source, expected) in [
        ("log(1)", "0"),
        ("exp(0)", "1"),
        ("sqrt(4)", "2"),
        ("stddev([1,1])", "0"),
    ] {
        let Ok(EvaluationOutcome::Value(result)) = env.compile(source).unwrap().evaluate() else {
            panic!("{source}");
        };
        assert_eq!(
            result.as_number().unwrap().to_decimal_text().unwrap(),
            expected,
            "{source}"
        );
    }
}

#[test]
fn general_results_share_canonical_text_when_their_logical_values_match() {
    let env = Environment::from_declarations_with_automatic_rounding_scale([], 1).unwrap();
    // sqrt(271/300) and sqrt(0.97) are in (0.95, 1);
    // exp(0.01) is in (1.01, 1.02). At scale one, the complete
    // two-ULP candidate ranges on the 0.1 lattice are respectively
    // [0.8, 1.1], [0.8, 1.1], and [0.9, 1.2]. Any nonexact candidate in the applicable range is
    // valid here. The independently exact cases are 1.
    for (approx, exact, low, high) in [
        ("stddev([0,1,1.9])", "stddev([0.00,1.0,2.00])", "0.8", "1.1"),
        ("sqrt(0.97)", "sqrt(1.00)", "0.8", "1.1"),
        ("exp(0.01)", "exp(0.00)", "0.9", "1.2"),
    ] {
        let source = format!(
            "{{a:{approx},b:{exact},ok:b=1 and {low}<=a and a<={high} and a*10=floor(a*10) and (if a=b then string(a)=string(b) else true)}}.ok"
        );
        assert!(
            matches!(
                env.compile(&source).unwrap().evaluate(),
                Ok(EvaluationOutcome::Value(Value::Boolean(true)))
            ),
            "{source}"
        );
    }
}

#[test]
fn nonexact_general_results_are_within_two_quanta_of_independent_references() {
    let env = Environment::from_declarations_with_automatic_rounding_scale([], 38).unwrap();
    // Independent Taylor/atanh prefixes determine the adjoining ticks.
    // The helper checks canonical form and the scale-38 lattice before
    // comparing the signed tick difference with the true-value enclosure.
    for (expression, reference) in [
        (
            "exp(1)-2",
            "0.7182818284590452353602874713526624977572470936999595749669676277",
        ),
        (
            "log(2)",
            "0.6931471805599453094172321214581765680755001343602552541206800094",
        ),
    ] {
        general_decimal::assert_general(
            &decimal_result(&env, expression),
            reference,
            38,
            expression,
        );
    }
}

#[test]
fn integer_power_rounds_exact_rational_on_both_sides_of_half_even_ties() {
    let env = Environment::from_declarations_with_automatic_rounding_scale([], 6).unwrap();
    // 1.5^7 = 2187/128 = 17.0859375: tie rounds up to the even
    // neighbor. 2^(-7) = 1/128 = 0.0078125: tie rounds down to
    // the even neighbor.
    let source = concat!(
        "{t: 0.00000000000000000000000000000000000001, d: 10*t*t, test: ",
        "(1.5-d)**7 = 17.085937 and 1.5**7 = 17.085938 and (1.5+d)**7 = 17.085938 and ",
        "(2-d)**(-7) = 0.007813 and 2**(-7) = 0.007812 and (2+d)**(-7) = 0.007812}.test",
    );
    let actual = env.compile(source).unwrap().evaluate();
    assert!(
        matches!(actual, Ok(EvaluationOutcome::Value(Value::Boolean(true)))),
        "{actual:?}"
    );
}

#[test]
fn sample_deviation_rounds_before_limiting_normalized_result_width() {
    let env = Environment::from_declarations_with_automatic_rounding_scale([], 38).unwrap();
    let source = concat!(
        "{p:ceiling(1,-75), q:0.00000000000000000000000000000000000001, ",
        "a:10**36, d:a+q*0.5, same:stddev([-p,0,p])=p and ",
        "stddev([0,d,2*d])=a}.same",
    );
    let actual = env.compile(source).unwrap().evaluate();
    assert!(
        matches!(actual, Ok(EvaluationOutcome::Value(Value::Boolean(true)))),
        "{actual:?}"
    );
    let inexact = "{p:ceiling(1,-75),same:stddev([p,-p,1,-1,0,0,0,0,0])=p*0.5}.same";
    let actual = env.compile(inexact).unwrap().evaluate().unwrap();
    let EvaluationOutcome::NullWithError(d) = actual else {
        panic!("{actual:?}");
    };
    assert_eq!(&*d.code, "NUMBER_OVERFLOW");
    assert_eq!(&*d.operation, "stddev");
}

#[test]
fn sample_deviation_removes_decimal_zero_to_make_an_exact_square_fit() {
    let env = Environment::from_declarations_with_automatic_rounding_scale([], 38).unwrap();
    // [49,37,-39,-47] has sum 0 and squared sum 3*50². Thus the
    // sample deviation is 50p.
    let source = concat!(
        "{p:ceiling(1,-74)*2-1, ",
        "same:stddev([49*p,37*p,-39*p,-47*p])=(5*p)*10}.same",
    );
    let actual = env.compile(source).unwrap().evaluate();
    assert!(
        matches!(actual, Ok(EvaluationOutcome::Value(Value::Boolean(true)))),
        "{actual:?}"
    );
}

#[test]
fn sample_deviation_normalizes_three_scaled_coefficients() {
    let env = Environment::from_declarations_with_automatic_rounding_scale([], 38).unwrap();
    // The three coefficients have mean -3 and sum of squared
    // deviations 392. The sample deviation is exactly 14 times unit.
    let source = concat!(
        "{k:10**37, t:ceiling(1,-37), unit:k*t, canonical:ceiling(1,-74), ",
        "raw:stddev([-9*unit,-13*unit,13*unit]), ",
        "short:stddev([-9*canonical,-13*canonical,13*canonical]), ",
        "ok:raw=14*canonical and short=raw}.ok",
    );
    let actual = env.compile(source).unwrap().evaluate();
    assert!(
        matches!(actual, Ok(EvaluationOutcome::Value(Value::Boolean(true)))),
        "{actual:?}"
    );
}

// exp(10^-36) = 1.000000000000000000000000000000000001000000000000…5: of the
// scale-38 grid points less than two quanta away, only 1+10^-36 has at most
// 38 significant digits.
#[test]
fn general_result_beside_unpublishable_candidates_is_the_publishable_one_or_overflow() {
    let env = Environment::from_declarations_with_automatic_rounding_scale([], 38).unwrap();
    const REFERENCE: &str = "1.000000000000000000000000000000000001000000000000";
    let source = "exp(0.000000000000000000000000000000000001)";
    match env.compile(source).unwrap().evaluate().unwrap() {
        EvaluationOutcome::Value(value) => assert_eq!(
            value.to_json(usize::MAX).unwrap(),
            b"1.000000000000000000000000000000000001"
        ),
        EvaluationOutcome::NullWithError(d) => {
            assert_eq!(d.code, "NUMBER_OVERFLOW");
            // The stored result is publishable without its whole part.
            let rest = decimal_result(&env, &format!("{source}-1"));
            let stored = format!("1{}", rest.strip_prefix('0').unwrap());
            general_decimal::assert_general_refused(&stored, REFERENCE, 38, source);
        }
        other => panic!("{other:?}"),
    }
}
