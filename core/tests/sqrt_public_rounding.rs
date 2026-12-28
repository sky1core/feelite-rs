// SPDX-License-Identifier: Apache-2.0
#[path = "../../decnum/src/test_support/general_decimal.rs"]
mod general_decimal;
use feelite::{Declaration, DivisionMode, Environment, EvaluationOutcome};

fn environment(scale: i32) -> Environment {
    Environment::from_declarations_with_division(
        std::iter::empty::<Declaration>(),
        DivisionMode::DivRound,
        scale,
    )
    .unwrap()
}

#[test]
fn exact_decimal_roots_keep_their_values_or_half_even_round() {
    for (scale, input, expected) in [
        (0, "0", "0"),
        (38, "4", "2"),
        (38, "0.25", "0.5"),
        (0, "2.25", "2"),
        (0, "6.25", "2"),
        (0, "12.25", "4"),
        (1, "0.0225", "0.2"),
        (1, "0.0625", "0.2"),
        (
            38,
            "0.00000000000000000000000000000000000001",
            "0.0000000000000000001",
        ),
        (19, "12345678987654321", "111111111"),
        (18, "0.00000000000000000000000000000000000001", "0"),
    ] {
        let source = format!("sqrt({input})");
        let value = environment(scale)
            .compile(&source)
            .unwrap()
            .evaluate_value()
            .unwrap();
        assert_eq!(
            value.as_number().unwrap().to_decimal_text().unwrap(),
            expected,
            "sqrt({input}), scale {scale}"
        );
    }
}

#[test]
fn inexact_roots_follow_the_general_error_bound() {
    // Independent square roots of the exact decimal radicands (Python Decimal, precision 220).
    for (scale, input, reference) in [
        (
            19,
            "2",
            "1.414213562373095048801688724209698078569671875376948073176679737990732",
        ),
        (
            19,
            "0.5",
            "0.707106781186547524400844362104849039284835937688474036588339868995366",
        ),
        (
            0,
            "2.2499999999999999999999999999999999999",
            "1.49999999999999999999999999999999999996666666666666",
        ),
        (
            0,
            "2.2500000000000000000000000000000000001",
            "1.50000000000000000000000000000000000003333333333333",
        ),
        (
            0,
            "6.2499999999999999999999999999999999999",
            "2.49999999999999999999999999999999999997999999999999",
        ),
        (
            0,
            "6.2500000000000000000000000000000000001",
            "2.50000000000000000000000000000000000001999999999999",
        ),
        (
            1,
            "0.0224999999999999999999999999999999999",
            "0.149999999999999999999999999999999999666666666666666",
        ),
        (
            1,
            "0.0225000000000000000000000000000000001",
            "0.150000000000000000000000000000000000333333333333333",
        ),
        (
            38,
            "0.00000000000000000000000000000000000002",
            "0.0000000000000000001414213562373095048801688724209698078569671875376948073176679737990732",
        ),
        (
            19,
            "99999999999999999999999999999999999999",
            "9999999999999999999.999999999999999999949999999999999999999999999999999999999874999999999",
        ),
        (
            19,
            "99999999999999999999999999999999999998",
            "9999999999999999999.999999999999999999899999999999999999999999999999999999999499999999999",
        ),
        (
            38,
            "10",
            "3.1622776601683793319988935444327185337195551393252168268575048527925944386392382213442481",
        ),
        (
            38,
            "9.9999999999999999999999999999999999999",
            "3.1622776601683793319988935444327185337037437510243749301975103850704308459706009171768699",
        ),
        (
            19,
            "10000000000000000000000000000000000000",
            "3162277660168379331.998893544432718533719555139325216826857504852792594438639238221344248",
        ),
    ] {
        let source = format!("sqrt({input})");
        let env = environment(scale);
        match env.compile(&source).unwrap().evaluate().unwrap() {
            EvaluationOutcome::Value(value) => {
                let text = value.as_number().unwrap().to_decimal_text().unwrap();
                general_decimal::assert_general(&text, reference, scale as u32, &source);
            }
            EvaluationOutcome::NullWithError(d) => {
                assert_eq!(d.code, "NUMBER_OVERFLOW", "{source}");
                // The whole and fractional parts of the stored root are publishable.
                let part = |source: &str| {
                    let value = env.compile(source).unwrap().evaluate_value().unwrap();
                    value.as_number().unwrap().to_decimal_text().unwrap()
                };
                let whole = part(&format!("floor({source})"));
                let fraction = part(&format!("{source}-floor({source})"));
                let stored = format!("{whole}{}", fraction.strip_prefix('0').unwrap());
                general_decimal::assert_general_refused(&stored, reference, scale as u32, &source);
            }
            other => panic!("{source}: {other:?}"),
        }
    }
}

fn decimal_power_product(exponent: usize) -> String {
    let mut factors = vec![format!("1{}", "0".repeat(32)); exponent / 32];
    factors.push(format!("1{}", "0".repeat(exponent % 32)));
    factors.join("*")
}

#[test]
fn roots_keep_exact_intermediates_across_radicand_widths() {
    let env = environment(38);
    for exponent in [66, 72, 74] {
        let source = format!(
            "sqrt(4*{}) = 2*{}",
            decimal_power_product(exponent),
            decimal_power_product(exponent / 2),
        );
        let value = env.compile(&source).unwrap().evaluate_value().unwrap();
        assert_eq!(value.as_bool(), Some(true), "{source}");
    }
}

#[test]
fn nonrepresentable_and_negative_roots_keep_their_error_codes() {
    let env = environment(38);
    for (source, code, operation) in [
        (
            format!("sqrt(3*{})*0", decimal_power_product(500)),
            "NUMBER_OVERFLOW",
            "*",
        ),
        (
            format!("sqrt(4*{})", decimal_power_product(76)),
            "NUMBER_OVERFLOW",
            "*",
        ),
        (
            format!("sqrt(2*{})", decimal_power_product(74)),
            "NUMBER_OVERFLOW",
            "sqrt",
        ),
        ("sqrt(-1)".to_owned(), "INVALID_ARGUMENT", "sqrt"),
    ] {
        let result = env.compile(&source).unwrap().evaluate().unwrap();
        assert!(
            matches!(result, EvaluationOutcome::NullWithError(error) if error.code == code && error.operation.as_ref() == operation),
            "{source}",
        );
    }
}
