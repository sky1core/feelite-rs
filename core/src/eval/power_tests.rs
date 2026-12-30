// SPDX-License-Identifier: Apache-2.0
use super::*;

#[test]
fn number_formatting_uses_canonical_decimal_text() {
    for (coefficient, exponent, negative, expected) in [
        (1, 10, false, "10000000000"),
        (1200, -11, false, "0.000000012"),
        (1200, -6, true, "-0.0012"),
    ] {
        let number = Number::from_fixed(
            &mut crate::number::WideSlots::default(),
            feelite_decnum::Uint256([coefficient, 0, 0, 0]),
            exponent,
            negative,
        );
        assert_eq!(number.to_decimal_text().unwrap(), expected);
    }
}

#[test]
fn exact_power_matches_interval_certification_and_normalized_parts() {
    use crate::Environment;
    use feelite_decnum::{
        DecimalScale, Uint256,
        positive_decimal::PositiveDecimal,
        rounded_power::{
            PowerExponent, PowerPrecision, PowerWorkspace, RoundedPower, fixed_integer_power_stage,
        },
    };

    let env = Environment::new(["x", "n"]).unwrap();
    let program = env.compile("x ** n").unwrap();
    let mut workspace = PowerWorkspace::new(PowerPrecision::INITIAL);
    let cases = [
        -9999i128, -101, -24, -15, -10, -1, 1, 2, 5, 10, 15, 24, 101, 9999,
    ]
    .into_iter()
    .flat_map(|coefficient| {
        (0..=2).flat_map(move |places| (1..=9).map(move |exponent| (coefficient, places, exponent)))
    })
    .chain([
        (2097151, 0, 6),
        (5, 0, 42),
        (5, 0, 43),
        (1, 0, 128),
        (1, 0, 129),
        (-1, 0, 127),
        (9999999999999999999, 0, 2),
    ]);
    for (coefficient, places, exponent) in cases {
        let divisor = 10i128.pow(places);
        let magnitude = coefficient.abs();
        let base_text = if places == 0 {
            coefficient.to_string()
        } else {
            let sign = if coefficient < 0 { "-" } else { "" };
            format!(
                "{sign}{}.{:0width$}",
                magnitude / divisor,
                magnitude % divisor,
                width = places as usize,
            )
        };
        let base = Value::new_number(&base_text).unwrap();
        let interval_base =
            PositiveDecimal::magnitude(base.as_number().unwrap().exact_operand()).unwrap();
        let expected = coefficient.pow(exponent);
        let mut expected_parts = (
            u128::try_from(expected.abs()).unwrap(),
            -i64::from(places * exponent),
        );
        while expected_parts.0 % 10 == 0 {
            expected_parts.0 /= 10;
            expected_parts.1 += 1;
        }
        let input = env
            .prepare_input([("x", base.clone()), ("n", Value::from(i64::from(exponent)))])
            .unwrap();
        let value = program.evaluate_prepared_value(&input).unwrap();
        let number = value.as_number().unwrap();
        let parts = number.exact_operand();
        let (magnitude, decimal_exponent) = expected_parts;
        let expected_coefficient = Uint256([magnitude as u64, (magnitude >> 64) as u64, 0, 0]);
        assert_eq!(
            parts.coefficient, expected_coefficient,
            "{base_text} ** {exponent}"
        );
        assert_eq!(
            parts.exponent, decimal_exponent,
            "{base_text} ** {exponent}"
        );
        assert_eq!(parts.negative, expected < 0, "{base_text} ** {exponent}");

        let RoundedPower::Value(interval_coefficient, interval_exponent) =
            fixed_integer_power_stage(
                interval_base,
                PowerExponent::new(exponent).unwrap(),
                DecimalScale::DEFAULT,
                false,
                &mut workspace,
            )
        else {
            panic!("expected certification of {base_text} ** {exponent}");
        };
        assert_eq!(
            interval_coefficient, expected_coefficient,
            "{base_text} ** {exponent}"
        );
        assert_eq!(
            interval_exponent, decimal_exponent,
            "{base_text} ** {exponent}"
        );
    }
}
