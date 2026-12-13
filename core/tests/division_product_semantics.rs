// SPDX-License-Identifier: Apache-2.0
use feelite::{Declaration, DivisionMode, Environment, Shape, Value};

#[test]
fn nonterminating_multiword_division_keeps_its_half_even_result() {
    let env = Environment::from_declarations_with_division(
        ["numerator", "denominator"].map(|name| Declaration::new(name, Shape::any())),
        DivisionMode::DivRound,
        19,
    )
    .unwrap();
    let input = env
        .prepare_input([
            (
                "numerator",
                Value::new_number("36893488147419103235").unwrap(),
            ),
            (
                "denominator",
                Value::new_number("18446744073709551617").unwrap(),
            ),
        ])
        .unwrap();
    let actual = env
        .compile("numerator / denominator")
        .unwrap()
        .evaluate_prepared_value(&input)
        .unwrap();
    assert_eq!(
        actual.as_number().unwrap().to_decimal_text(64).unwrap(),
        "2.0000000000000000001"
    );
}
