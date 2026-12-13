// SPDX-License-Identifier: Apache-2.0

use feelite::{Environment, Value};

#[test]
fn division_and_mean_round_after_discarding_multiple_decimal_chunks() {
    let env = Environment::from_declarations_with_automatic_rounding_scale([], 0).unwrap();
    let epsilon = format!("0.{}1", "0".repeat(37));
    for (numerator, expected) in [
        (format!("1-{epsilon}"), "0"),
        ("1".to_owned(), "0"),
        (format!("1+{epsilon}"), "1"),
        (format!("3-{epsilon}"), "1"),
        ("3".to_owned(), "2"),
        (format!("3+{epsilon}"), "2"),
    ] {
        for source in [
            format!("divround({numerator},2)"),
            format!("mean([{numerator},0])"),
        ] {
            let result = env.compile(&source).unwrap().evaluate_value().unwrap();
            let Value::Number(number) = result else {
                panic!("{source}: expected a number");
            };
            assert_eq!(number.to_decimal_text(41).unwrap(), expected, "{source}");
        }
    }
}
