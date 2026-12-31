// SPDX-License-Identifier: Apache-2.0
use feelite::{DivisionMode, Environment, EvaluationOutcome};

#[test]
fn half_even_crossing_the_upper_bound_is_rejected_by_the_producer() {
    let environment =
        Environment::from_declarations_with_division([], DivisionMode::Div, 0).unwrap();
    for (operation, overflowing, accepted) in [
        // (10^19 - 10^-22)^2 = 10^38 - 0.002 + 10^-44.
        (
            "**",
            "(10000000000000000000 - 0.0000000000000000000001) ** 2",
            "(10000000000000000000 - 0.0000000000000000001) ** 2",
        ),
        // Set L = 38 ln(10). For this exact decimal sum x,
        // 0 < L-x < 7e-44, hence 10^38-0.5 < exp(x) < 10^38.
        // Omitting the added term leaves exp(x) more than one unit below the cap.
        (
            "exp",
            "exp(87.498233533773735992683675278005839888 + 0.00000000000000000000000000000000000001 * 84.18565)",
            "exp(87.498233533773735992683675278005839888)",
        ),
    ] {
        let run = |source: &str| environment.compile(source).unwrap().evaluate().unwrap();
        // Publication alone cannot cause this error: its input, if evaluated,
        // would be zero. Keep the direct case and the consumer witness.
        for source in [overflowing.to_owned(), format!("({overflowing}) * 0")] {
            let actual = run(&source);
            let EvaluationOutcome::NullWithError(diagnostic) = actual else {
                panic!("{source}: {actual:?}");
            };
            assert_eq!(diagnostic.code, "NUMBER_OVERFLOW", "{source}");
            assert_eq!(diagnostic.operation.as_ref(), operation, "{source}");
        }
        let source = format!("({accepted}) * 0");
        let actual = run(&source);
        let EvaluationOutcome::Value(value) = actual else {
            panic!("{source}: {actual:?}");
        };
        assert_eq!(value.to_json(usize::MAX).unwrap(), b"0", "{source}");
    }
}
