// SPDX-License-Identifier: Apache-2.0
use feelite::{Diagnostic, DivisionMode, Environment, EvaluationOutcome, Value};

fn fixture_value(value: &Value) -> String {
    match value {
        Value::Null => "null".to_owned(),
        Value::Boolean(value) => format!("b:{value}"),
        Value::Number(value) => format!("n:{}", value.to_decimal_text(65_536).unwrap()),
        Value::String(value) => format!("s:{value}"),
        Value::List(value) => format!(
            "[{}]",
            value
                .as_slice()
                .iter()
                .map(fixture_value)
                .collect::<Vec<_>>()
                .join(",")
        ),
        Value::Context(entries) => format!(
            "{{{}}}",
            entries
                .as_slice()
                .iter()
                .map(|e| format!("{}:{}", e.name, fixture_value(&e.value)))
                .collect::<Vec<_>>()
                .join(",")
        ),
        Value::Function(_) => "function".to_owned(),
    }
}

#[derive(Debug, PartialEq)]
enum Phase {
    Value,
    Compile,
    Ordinary,
    Invalid,
}

struct Attribution<'a> {
    operation: &'a str,
    basis: &'a str,
    cause: &'a str,
    span: [usize; 4],
}

fn run_fixture(name: &str, fixture: &str, count: usize) {
    assert_eq!(fixture.lines().count(), count, "{name}");
    let env = Environment::from_declarations_with_division(
        [],
        DivisionMode::DivRound,
        feelite_decnum::DecimalScale::DEFAULT.get(),
    )
    .unwrap();
    let mut value_mismatches = Vec::new();
    for (index, row) in fixture.lines().enumerate() {
        let location = format!("{name}:{}", index + 1);
        let cells = row.split('\t').collect::<Vec<_>>();
        let (label, source, phase, expected, attribution) = match cells.as_slice() {
            [label, source, "default", expected] => (label, source, Phase::Value, *expected, None),
            [
                label,
                source,
                phase,
                expected,
                operation,
                basis,
                cause,
                start,
                end,
                line,
                column,
            ] => {
                let phase = match *phase {
                    "value" => Phase::Value,
                    "compile" => Phase::Compile,
                    "ordinary" => Phase::Ordinary,
                    "invalid" => Phase::Invalid,
                    _ => panic!("{location}: unknown phase in {row}"),
                };
                let attribution = (phase != Phase::Value).then(|| {
                    assert!(!basis.is_empty(), "{location}: missing basis: {row}");
                    Attribution {
                        operation,
                        basis,
                        cause,
                        span: [start, end, line, column].map(|offset| offset.parse().unwrap()),
                    }
                });
                (label, source, phase, *expected, attribution)
            }
            _ => panic!("{location}: malformed row {row}"),
        };
        let case = format!("{location} {label}: {source}");
        let check = |actual_phase, d: &Diagnostic| {
            assert_eq!(actual_phase, phase, "{case}: {d:?}");
            assert_eq!(d.code.as_ref(), expected, "{case}: {d:?}");
            if let Some(details) = &attribution {
                assert_eq!(
                    [d.operation.as_ref(), d.cause.as_ref()],
                    [details.operation, details.cause],
                    "{case}: {d:?} disagrees with {}",
                    details.basis
                );
                assert_eq!(
                    [d.span.start, d.span.end, d.span.line, d.span.column],
                    details.span,
                    "{case}: {d:?} disagrees with {}",
                    details.basis
                );
            }
        };
        match env.compile(source) {
            Err(d) => check(Phase::Compile, &d),
            Ok(program) => match program
                .evaluate()
                .unwrap_or_else(|error| panic!("{case}: {error:?}"))
            {
                EvaluationOutcome::Value(value) => {
                    assert_eq!(phase, Phase::Value, "{case}: {value:?}");
                    let actual = fixture_value(&value);
                    if actual != expected {
                        value_mismatches
                            .push(format!("{case}: expected {expected:?}, got {actual:?}"));
                    }
                }
                EvaluationOutcome::NullWithError(d) => check(Phase::Ordinary, &d),
                outcome @ EvaluationOutcome::WithWarnings { .. } => panic!("{case}: {outcome:?}"),
                EvaluationOutcome::Invalid { warnings, error } => {
                    assert!(warnings.is_empty(), "{case}: {warnings:?}");
                    check(Phase::Invalid, &error);
                }
                other => panic!("{case}: unexpected evaluation outcome {other:?}"),
            },
        }
    }
    assert!(
        value_mismatches.is_empty(),
        "{}",
        value_mismatches.join("\n")
    );
}

#[test]
fn native_list_value_contract() {
    run_fixture("list_native.tsv", include_str!("list_native.tsv"), 96);
}

#[test]
fn native_string_value_contract() {
    run_fixture("string_native.tsv", include_str!("string_native.tsv"), 69);
}

#[test]
fn native_list_size_and_equality_contract() {
    run_fixture(
        "list_admission_native.tsv",
        include_str!("list_admission_native.tsv"),
        130,
    );
}

#[test]
fn native_string_diagnostics_keep_class_and_attribution() {
    run_fixture(
        "string_diagnostic_native.tsv",
        include_str!("string_diagnostic_native.tsv"),
        59,
    );
}

#[test]
fn context_values_follow_independent_subset_expectations() {
    run_fixture("context_native.tsv", include_str!("context_native.tsv"), 35);
}
