// SPDX-License-Identifier: Apache-2.0
//! Each row of `conformance/*.tsv` holds the input context, a source text and
//! the required outcome:
//! `=JSON` a value, `!CODE span operation` null with an error diagnostic,
//! `!?CODE span operation` an invalid outcome, `!!CODE span` a refused source,
//! whose diagnostic has no operation.
//! `*` stands for a span of a refused source that the row leaves open.
//! `conformance/division/*.tsv` puts the meaning of `/` and the automatic scale
//! before the input context.
use feelite::{
    Declaration, Diagnostic, DivisionMode, Environment, EvaluationOutcome, Shape, Value,
};
use std::{fs, path::Path};

fn issue(mark: &str, error: &Diagnostic) -> String {
    let (from, to) = (error.span.start, error.span.end);
    let place = format!("{mark}{} {from}..{to}", error.code);
    if error.operation.is_empty() {
        place
    } else {
        format!("{place} {}", error.operation)
    }
}

fn observe(division: Option<(DivisionMode, i32)>, inputs: &str, source: &str) -> String {
    let inputs = if inputs.is_empty() { "{}" } else { inputs };
    let inputs = Value::from_json(inputs.as_bytes()).expect("input context");
    let inputs = inputs.as_entries().expect("input context");
    let names = inputs.iter().map(|entry| &entry.name);
    let environment = match division {
        None => Environment::new(names),
        Some((mode, scale)) => Environment::from_declarations_with_division(
            names.map(|name| Declaration::new(name.clone(), Shape::any())),
            mode,
            scale,
        ),
    }
    .unwrap();
    let program = match environment.compile(source) {
        Ok(program) => program,
        Err(error) => return issue("!!", &error),
    };
    let values = inputs
        .iter()
        .map(|entry| (entry.name.as_ref(), entry.value.clone()));
    let prepared = environment.prepare_input(values).unwrap();
    match program.evaluate_prepared(&prepared) {
        Ok(EvaluationOutcome::Value(value)) => {
            let json = value.to_json(usize::MAX).unwrap();
            Value::from_json(&json).expect(source);
            format!("={}", String::from_utf8(json).unwrap())
        }
        Ok(EvaluationOutcome::NullWithError(error)) => issue("!", &error),
        Ok(EvaluationOutcome::Invalid { error, .. }) => issue("!?", &error),
        outcome => format!("{outcome:?}"),
    }
}

fn division(mode: &str, scale: &str) -> (DivisionMode, i32) {
    let mode = match mode {
        "exact" => DivisionMode::Div,
        "round" => DivisionMode::DivRound,
        "floor" => DivisionMode::Floor,
        "ceil" => DivisionMode::Ceil,
        other => panic!("division mode {other}"),
    };
    (mode, scale.parse().expect("scale"))
}

fn check_tables(directory: &str) {
    let directory = Path::new(env!("CARGO_MANIFEST_DIR")).join(directory);
    let mut failures = Vec::new();
    let mut rows = 0;
    for file in fs::read_dir(directory).unwrap() {
        let path = file.unwrap().path();
        if path.is_dir() {
            continue;
        }
        let text = fs::read_to_string(&path).unwrap();
        for (index, row) in text.lines().enumerate() {
            let fields = row.split('\t').collect::<Vec<_>>();
            let (options, inputs, source, expected) = match fields[..] {
                [inputs, source, expected] => (None, inputs, source, expected),
                [mode, scale, inputs, source, expected] => {
                    (Some(division(mode, scale)), inputs, source, expected)
                }
                _ => panic!("{}:{}: {row:?}", path.display(), index + 1),
            };
            let source = Value::from_json(source.as_bytes()).expect("source string");
            let source = source.as_str().expect("source string");
            let actual = observe(options, inputs, source);
            rows += 1;
            let unplaced = expected.strip_suffix(" *");
            let agrees = match unplaced.filter(|code| code.starts_with("!!")) {
                Some(code) => actual
                    .rsplit_once(' ')
                    .is_some_and(|(found, _)| found == code),
                None => actual == expected,
            };
            if !agrees {
                failures.push(format!(
                    "{}:{} {options:?} {source:?} with {inputs}\n  required {expected}\n  actual   {actual}",
                    path.file_name().unwrap().display(),
                    index + 1
                ));
            }
        }
    }
    assert!(rows > 0);
    assert!(
        failures.is_empty(),
        "{} of {rows} rows\n{}",
        failures.len(),
        failures.join("\n")
    );
}

#[test]
fn every_row_has_the_required_outcome() {
    check_tables("tests/conformance");
}

#[test]
fn every_division_option_has_the_required_outcome() {
    check_tables("tests/conformance/division");
}
