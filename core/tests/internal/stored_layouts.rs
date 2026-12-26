// SPDX-License-Identifier: Apache-2.0
//! The summary stored with a list or context equals the summary of its rows,
//! however the value was built.
use crate::{
    Environment, EvaluationOutcome, Value,
    value::{Kinds, ValueKind, ValueLayout},
};
use std::fs;

fn check(value: &Value, source: &str) {
    let mut layout = ValueLayout::empty();
    match value {
        Value::List(list) => {
            for item in list.as_slice() {
                check(item, source);
                layout.push(item.layout(), item.kind(), None);
            }
        }
        Value::Context(context) => {
            for entry in context.as_slice() {
                check(&entry.value, source);
                let value = &entry.value;
                layout.push(value.layout(), value.kind(), Some(&entry.name));
            }
        }
        _ => return,
    }
    let kinds = |kinds: Kinds| {
        use ValueKind::{Boolean, Context, Function, List, Null, Number, String};
        [Null, Boolean, Number, String, List, Context, Function].map(|kind| kinds.contains(kind))
    };
    let fields = |layout: ValueLayout| {
        let usage = layout.usage;
        (
            (usage.items, usage.bytes, usage.largest_string),
            layout.height,
            (kinds(layout.projection), kinds(layout.child_kinds)),
            layout.contains_function,
        )
    };
    assert_eq!(fields(value.layout()), fields(layout), "{source}");
}

#[test]
fn stored_layout_is_the_layout_of_the_rows() {
    let directory = concat!(env!("CARGO_MANIFEST_DIR"), "/tests/conformance");
    let mut collections = 0;
    for file in fs::read_dir(directory).unwrap() {
        let path = file.unwrap().path();
        if path.is_dir() {
            continue;
        }
        for row in fs::read_to_string(path).unwrap().lines() {
            let fields = row.split('\t').collect::<Vec<_>>();
            let [inputs, source, expected] = fields[..] else {
                panic!("{row}");
            };
            if !expected.starts_with(['=']) {
                continue;
            }
            let inputs = if inputs.is_empty() { "{}" } else { inputs };
            let inputs = Value::from_json(inputs.as_bytes()).unwrap();
            let source = Value::from_json(source.as_bytes()).unwrap();
            let (inputs, source) = (inputs.as_entries().unwrap(), source.as_str().unwrap());
            let environment = Environment::new(inputs.iter().map(|entry| &entry.name)).unwrap();
            let program = environment.compile(source).unwrap();
            let values = inputs
                .iter()
                .map(|entry| (&*entry.name, entry.value.clone()));
            let inputs = environment.prepare_input(values).unwrap();
            let EvaluationOutcome::Value(value) = program.evaluate_prepared(&inputs).unwrap()
            else {
                panic!("{source}");
            };
            collections += usize::from(value.as_list().is_some() || value.as_entries().is_some());
            check(&value, source);
        }
    }
    assert!(collections > 0);
}
