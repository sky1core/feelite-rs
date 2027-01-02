// SPDX-License-Identifier: Apache-2.0
use feelite::{Environment, EvaluationOutcome, Value};

#[test]
fn split_preserves_all_empty_items_for_cr_delimiters() {
    let env = Environment::new(["x"]).unwrap();
    let input = env
        .prepare_input([("x", Value::new_string(&[b'\r'; 4096]).unwrap())])
        .unwrap();
    let evaluate = |pattern| {
        env.compile(&format!(r#"split(x, "{pattern}")"#))
            .unwrap()
            .evaluate_prepared(&input)
    };
    // Including CR in the dot class consumes eight CRs at a time;
    // excluding CR leaves individual CR delimiters. Each delimiter
    // contributes one empty piece, followed by one final empty piece.
    for (pattern, items) in [
        (r"[^\n]{8}|\r", 513),
        (r"[^\n\r]{8}|\r", 4097),
        (r".{8}|\r", 4097),
    ] {
        let EvaluationOutcome::Value(list) = evaluate(pattern).unwrap() else {
            panic!("explicit CR control was refused: {pattern}");
        };
        let expected = format!("[{}]", vec!["\"\""; items].join(","));
        assert_eq!(
            list.to_json(usize::MAX).unwrap(),
            expected.as_bytes(),
            "{pattern}"
        );
    }
}

#[test]
fn splitting_every_byte_of_a_large_input_preserves_every_field() {
    let env = Environment::new(["x"]).unwrap();
    let input = env
        .prepare_input([("x", Value::new_string(&vec![b'x'; 64000]).unwrap())])
        .unwrap();
    let value = env
        .compile(r#"split(x,"x")"#)
        .unwrap()
        .evaluate_prepared_value(&input)
        .unwrap();
    let parts = value.as_list().unwrap();
    assert_eq!(parts.len(), 64001);
    assert!(parts.iter().all(|p| p.as_str() == Some("")));
}
