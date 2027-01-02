// SPDX-License-Identifier: Apache-2.0
//! A value is its content. Every operation gives the same outcome for a value
//! that another operation built and for the literal with the same content.
use feelite::{EvaluationOutcome, compile};

const LISTS: [(&str, &str); 45] = [
    ("[]", "remove([1], 1)"),
    ("[]", "[1, \"a\"][item = null]"),
    ("[]", "split(\"\", \",\")"),
    ("[1, 2, 3]", "append([1, 2], 3)"),
    ("[1, \"a\"]", "append([1], \"a\")"),
    ("[1, null]", "append([1], null)"),
    ("[[1]]", "append([], [1])"),
    ("[1, 2, 3]", "concatenate([1], [2, 3])"),
    ("[1, \"a\", true]", "concatenate([1], [\"a\", true])"),
    ("[[1], {a: 1}]", "concatenate([[1]], [{a: 1}])"),
    ("[2, 1, 3]", "insert before([1, 3], 1, 2)"),
    ("[1, \"a\", 3]", "insert before([1, 3], 2, \"a\")"),
    ("[1, {a: 2}, 3]", "insert before([1, 3], 2, {a: 2})"),
    ("[1, 3]", "remove([1, \"a\", 3], 2)"),
    ("[\"a\"]", "remove([1, \"a\"], 1)"),
    ("[{a: 1}, {a: 2}]", "remove([{a: 1}, 5, {a: 2}], 2)"),
    ("[3, 2, 1]", "reverse([1, 2, 3])"),
    ("[\"b\", 1]", "reverse([1, \"b\"])"),
    ("[2, 3]", "sublist([1, 2, 3], 2)"),
    ("[2]", "sublist([\"a\", 2, null], 2, 1)"),
    ("[null, true]", "sublist([\"a\", null, true], -2)"),
    ("[9, 2]", "list replace([1, 2], 1, 9)"),
    ("[\"a\", 2]", "list replace([1, 2], 1, \"a\")"),
    ("[1, 2]", "list replace([\"a\", 2], 1, 1)"),
    ("[1, [2]]", "list replace([1, 2], 2, [2])"),
    ("[1, {a: 2}]", "list replace([1, 2], 2, {a: 2})"),
    ("[{a: 1}, {a: 2}]", "list replace([{a: 1}, 2], 2, {a: 2})"),
    ("[true, false]", "list replace([true, 1], 2, false)"),
    ("[1, null]", "list replace([1, 2], 2, null)"),
    ("[1, 2, \"a\"]", "union([1, 2], [2, \"a\"])"),
    ("[1, 2]", "distinct values([1, 2, 1])"),
    ("[\"a\", 1]", "distinct values([\"a\", 1, \"a\"])"),
    ("[1, 2, 3]", "flatten([1, [2, [3]]])"),
    ("[\"a\", true]", "flatten([[\"a\"], [[true]]])"),
    ("[1, 2]", "[1, \"a\", 2][item instance of number]"),
    ("[2, 3]", "[1, 2, 3][item > 1]"),
    ("[2, 4]", "for x in [1, 2] return x * 2"),
    ("[\"1\", \"2\"]", "for x in [1, 2] return string(x)"),
    (
        "[1, \"a\"]",
        "for x in [true, false] return if x then 1 else \"a\"",
    ),
    ("[[1], [2]]", "for x in 1..2 return [x]"),
    ("[{a: 1}, {a: 2}]", "for x in 1..2 return {a: x}"),
    ("[1, null]", "[{a: 1}, {b: 1}].a"),
    ("[\"a\", \"b\"]", "split(\"a,b\", \",\")"),
    ("[{key: \"a\", value: 1}]", "get entries({a: 1})"),
    ("[1, 2]", "index of([\"a\", \"a\"], \"a\")"),
];

const CONTEXTS: [(&str, &str); 13] = [
    ("{a: 1, b: 2}", "context put({a: 1}, \"b\", 2)"),
    ("{a: \"x\"}", "context put({a: 1}, \"a\", \"x\")"),
    ("{a: [1]}", "context put({a: 1}, \"a\", [1])"),
    (
        "{a: {b: \"x\"}}",
        "context put({a: {b: 1}}, [\"a\", \"b\"], \"x\")",
    ),
    (
        "{a: {b: 1, c: [2]}}",
        "context put({a: {b: 1}}, [\"a\", \"c\"], [2])",
    ),
    ("{a: 1, b: \"x\"}", "context merge([{a: 1}, {b: \"x\"}])"),
    ("{a: {b: 1}}", "context merge([{a: 1}, {a: {b: 1}}])"),
    (
        "{a: 1, b: [1]}",
        "context([{key: \"a\", value: 1}, {key: \"b\", value: [1]}])",
    ),
    ("{a: null}", "context([{key: \"a\", value: null}])"),
    ("{a: 1}", "[{a: 1}, {a: 2}][1]"),
    ("{a: [\"x\"]}", "{c: {a: [\"x\"]}}.c"),
    ("{a: 1}", "if true then {a: 1} else null"),
    ("{}", "context([])"),
];

const LIST_USES: [&str; 40] = [
    "V",
    "V = L",
    "V != L",
    "V = [1, 2]",
    "[V] = [L]",
    "V[1]",
    "V[-1]",
    "V[item = 1]",
    "V[item != null]",
    "V[item.a = 1]",
    "V.a",
    "[V, 1].a",
    "for x in V return [x]",
    "for x in V return x + 1",
    "some x in V satisfies x = 1",
    "every x in V satisfies x != null",
    "1 in V",
    "\"a\" in V",
    "count(V)",
    "sum(V)",
    "min(V)",
    "max(V)",
    "mean(V)",
    "median(V)",
    "product(V)",
    "stddev(V)",
    "mode(V)",
    "all(V)",
    "any(V)",
    "string join(V)",
    "string join(V, \"-\")",
    "string(V)",
    "list contains(V, 1)",
    "index of(V, \"a\")",
    "flatten(V)",
    "distinct values(V)",
    "union(V, [true])",
    "context(V)",
    "context merge(V)",
    "string join(append(V, \"z\"))",
];

const CONTEXT_USES: [&str; 14] = [
    "V",
    "V = L",
    "V != {a: 1}",
    "V.a",
    "V.a.b",
    "[V].a",
    "[V, {a: 1}].a",
    "[V][item.a = 1]",
    "get value(V, \"a\")",
    "get entries(V)",
    "sum(get entries(V).value)",
    "string(V)",
    "context put(V, \"a\", 7)",
    "context merge([V, {z: 1}])",
];

fn outcome(value: &str, literal: &str, use_: &str) -> String {
    let source = use_
        .replace('V', &format!("({value})"))
        .replace('L', &format!("({literal})"));
    let program = match compile(&source) {
        Ok(program) => program,
        Err(error) => return format!("refused {}", error.code),
    };
    match program.evaluate().unwrap() {
        EvaluationOutcome::Value(value) => {
            String::from_utf8(value.to_json(usize::MAX).unwrap()).unwrap()
        }
        EvaluationOutcome::NullWithError(error) => {
            format!("{} {} {}", error.code, error.operation, error.message)
        }
        EvaluationOutcome::Invalid { error, .. } => {
            format!(
                "invalid {} {} {}",
                error.code, error.operation, error.message
            )
        }
        outcome => panic!("{source}: {outcome:?}"),
    }
}

fn check(pairs: &[(&str, &str)], uses: &[&str]) {
    let mut failures = Vec::new();
    for (literal, built) in pairs {
        let same = outcome(built, literal, "V = L");
        if same != "true" {
            failures.push(format!("{built} = {literal}: {same}"));
        }
        for use_ in uses {
            let required = outcome(literal, literal, use_);
            let actual = outcome(built, literal, use_);
            if actual != required {
                failures.push(format!(
                    "{use_} of {built}: {actual}, but of {literal}: {required}"
                ));
            }
        }
    }
    assert!(
        failures.is_empty(),
        "{}\n{}",
        failures.len(),
        failures.join("\n")
    );
}

#[test]
fn a_built_list_behaves_as_the_literal() {
    check(&LISTS, &LIST_USES);
}

#[test]
fn a_built_context_behaves_as_the_literal() {
    check(&CONTEXTS, &CONTEXT_USES);
}
