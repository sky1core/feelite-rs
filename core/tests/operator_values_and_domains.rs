// SPDX-License-Identifier: Apache-2.0
use feelite::{EvaluationOutcome, compile};

#[test]
fn operators_preserve_text_numeric_and_member_values() {
    for (source, expected) in [
        (r#""é" + "猫""#, r#""é猫""#),
        ("-(3)", "-3"),
        ("6 > 2", "true"),
        ("6 + 2", "8"),
        ("6 - 2", "4"),
        ("6 * 2", "12"),
        ("6 / 2", "3"),
        ("[{a:true},{}].a", "[true,null]"),
        ("2 in [1,2]", "true"),
    ] {
        let actual = compile(source).unwrap().evaluate_value().unwrap();
        assert_eq!(
            actual.to_json(usize::MAX).unwrap(),
            expected.as_bytes(),
            "{source}"
        );
    }
}

#[test]
fn member_reads_propagate_null_through_chains_and_filters() {
    for (source, expected) in [
        ("{a:true}.b", "null"),
        ("{a: null}.a.b", "null"),
        ("{a: 1}.b.c", "null"),
        (
            r#"[{name:"keep"},{},null][item.name = "keep"]"#,
            r#"[{"name":"keep"}]"#,
        ),
    ] {
        let outcome = compile(source).unwrap().evaluate().unwrap();
        let EvaluationOutcome::Value(value) = outcome else {
            panic!("{source}: {outcome:?}");
        };
        assert_eq!(
            value.to_json(usize::MAX).unwrap(),
            expected.as_bytes(),
            "{source}"
        );
    }
}

#[test]
fn instance_of_binds_tighter_than_arithmetic_and_comparison() {
    for (source, expected) in [
        ("true = 1 instance of number", "true"),
        ("1 instance of number = true", "true"),
        ("(1 + 2) instance of number", "true"),
        ("(-1) instance of number", "true"),
        ("[2][1] instance of number", "true"),
        ("{a:1}.a instance of number", "true"),
        ("1 instance of number instance of boolean", "true"),
        ("1 instance of string or 1 instance of number", "true"),
    ] {
        let actual = compile(source).unwrap().evaluate_value().unwrap();
        assert_eq!(
            actual.to_json(usize::MAX).unwrap(),
            expected.as_bytes(),
            "{source}"
        );
    }
    for (source, operation) in [
        ("1 + 2 instance of number", "+"),
        ("6 / 2 instance of number", "/"),
        ("2 ** 2 instance of number", "**"),
        ("-1 instance of number", "-"),
        (r#""a" + "b" instance of string"#, "+"),
        ("1 < 2 instance of boolean", "<"),
        ("[7][-1 instance of number]", "-"),
    ] {
        let outcome = compile(source).unwrap().evaluate().unwrap();
        assert!(
            matches!(&outcome, EvaluationOutcome::NullWithError(error)
                if error.code == "TYPE_MISMATCH" && error.operation.as_ref() == operation),
            "{source}: {outcome:?}"
        );
    }
    let outcome = compile("1 in [1] instance of boolean")
        .unwrap()
        .evaluate()
        .unwrap();
    assert!(
        matches!(&outcome, EvaluationOutcome::Invalid { error, .. }
            if error.code == "SUBSET_UNSUPPORTED" && error.operation.as_ref() == "in"),
        "{outcome:?}"
    );
}

#[test]
fn operator_domain_failures_preserve_diagnostics() {
    let outcome = compile("6 > false").unwrap().evaluate().unwrap();
    assert!(
        matches!(&outcome, EvaluationOutcome::NullWithError(error)
            if error.code == "TYPE_MISMATCH" && error.operation.as_ref() == ">"),
        "6 > false: {outcome:?}"
    );

    let outcome = compile("true in [1,2]").unwrap().evaluate().unwrap();
    assert!(
        matches!(&outcome, EvaluationOutcome::Invalid { error, .. }
            if error.code == "SUBSET_UNSUPPORTED" && error.operation.as_ref() == "in"),
        "{outcome:?}"
    );
}

#[test]
fn number_conversion_rejects_incomplete_decimal_and_preserves_valid_value() {
    let outcome = compile(r#"number("1.")"#).unwrap().evaluate().unwrap();
    assert!(
        matches!(&outcome, EvaluationOutcome::NullWithError(error)
            if error.code == "INVALID_ARGUMENT" && error.operation.as_ref() == "number"),
        "{outcome:?}"
    );

    let value = compile(r#"number("1")"#).unwrap().evaluate_value().unwrap();
    assert_eq!(value.to_json(usize::MAX).unwrap(), b"1");
}

#[test]
fn structural_equality_requires_equal_list_lengths() {
    for (source, expected) in [
        ("[1] = [1,2]", "false"),
        ("[1,2] != [1]", "true"),
        ("list contains([[1,2]],[1])", "false"),
        ("index of([[1,2],[1],[1,2]],[1])", "[2]"),
    ] {
        let actual = compile(source).unwrap().evaluate_value().unwrap();
        assert_eq!(
            actual.to_json(usize::MAX).unwrap(),
            expected.as_bytes(),
            "{source}"
        );
    }
}

#[test]
fn structural_equality_resumes_outer_siblings_after_inner_frame() {
    for (source, expected) in [
        ("[[1,2],3] = [[1,2],4]", "false"),
        ("{a:[1,2],b:3} = {a:[1,2],b:4}", "false"),
        ("list contains([[[1,2],3]],[[1,2],4])", "false"),
    ] {
        let actual = compile(source).unwrap().evaluate_value().unwrap();
        assert_eq!(
            actual.to_json(usize::MAX).unwrap(),
            expected.as_bytes(),
            "{source}"
        );
    }
}

#[test]
fn point_relations_compare_every_code_point() {
    for (source, expected) in [
        (r#"before("a","a\u0000")"#, "true"),
        (r#"after("a\u0000","a")"#, "true"),
        (r#"before("a\u0000","a")"#, "false"),
        (r#"after("a","a\u0000")"#, "false"),
        ("coincides(1,2)", "false"),
        ("coincides(2,2.00)", "true"),
        (r#"coincides("a\u0000","a")"#, "false"),
        (r#"coincides("a\u0000","a\u0000")"#, "true"),
    ] {
        let actual = compile(source).unwrap().evaluate_value().unwrap();
        assert_eq!(
            actual.to_json(usize::MAX).unwrap(),
            expected.as_bytes(),
            "{source}"
        );
    }
}

// Point relations require two non-null operands.
#[test]
fn point_relations_reject_null_in_either_operand() {
    for name in ["before", "after", "coincides"] {
        for args in ["null,1", "1,null", "null,null"] {
            let source = format!("{name}({args})");
            let outcome = compile(&source).unwrap().evaluate().unwrap();
            assert!(
                matches!(&outcome, EvaluationOutcome::NullWithError(error)
                    if error.code == "INVALID_ARGUMENT" && error.operation.as_ref() == name),
                "{source}: {outcome:?}"
            );
        }
    }
}

#[test]
fn comparison_rejects_list_operands_paired_with_numbers() {
    for (source, operation) in [
        ("[1,2] = 1", "="),
        ("1 = [1,2]", "="),
        ("[1,2] < 3", "<"),
        ("[1] = 1", "="),
    ] {
        let outcome = compile(source).unwrap().evaluate().unwrap();
        assert!(
            matches!(&outcome, EvaluationOutcome::NullWithError(error)
                if error.code == "TYPE_MISMATCH" && error.operation.as_ref() == operation),
            "{source}: {outcome:?}"
        );
    }
}

#[test]
fn operators_use_singleton_lists_as_lists() {
    for (source, operation) in [
        ("[10]+10", "+"),
        ("10+[10]", "+"),
        ("[10]+[10]", "+"),
        ("[10]-10", "-"),
        ("[10]*10", "*"),
        ("[10]/[10]", "/"),
        ("[10]**2", "**"),
        ("-[5]", "-"),
        ("-[null]", "-"),
        (r#""a"+["b"]"#, "+"),
        ("[5]<6", "<"),
        ("[5]<=6", "<="),
        ("6>[5]", ">"),
        ("6>=[5]", ">="),
        ("[100]=100", "="),
        ("[1]!=1", "!="),
        ("[[1]]=[1]", "="),
        ("[[1,2]]=[1]", "="),
        ("null*[10]", "*"),
    ] {
        let outcome = compile(source).unwrap().evaluate().unwrap();
        assert!(
            matches!(&outcome, EvaluationOutcome::NullWithError(error)
                if error.code == "TYPE_MISMATCH" && error.operation.as_ref() == operation),
            "{source}: {outcome:?}"
        );
    }
    for (source, expected) in [
        ("[1]=null", "false"),
        ("[1]=[1]", "true"),
        ("[1.0]=[1]", "true"),
        ("[[1,2]]=[1,2]", "false"),
    ] {
        let actual = compile(source).unwrap().evaluate_value().unwrap();
        assert_eq!(
            actual.to_json(usize::MAX).unwrap(),
            expected.as_bytes(),
            "{source}"
        );
    }
}

#[derive(Clone, Copy, PartialEq, Debug)]
enum Kind {
    Null,
    Boolean,
    Number,
    Text,
    List,
    Context,
}

// Tables 53, 55, 57-61 and 63. An operator takes null only beside an operand
// that has an overload.
#[test]
fn every_pair_of_operand_kinds_has_one_outcome() {
    use Kind::*;
    let operands = [
        (Null, "null"),
        (Boolean, "true"),
        (Number, "2"),
        (Text, r#""a""#),
        (List, "[]"),
        (List, "[2]"),
        (List, r#"["a"]"#),
        (List, "[null]"),
        (List, "[2,2]"),
        (Context, "{}"),
        (Context, "{a:2}"),
    ];
    let numeric = |left, right| {
        [left, right]
            .iter()
            .all(|kind| matches!(kind, Number | Null))
    };
    let text = |left, right| [left, right].iter().all(|kind| matches!(kind, Text | Null));
    for (left, left_source) in operands {
        for (right, right_source) in operands {
            let null = left == Null || right == Null;
            for operation in ["+", "-", "*", "/", "**", "<", "<=", ">", ">=", "=", "!="] {
                let source = format!("{left_source} {operation} {right_source}");
                let expected = match operation {
                    "=" | "!=" if null => Some(((left == right) == (operation == "=")).to_string()),
                    "=" | "!=" if left == right => continue,
                    "=" | "!=" => None,
                    "+" | "<" | "<=" | ">" | ">=" if text(left, right) || numeric(left, right) => {
                        match (null, operation) {
                            (true, "<=" | ">=") if left == right => Some("true".to_owned()),
                            (true, _) => Some("null".to_owned()),
                            (false, _) => continue,
                        }
                    }
                    "-" | "*" | "/" | "**" if numeric(left, right) => {
                        if !null {
                            continue;
                        }
                        Some("null".to_owned())
                    }
                    _ => None,
                };
                let outcome = compile(&source).unwrap().evaluate().unwrap();
                let matched = match &expected {
                    Some(value) => matches!(&outcome, EvaluationOutcome::Value(actual)
                        if actual.to_json(usize::MAX).unwrap() == value.as_bytes()),
                    None => matches!(&outcome, EvaluationOutcome::NullWithError(error)
                        if error.code == "TYPE_MISMATCH" && error.operation.as_ref() == operation),
                };
                assert!(matched, "{source}: {outcome:?}, expected {expected:?}");
            }
        }
        let source = format!("-({left_source})");
        let outcome = compile(&source).unwrap().evaluate().unwrap();
        let matched = match left {
            Null | Number => matches!(&outcome, EvaluationOutcome::Value(_)),
            _ => matches!(&outcome, EvaluationOutcome::NullWithError(error)
                if error.code == "TYPE_MISMATCH" && error.operation.as_ref() == "-"),
        };
        assert!(matched, "{source}: {outcome:?}");
    }
}

#[test]
fn context_equality_compares_values_in_key_order() {
    for source in [
        r#"{a:1,b:1}={a:"x",b:2}"#,
        r#"{b:1,a:1}={a:"x",b:2}"#,
        r#"{a:1,b:1}={b:2,a:"x"}"#,
        r#"[{b:1,a:1}]!=[{b:2,a:"x"}]"#,
    ] {
        let outcome = compile(source).unwrap().evaluate().unwrap();
        assert!(
            matches!(&outcome, EvaluationOutcome::NullWithError(error) if error.code == "TYPE_MISMATCH"),
            "{source}: {outcome:?}"
        );
    }
    for (source, expected) in [
        (r#"{z:1,a:1}={z:"x",a:2}"#, "false"),
        (r#"{a:1,z:1}={a:2,z:"x"}"#, "false"),
        (r#"{a:1,b:1}={a:"x",c:2}"#, "false"),
        (r#"{a:1,b:1}={a:"x"}"#, "false"),
        ("{a:1,b:2}={b:2,a:1}", "true"),
    ] {
        let actual = compile(source).unwrap().evaluate_value().unwrap();
        assert_eq!(
            actual.to_json(usize::MAX).unwrap(),
            expected.as_bytes(),
            "{source}"
        );
    }
}
