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
        assert_eq!(actual.to_json().unwrap(), expected.as_bytes(), "{source}");
    }
}

#[test]
fn operator_domain_failures_preserve_diagnostics() {
    for (source, expected, operation) in [
        ("6 > false", "TYPE_MISMATCH", ">"),
        ("{a:true}.b", "MISSING_FIELD", "."),
    ] {
        let outcome = compile(source).unwrap().evaluate().unwrap();
        assert!(
            matches!(&outcome, EvaluationOutcome::NullWithError(error)
                if error.code == expected && error.operation.as_ref() == operation),
            "{source}: {outcome:?}"
        );
    }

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
    assert_eq!(value.to_json().unwrap(), b"1");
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
        assert_eq!(actual.to_json().unwrap(), expected.as_bytes(), "{source}");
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
        assert_eq!(actual.to_json().unwrap(), expected.as_bytes(), "{source}");
    }
}

#[test]
fn coincides_compares_distinct_points_by_value() {
    for (source, expected) in [
        ("coincides(1,2)", "false"),
        ("coincides(2,2.00)", "true"),
        (r#"coincides("a\u0000","a")"#, "false"),
        (r#"coincides("a\u0000","a\u0000")"#, "true"),
    ] {
        let actual = compile(source).unwrap().evaluate_value().unwrap();
        assert_eq!(actual.to_json().unwrap(), expected.as_bytes(), "{source}");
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

// Only singleton lists can be unwrapped for comparison.
#[test]
fn comparison_conversion_requires_a_single_element() {
    for (source, operation) in [("[1,2] = 1", "="), ("1 = [1,2]", "="), ("[1,2] < 3", "<")] {
        let outcome = compile(source).unwrap().evaluate().unwrap();
        assert!(
            matches!(&outcome, EvaluationOutcome::NullWithError(error)
                if error.code == "TYPE_MISMATCH" && error.operation.as_ref() == operation),
            "{source}: {outcome:?}"
        );
    }
    let value = compile("[1] = 1").unwrap().evaluate_value().unwrap();
    assert_eq!(value.to_json().unwrap(), b"true");
}
