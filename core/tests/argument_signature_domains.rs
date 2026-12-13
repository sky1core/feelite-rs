// SPDX-License-Identifier: Apache-2.0
use feelite::{EvaluationOutcome, compile};

// The argument must have the required element type. A one-item list of lists is not unwrapped,
// even when its inner element type is valid.
#[test]
fn nested_boolean_argument_checks_the_inner_element_domain_before_unwrap() {
    for (wrong, valid, operation) in [
        ("all([[1]])", "all([[true]])", "all"),
        ("any([[1]])", "any([[true]])", "any"),
    ] {
        let wrong = compile(wrong).unwrap().evaluate().unwrap();
        assert!(matches!(wrong, EvaluationOutcome::NullWithError(ref d)
            if d.code == "TYPE_MISMATCH" && d.operation.as_ref() == operation));
        let valid = compile(valid).unwrap().evaluate().unwrap();
        assert!(matches!(valid, EvaluationOutcome::Invalid { ref error, .. }
            if error.code == "SUBSET_UNSUPPORTED" && error.operation.as_ref() == operation));
    }
}

// Entry and merge functions bind lists of contexts before interpreting their contents. A
// numeric row is a signature type error.
#[test]
fn context_list_signatures_reject_noncontext_elements_before_processing() {
    for (source, operation) in [
        ("context([1])", "context"),
        ("context merge([1])", "context merge"),
    ] {
        let result = compile(source).unwrap().evaluate().unwrap();
        assert!(matches!(result, EvaluationOutcome::NullWithError(ref d)
            if d.code == "TYPE_MISMATCH" && d.operation.as_ref() == operation));
    }
}
