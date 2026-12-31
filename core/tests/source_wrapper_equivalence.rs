use feelite::{Diagnostic, EvaluationOutcome, Value, compile};

type DiagnosticKind = (std::borrow::Cow<'static, str>, String, Box<str>);
type Observation = (Option<Vec<u8>>, Vec<DiagnosticKind>, Option<DiagnosticKind>);

fn diagnostic(d: Diagnostic) -> DiagnosticKind {
    (d.code, d.message.into_string(), d.cause)
}
fn inspect(expr: &str) -> Observation {
    let program = compile(expr).unwrap_or_else(|err| panic!("{expr}: {err:?}"));
    match program.evaluate() {
        Ok(EvaluationOutcome::Value(v)) => (Some(v.to_json(usize::MAX).unwrap()), Vec::new(), None),
        Ok(EvaluationOutcome::NullWithError(error)) => (
            Some(Value::Null.to_json(usize::MAX).unwrap()),
            Vec::new(),
            Some(diagnostic(error)),
        ),
        Ok(EvaluationOutcome::WithWarnings {
            value: v,
            warnings,
            error,
        }) => (
            Some(v.to_json(usize::MAX).unwrap()),
            warnings.into_iter().map(diagnostic).collect(),
            error.map(diagnostic),
        ),
        Ok(EvaluationOutcome::Invalid { warnings, error }) => (
            None,
            warnings.into_iter().map(diagnostic).collect(),
            Some(diagnostic(error)),
        ),
        _ => panic!("{expr}: unexpected evaluate outcome"),
    }
}

// Non-null scalar iteration sources are unsupported. Range bounds and filter
// indexes must be integers. Division by zero in an evaluated body produces a diagnostic.
#[test]
fn wrappers_share_values_and_diagnostics_in_both_modes() {
    for (without, with, expected, issue) in [
        (
            "for x in [2,-4,7] return x*x",
            "for x in id([2,-4,7]) return id(x)*x",
            "[4,16,49]",
            "",
        ),
        (
            "for x in 1..3 return x+x",
            "for x in id(1)..id(3) return id(x)+x",
            "[2,4,6]",
            "",
        ),
        (
            "some x in [1,2,3] satisfies x=2",
            "some x in id([1,2,3]) satisfies p(x)",
            "true",
            "",
        ),
        (
            "every x in [1,2,3] satisfies x=2",
            "every x in id([1,2,3]) satisfies p(x)",
            "false",
            "",
        ),
        (
            "some x in [] satisfies x=2",
            "some x in id([]) satisfies p(x)",
            "false",
            "",
        ),
        (
            "every x in [] satisfies x=2",
            "every x in id([]) satisfies p(x)",
            "true",
            "",
        ),
        (
            "[0,6,-2,4][item>1]",
            "id([0,6,-2,4])[id(item)>1]",
            "[6,4]",
            "",
        ),
        ("[1,2,3][-1]", "id([1,2,3])[id(-1)]", "3", ""),
        (
            "(for x in [1,2] return x)[1]",
            "(for x in id([1,2]) return id(x))[id(1)]",
            "1",
            "",
        ),
        ("null[1/0]", "id(null)[id(1/0)]", "null", ""),
        (
            "for x in 3 return x",
            "for x in id(3) return x",
            "invalid",
            "SUBSET_UNSUPPORTED",
        ),
        (
            "for x in 1..2.5 return x",
            "for x in 1..id(2.5) return x",
            "invalid",
            "SUBSET_UNSUPPORTED",
        ),
        (
            "[1][1.5]",
            "id([1])[id(1.5)]",
            "invalid",
            "SUBSET_UNSUPPORTED",
        ),
        ("[1][item+-null]", "[1][id(item)+-null]", "[]", ""),
        (
            "for x in [null] return -x",
            "for x in [null] return -id(x)",
            "[null]",
            "",
        ),
        (
            "for x in [null,0] return (if x=null then -null else 1/x)",
            "for x in [null,0] return (if id(x)=null then -id(null) else 1/id(x))",
            "null",
            "DIVISION_BY_ZERO",
        ),
    ] {
        let fast = format!("{{id:function(t)t,p:function(t)t=2,r:{without}}}.r");
        let resumable = format!("{{id:function(t)t,p:function(t)t=2,r:{with}}}.r");
        let direct = inspect(&fast);
        let explicit = inspect(&resumable);
        assert_eq!(direct, explicit, "{without} vs {with}");
        let expected_json = (expected != "invalid").then_some(expected.as_bytes());
        assert_eq!(direct.0.as_deref(), expected_json, "{without}");
        assert_eq!(
            direct.2.as_ref().map_or("", |d| d.0.as_ref()),
            issue,
            "{without}"
        );
    }
}
