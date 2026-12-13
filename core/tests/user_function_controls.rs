// SPDX-License-Identifier: Apache-2.0
#[path = "support/rounded_slash.rs"]
mod rounded_slash;
use feelite::{EvaluationOutcome, Value};
use rounded_slash::compile_rounded as compile;

// A chain far deeper than the default call limit produces a resource error
// without a partial result.
#[test]
fn chain_far_past_the_default_call_depth_is_refused() {
    let mut source = "{f0:function() 1".to_owned();
    for i in 1..2000 {
        source.push_str(&format!(", f{i}:function() f{}()", i - 1));
    }
    source.push_str(", result:f1999()}.result");
    assert!(matches!(
        compile(&source).unwrap().evaluate(),
        Err(feelite::RuntimeFailure::Diagnostic(error)) if error.code == "RESOURCE_LIMIT"
    ));
}

// The call depth limit counts only active calls.
#[test]
fn completed_source_calls_release_depth_slots() {
    let evaluate = |source: &str, max_call_depth| {
        compile(source).unwrap().evaluate_with_options(
            None,
            &feelite::EvaluationContext::new(),
            feelite::EvaluationOptions {
                max_call_depth,
                ..Default::default()
            },
        )
    };
    let one = |outcome| {
        matches!(
            outcome,
            Ok(EvaluationOutcome::Value(Value::Number(n))) if n.to_decimal_text(8).unwrap() == "1"
        )
    };
    let mut sequential = "{f:function() 1".to_owned();
    for i in 0..48 {
        sequential.push_str(&format!(", x{i}:f()"));
    }
    sequential.push_str("}.x47");
    assert!(one(evaluate(&sequential, 16)));
    let nested_after_return = "{f:function() 1, g:function() f(), x:f(), y:g()}.y";
    assert!(one(evaluate(nested_after_return, 0)));
}

// A chain within the default limits evaluates to its value. Exceeding the
// limits produces a resource error.
#[test]
fn non_tail_call_chain_preserves_numeric_continuations() {
    for depth in 1..10_000 {
        let mut source = "{f0:function() 1".to_owned();
        for i in 1..depth {
            source.push_str(&format!(", f{i}:function() 1+f{}()", i - 1));
        }
        source.push_str(&format!(", result:f{}()}}.result", depth - 1));
        match compile(&source).unwrap().evaluate() {
            Ok(EvaluationOutcome::Value(Value::Number(number))) => {
                assert_eq!(number.to_decimal_text(16).unwrap(), depth.to_string());
            }
            Err(feelite::RuntimeFailure::Diagnostic(error)) if error.code == "RESOURCE_LIMIT" => {
                assert!(depth > 64, "first resource limit at depth {depth}");
                return;
            }
            other => panic!("depth {depth}: {other:?}"),
        }
    }
    panic!("no resource limit below depth 10,000");
}

// Exceeding the active call depth produces a resource error.
#[test]
fn nested_source_calls_keep_evaluation_off_the_native_stack() {
    for shape in ["negative", "context", "sum"] {
        let chain = |depth| {
            let mut source = "{f0:function()1".to_owned();
            for j in 1..depth {
                let mut expression = format!("f{}()", j - 1);
                for _ in 0..24 {
                    expression = match shape {
                        "negative" => format!("-({expression})"),
                        "context" => format!("{{a:{expression}}}.a"),
                        _ => format!("1+({expression})"),
                    };
                }
                source.push_str(&format!(",f{j}:function(){expression}"));
            }
            source.push_str(&format!(",r:f{}()}}.r", depth - 1));
            source
        };
        // A chain within the default limits evaluates to its value. Exceeding
        // the limits produces a resource error. The sum adds 24 per non-leaf call.
        let refused = (1..10_000).find(|&depth| match compile(&chain(depth)).unwrap().evaluate() {
            Ok(EvaluationOutcome::Value(Value::Number(number))) => {
                let expected = if shape == "sum" {
                    1 + (depth - 1) * 24
                } else {
                    1
                };
                assert_eq!(
                    number.to_decimal_text(16).unwrap(),
                    expected.to_string(),
                    "{shape} at depth {depth}"
                );
                false
            }
            Err(feelite::RuntimeFailure::Diagnostic(d)) if d.code == "RESOURCE_LIMIT" => true,
            other => panic!("{shape} at depth {depth}: {other:?}"),
        });
        assert!(
            refused.is_some_and(|depth| depth > 64),
            "{shape}: {refused:?}"
        );
    }
}
