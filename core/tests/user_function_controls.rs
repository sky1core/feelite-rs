// SPDX-License-Identifier: Apache-2.0
#[path = "support/rounded_slash.rs"]
mod rounded_slash;
use feelite::{EvaluationOutcome, Value};
use rounded_slash::compile_rounded as compile;

#[test]
fn two_thousand_nonrecursive_calls_fit_the_fixed_limits() {
    let mut source = "{f0:function() 1".to_owned();
    for i in 1..2000 {
        source.push_str(&format!(", f{i}:function() f{}()", i - 1));
    }
    source.push_str(", result:f1999()}.result");
    assert_eq!(
        compile(&source)
            .unwrap()
            .evaluate_value()
            .unwrap()
            .to_json(usize::MAX)
            .unwrap(),
        b"1"
    );
}

#[test]
fn sequential_and_nested_source_calls_preserve_values() {
    let evaluate = |source: &str| compile(source).unwrap().evaluate();
    let one = |outcome| {
        matches!(
            outcome,
            Ok(EvaluationOutcome::Value(Value::Number(n))) if n.to_decimal_text().unwrap() == "1"
        )
    };
    let mut sequential = "{f:function() 1".to_owned();
    for i in 0..48 {
        sequential.push_str(&format!(", x{i}:f()"));
    }
    sequential.push_str("}.x47");
    assert!(one(evaluate(&sequential)));
    let nested_after_return = "{f:function() 1, g:function() f(), x:f(), y:g()}.y";
    assert!(one(evaluate(nested_after_return)));
}

#[test]
fn non_tail_call_chain_preserves_numeric_continuations() {
    for depth in [1, 64, 65, 128, 129, 1000, 2000] {
        let mut source = "{f0:function() 1".to_owned();
        for i in 1..depth {
            source.push_str(&format!(", f{i}:function() 1+f{}()", i - 1));
        }
        source.push_str(&format!(", result:f{}()}}.result", depth - 1));
        assert!(source.len() <= 65536);
        let value = compile(&source).unwrap().evaluate_value().unwrap();
        assert_eq!(
            value.to_json(usize::MAX).unwrap(),
            depth.to_string().as_bytes()
        );
    }
}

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
        for depth in [1, 64, 65, 128, 129, 250] {
            let source = chain(depth);
            assert!(source.len() <= 65536);
            let value = compile(&source).unwrap().evaluate_value().unwrap();
            let expected = if shape == "sum" {
                1 + (depth - 1) * 24
            } else {
                1
            };
            assert_eq!(
                value.to_json(usize::MAX).unwrap(),
                expected.to_string().as_bytes(),
                "{shape} at depth {depth}"
            );
        }
        assert!(matches!(compile(&chain(1000)),Err(d) if d.code=="COMPILE_LIMIT"));
    }
}

#[test]
fn repeated_function_calls_keep_root_entries_and_iteration_bindings_separate() {
    let value = compile(
        "{minimum:2, select:function(xs) for x in xs[item > minimum] return x + minimum,          result:[select([3,1,5]),select([2,4])]} .result",
    )
    .unwrap()
    .evaluate_value()
    .unwrap();
    assert_eq!(value.to_json(usize::MAX).unwrap(), b"[[5,7],[6]]");
}

// A definition is the value of an entry of the outermost context, and
// parentheses around it change nothing.
#[test]
fn a_definition_is_accepted_or_refused_by_its_position() {
    for (program, accepted) in [
        ("{f:DEF,r:f(1)}.r", Some("2")),
        ("({f:DEF,r:f(1)}).r", Some("2")),
        ("({f:DEF,r:f(1)}.r)", Some("2")),
        ("{a:1,f:DEF,r:f(a)}.r", Some("2")),
        ("{f:DEF,g:DEF,r:f(g(1))}.r", Some("3")),
        ("{f:DEF,r:f(a:1),}.r", Some("2")),
        ("DEF", None),
        ("[DEF]", None),
        ("{f:DEF}.f", None),
        ("({f:DEF}).f", None),
        ("{f:(DEF)(1)}", None),
        ("{f:(DEF)[1]}", None),
        ("{f:(DEF).a}", None),
        ("{f:(DEF)+1}", None),
        ("{f:1+DEF}", None),
        ("{f:-DEF}", None),
        ("{f:(DEF)=1}", None),
        ("{f:(DEF)<1}", None),
        ("{f:(DEF) and true}", None),
        ("{f:true or DEF}", None),
        ("{f:1 in DEF}", None),
        ("{f:(DEF) in [1]}", None),
        ("{f:(DEF) instance of number}", None),
        ("{f:[DEF]}", None),
        ("{f:{g:DEF}}", None),
        ("{f:{g:DEF,r:g(1)}.r}", None),
        ("{f:if true then DEF else 1}", None),
        ("{f:if true then 1 else DEF}", None),
        ("{f:if DEF then 1 else 1}", None),
        ("{f:for x in [1] return DEF}", None),
        ("{f:for x in DEF return x}", None),
        ("{f:some x in [1] satisfies DEF}", None),
        ("{f:count(DEF)}", None),
        ("{f:abs(n:DEF)}", None),
        ("{f:[1][DEF]}", None),
        ("{f:function() DEF}", None),
        ("{f:function() (DEF)}", None),
        ("[{f:DEF,r:f(1)}]", None),
        ("{f:DEF,r:f(1)}.r+1", None),
        ("1+{f:DEF,r:f(1)}.r", None),
        ("count([{f:DEF}])", None),
        ("if true then {f:DEF} else 1", None),
    ] {
        for definition in [
            "function(a) a+1",
            "(function(a) a+1)",
            "((function(a) a+1))",
            "( (\n function ( a ) (a+1) ) )",
        ] {
            let source = program.replace("DEF", definition);
            match (compile(&source), accepted) {
                (Ok(program), Some(expected)) => assert_eq!(
                    program
                        .evaluate_value()
                        .unwrap()
                        .to_json(usize::MAX)
                        .unwrap(),
                    expected.as_bytes(),
                    "{source}"
                ),
                (Err(error), None) => {
                    assert_eq!(error.code, "SUBSET_UNSUPPORTED", "{source}: {error:?}");
                }
                (Ok(_), None) => panic!("{source}: accepted"),
                (Err(error), Some(_)) => panic!("{source}: {error:?}"),
            }
        }
    }
}
