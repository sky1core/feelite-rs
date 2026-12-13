// SPDX-License-Identifier: Apache-2.0
use feelite::{CompileOptions, compile_with_options};

#[test]
fn nested_grammar_forms_compile_and_drop_on_a_small_caller_stack() {
    std::thread::Builder::new()
        .name("feel-parser-small-stack".into())
        .stack_size(1_675_264)
        .spawn(|| {
            let nested = |left: &str, right: &str, height| {
                format!("{}2{}", left.repeat(height), right.repeat(height))
            };
            let cases: [(&str, &dyn Fn(usize) -> String); 11] = [
                ("group", &|n| nested("(", ")", n)),
                ("builtin", &|n| nested("abs(", ")", n)),
                ("list", &|n| nested("[", "]", n)),
                ("context", &|n| nested("{a:", "}", n)),
                ("conversion", &|n| nested("number(", ")", n)),
                ("unary", &|n| nested("-", "", n)),
                ("conditional", &|n| nested("if true then 0 else ", "", n)),
                ("iteration", &|n| nested("for i in [1] return ", "", n)),
                ("filter", &|n| nested("[1][", "]", n)),
                ("infix", &|n| nested("1+(", ")", n)),
                ("local-call", &|n| {
                    format!("{{f:function(x) x,r:{}}}.r", nested("f(", ")", n))
                }),
            ];
            for (kind, make_source) in cases {
                let mut refused = false;
                for depth in 1..10_000 {
                    let source = make_source(depth);
                    match compile_with_options(source.as_bytes(), CompileOptions::default()) {
                        Ok(program) => drop(program),
                        Err(error) if error.code == "COMPILE_LIMIT" => {
                            assert!(depth > 24, "{kind}: refused an interior input at {depth}");
                            refused = true;
                            break;
                        }
                        Err(error) => panic!("{kind} at depth {depth}: {error:?}"),
                    }
                }
                assert!(refused, "{kind}: no compile refusal for excessive nesting");
            }
        })
        .unwrap()
        .join()
        .unwrap();
}

#[test]
fn compiler_rejects_options_that_raise_its_limits() {
    for options in [
        CompileOptions {
            max_source_bytes: i64::MAX,
            ..CompileOptions::default()
        },
        CompileOptions {
            max_depth: i64::MAX,
            ..CompileOptions::default()
        },
    ] {
        assert!(matches!(
            compile_with_options(b"1", options),
            Err(d) if d.code == "INVALID_OPTIONS"
        ));
    }
}
