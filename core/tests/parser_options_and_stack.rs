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
                            assert_ne!(kind, "group", "grouping must not add AST depth at {depth}");
                            assert!(depth > 24, "{kind}: refused an interior input at {depth}");
                            refused = true;
                            break;
                        }
                        Err(error) => panic!("{kind} at depth {depth}: {error:?}"),
                    }
                }
                assert_eq!(refused, kind != "group", "{kind}: wrong AST-depth policy");
            }
        })
        .unwrap()
        .join()
        .unwrap();
}

#[test]
fn source_byte_and_tree_height_limits_are_fixed() {
    let options = CompileOptions {
        source_id: b"fixed-compile-limits",
    };
    let CompileOptions { source_id } = options;
    assert_eq!(source_id, b"fixed-compile-limits");

    let group = |depth| format!("{}1{}", "(".repeat(depth), ")".repeat(depth));
    let grouped = compile_with_options(group(25_000).as_bytes(), options).unwrap();
    assert_eq!(
        grouped
            .evaluate_value()
            .unwrap()
            .to_json(usize::MAX)
            .unwrap(),
        b"1"
    );
    let over = group(45_000);
    assert!(matches!(
        compile_with_options(over.as_bytes(), options),
        Err(d) if d.code == "COMPILE_LIMIT" && d.source_id() == "fixed-compile-limits"
    ));

    let unary = |height| format!("{}1", "-".repeat(height));
    let admitted = compile_with_options(unary(71).as_bytes(), options).unwrap();
    assert_eq!(
        admitted
            .evaluate_value()
            .unwrap()
            .to_json(usize::MAX)
            .unwrap(),
        b"-1"
    );
    assert!(matches!(
        compile_with_options(unary(184).as_bytes(), options),
        Err(d) if d.code == "COMPILE_LIMIT" && d.source_id() == "fixed-compile-limits"
    ));
}
