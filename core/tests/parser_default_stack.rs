// SPDX-License-Identifier: Apache-2.0
use feelite::{Value, compile};

fn check_fixed_depth_policy(
    kind: &str,
    min_depth: usize,
    source: impl Fn(usize) -> String,
    check: impl Fn(Value, usize),
) {
    for depth in 1..10_000 {
        let program = match compile(&source(depth)) {
            Ok(program) => program,
            Err(error) if error.code.as_ref() == "COMPILE_LIMIT" => {
                assert_ne!(
                    kind, "parentheses",
                    "grouping must not add AST depth at {depth}"
                );
                assert!(
                    depth > min_depth,
                    "{kind}: first compile limit at depth {depth}, expected success through {min_depth}"
                );
                return;
            }
            Err(error) => panic!("{kind} at depth {depth}: {error:?}"),
        };
        let value = program
            .evaluate_value()
            .unwrap_or_else(|error| panic!("{kind} at depth {depth}: {error:?}"));
        check(value, depth);
    }
    assert_eq!(
        kind, "parentheses",
        "{kind}: no compile limit below depth 10,000"
    );
}

fn assert_number(value: &Value, expected: &str) {
    assert_eq!(value.to_json(usize::MAX).unwrap(), expected.as_bytes());
}

// Exercise bounded parsing without fixing its exact cutoff.
#[test]
fn normal_default_depth_fits_a_two_mib_compile_and_evaluation_stack() {
    std::thread::Builder::new()
        .name("feel-default-compile-stack".into())
        .stack_size(2 << 20)
        .spawn(|| {
            check_fixed_depth_policy(
                "parentheses",
                64,
                |n| format!("{}2{}", "(".repeat(n), ")".repeat(n)),
                |value, _| assert_number(&value, "2"),
            );
            check_fixed_depth_policy(
                "unary",
                64,
                |n| format!("{}1", "-".repeat(n)),
                |value, n| assert_number(&value, if n % 2 == 0 { "1" } else { "-1" }),
            );
            let context = format!("{}2{}", "{a:".repeat(50), "}".repeat(50));
            let value = compile(&context).unwrap().evaluate_value().unwrap();
            assert!(matches!(value, Value::Context(_)));
        })
        .unwrap()
        .join()
        .unwrap();
}

#[test]
fn nested_user_calls_leave_a_fifth_of_the_two_mib_stack() {
    std::thread::Builder::new()
        .name("feel-call-stack-margin".into())
        .stack_size(1_675_264)
        .spawn(|| {
            check_fixed_depth_policy(
                "user-call",
                62,
                |n| {
                    format!(
                        "{{f:function(x) x,r:{}2{}}}.r",
                        "f(".repeat(n),
                        ")".repeat(n)
                    )
                },
                |value, _| assert_number(&value, "2"),
            );
        })
        .unwrap()
        .join()
        .unwrap();
}

#[test]
fn default_parser_shape_matrix_keeps_twenty_percent_margin() {
    for kind in ["builtin", "list-call", "for", "some"] {
        std::thread::Builder::new()
            .name(format!("feel-default-shape-{kind}"))
            .stack_size(1_675_264)
            .spawn(move || match kind {
                "builtin" => check_fixed_depth_policy(
                    kind,
                    63,
                    |n| format!("{}2{}", "abs(".repeat(n), ")".repeat(n)),
                    |value, _| assert_number(&value, "2"),
                ),
                "list-call" => check_fixed_depth_policy(
                    kind,
                    31,
                    |n| format!("{}2{}", "count([".repeat(n), "])".repeat(n)),
                    |value, _| assert_number(&value, "1"),
                ),
                "for" => check_fixed_depth_policy(
                    kind,
                    63,
                    |n| format!("{}1", "for i in [1] return ".repeat(n)),
                    |value, n| {
                        let mut item = &value;
                        for _ in 0..n {
                            let Value::List(list) = item else {
                                panic!("expected a singleton list")
                            };
                            let [child] = list.as_slice() else {
                                panic!("expected one child")
                            };
                            item = child;
                        }
                        assert_number(item, "1");
                    },
                ),
                "some" => check_fixed_depth_policy(
                    kind,
                    63,
                    |n| format!("{}true", "some i in [1] satisfies ".repeat(n)),
                    |value, _| assert!(matches!(value, Value::Boolean(true))),
                ),
                _ => unreachable!(),
            })
            .unwrap()
            .join()
            .unwrap();
    }
}
