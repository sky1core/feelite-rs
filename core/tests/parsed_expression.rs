// SPDX-License-Identifier: Apache-2.0
use feelite::{
    BinaryOperator, Call, CalledFunction, CompileOptions, Declaration, Diagnostic, Environment,
    EvaluationOutcome, Expression, ExpressionKind, HostCallReport, HostFunction, IterationKind,
    Program, Shape, Span, Value,
};

fn span(start: usize, end: usize, line: usize, column: usize) -> Span {
    Span {
        start,
        end,
        line,
        column,
    }
}

fn text_at<'a>(source: &'a str, expression: Expression<'_>) -> &'a str {
    let location = expression.span();
    &source[location.start..location.end]
}

#[test]
fn literals_expose_values_and_source_spans() {
    let env = Environment::new(["x"]).unwrap();
    for source in ["null", "true", "false", "12.50", r#""한\n""#] {
        let parsed = env
            .parse(source.as_bytes(), CompileOptions::default())
            .unwrap();
        let expression = parsed.expression();
        assert_eq!(expression.span(), span(0, source.len(), 1, 1));
        match (source, expression.kind()) {
            ("null", ExpressionKind::Null)
            | ("true", ExpressionKind::Boolean(true))
            | ("false", ExpressionKind::Boolean(false))
            | (r#""한\n""#, ExpressionKind::String("한\n")) => {}
            ("12.50", ExpressionKind::Number(value)) => {
                assert_eq!(value.to_decimal_text().unwrap(), "12.5");
            }
            _ => panic!("unexpected literal view for {source}"),
        }
    }
}

#[test]
fn member_index_and_negation_expose_children_with_multiline_spans() {
    let env = Environment::new(["row"]).unwrap();
    let source = "(row.values[\n  (-2)])";
    let parsed = env
        .parse(source.as_bytes(), CompileOptions::default())
        .unwrap();
    let root = parsed.expression();
    assert_eq!(root.span(), span(0, 21, 1, 1));
    let ExpressionKind::Index { target, index } = root.kind() else {
        panic!("expected an index");
    };
    assert_eq!(target.span(), span(1, 11, 1, 2));
    let ExpressionKind::Member { target, name } = target.kind() else {
        panic!("expected a member");
    };
    assert_eq!(name, "values");
    assert_eq!(target.span(), span(1, 4, 1, 2));
    assert!(matches!(target.kind(), ExpressionKind::Input("row")));
    assert_eq!(index.span(), span(15, 19, 2, 3));
    let ExpressionKind::Negate(operand) = index.kind() else {
        panic!("expected a negation");
    };
    assert_eq!(operand.span(), span(17, 18, 2, 5));
    let ExpressionKind::Number(number) = operand.kind() else {
        panic!("expected a number");
    };
    assert_eq!(number.to_decimal_text().unwrap(), "2");
}

#[test]
fn all_binary_operators_expose_ordered_operands() {
    use BinaryOperator::*;

    let env = Environment::new(["x"]).unwrap();
    for (symbol, expected, operand) in [
        ("+", Plus, "2"),
        ("-", Minus, "2"),
        ("*", Multiply, "2"),
        ("/", Divide, "2"),
        ("**", Power, "2"),
        ("=", Eq, "2"),
        ("!=", Ne, "2"),
        ("<", Lt, "2"),
        ("<=", Le, "2"),
        (">", Gt, "2"),
        (">=", Ge, "2"),
        ("and", And, "true"),
        ("or", Or, "false"),
        ("in", In, "[2]"),
    ] {
        let source = format!("x {symbol} {operand}");
        let parsed = env
            .parse(source.as_bytes(), CompileOptions::default())
            .unwrap();
        let root = parsed.expression();
        let ExpressionKind::Binary {
            operator,
            left,
            right,
        } = root.kind()
        else {
            panic!("expected a binary expression for {symbol}");
        };
        assert_eq!(operator, expected);
        assert_eq!(root.span(), span(0, source.len(), 1, 1));
        assert!(matches!(left.kind(), ExpressionKind::Input("x")));
        assert_eq!(text_at(&source, left), "x");
        assert_eq!(text_at(&source, right), operand);
    }
}

fn call(expression: Expression<'_>) -> Call<'_> {
    let ExpressionKind::Call(call) = expression.kind() else {
        panic!("expected a call");
    };
    call
}

fn assert_arguments(call: Call<'_>, source: &str, expected: &[(Option<&str>, usize, &str)]) {
    let arguments: Vec<_> = call
        .arguments()
        .map(|arg| (arg.name, arg.position, text_at(source, arg.value)))
        .collect();
    assert_eq!(arguments, expected, "{source}");
}

#[test]
fn builtin_calls_expose_canonical_names_and_written_arguments() {
    let env = Environment::new(["x"]).unwrap();
    for (source, name, args) in [
        (r#"upper   case("a")"#, "upper case", &[r#""a""#][..]),
        ("div(9, 2)", "div", &["9", "2"]),
        ("divround(9, 2)", "divround", &["9", "2"]),
        ("string(x)", "string", &["x"]),
        (r#"number("2")"#, "number", &[r#""2""#]),
        ("not(true)", "not", &["true"]),
    ] {
        let parsed = env
            .parse(source.as_bytes(), CompileOptions::default())
            .unwrap();
        let root = parsed.expression();
        assert_eq!(root.span(), span(0, source.len(), 1, 1));
        let view = call(root);
        assert_eq!(view.function(), CalledFunction::Builtin(name));
        let expected: Vec<_> = args
            .iter()
            .enumerate()
            .map(|(position, &arg)| (None, position, arg))
            .collect();
        assert_arguments(view, source, &expected);
    }

    let source = r#"number(decimal separator: ".", from: "2", grouping separator: ",")"#;
    let parsed = env
        .parse(source.as_bytes(), CompileOptions::default())
        .unwrap();
    assert_arguments(
        call(parsed.expression()),
        source,
        &[
            (Some("decimal separator"), 2, r#"".""#),
            (Some("from"), 0, r#""2""#),
            (Some("grouping separator"), 1, r#"",""#),
        ],
    );

    for (source, key_name, key_expression) in [
        (
            r#"context put(value: 3, key: "n", context: {})"#,
            "key",
            r#""n""#,
        ),
        (
            r#"context put(value: 3, keys: ["n"], context: {})"#,
            "keys",
            r#"["n"]"#,
        ),
    ] {
        let parsed = env
            .parse(source.as_bytes(), CompileOptions::default())
            .unwrap();
        let view = call(parsed.expression());
        assert_eq!(view.function(), CalledFunction::Builtin("context put"));
        assert_arguments(
            view,
            source,
            &[
                (Some("value"), 2, "3"),
                (Some(key_name), 1, key_expression),
                (Some("context"), 0, "{}"),
            ],
        );
    }
}

#[test]
fn host_calls_expose_arguments_in_written_order() {
    let env = Environment::new(["x"])
        .unwrap()
        .with_host_functions(vec![HostFunction::new(
            "pick",
            &["zeta", "alpha"],
            |_, args| {
                Ok(HostCallReport::Success {
                    value: args[0].clone(),
                    warnings: Vec::new(),
                })
            },
        )])
        .unwrap();

    let source = "pick(x, 2)";
    let parsed = env
        .parse(source.as_bytes(), CompileOptions::default())
        .unwrap();
    let root = parsed.expression();
    assert_eq!(root.span(), span(0, source.len(), 1, 1));
    let view = call(root);
    assert_eq!(view.function(), CalledFunction::Host("pick"));
    assert_arguments(view, source, &[(None, 0, "x"), (None, 1, "2")]);
    assert!(matches!(
        view.arguments().next().unwrap().value.kind(),
        ExpressionKind::Input("x")
    ));

    let source = "string(pick(alpha: 2, zeta: x))";
    let parsed = env
        .parse(source.as_bytes(), CompileOptions::default())
        .unwrap();
    let nested = call(parsed.expression()).arguments().next().unwrap().value;
    assert_eq!(nested.span(), span(7, source.len() - 1, 1, 8));
    let view = call(nested);
    assert_eq!(view.function(), CalledFunction::Host("pick"));
    assert_arguments(
        view,
        source,
        &[(Some("alpha"), 1, "2"), (Some("zeta"), 0, "x")],
    );

    let source = "pick(alpha: 2)";
    let parsed = env
        .parse(source.as_bytes(), CompileOptions::default())
        .unwrap();
    assert_arguments(
        call(parsed.expression()),
        source,
        &[(Some("alpha"), 1, "2")],
    );
}

#[test]
fn predicate_filter_exposes_target_and_local_item_in_condition() {
    let env = Environment::new(["x"]).unwrap();
    let source = "x[item > 1]";
    let parsed = env
        .parse(source.as_bytes(), CompileOptions::default())
        .unwrap();
    let root = parsed.expression();
    assert_eq!(root.span(), span(0, source.len(), 1, 1));
    let ExpressionKind::Filter { target, condition } = root.kind() else {
        panic!("expected a predicate filter");
    };
    assert_eq!(text_at(source, target), "x");
    assert_eq!(text_at(source, condition), "item > 1");
    let ExpressionKind::Binary { left, .. } = condition.kind() else {
        panic!("expected a comparison");
    };
    assert_eq!(text_at(source, left), "item");
    assert!(matches!(left.kind(), ExpressionKind::Local));
}

#[test]
fn if_exposes_condition_and_ordered_branches() {
    let env = Environment::new([] as [&str; 0]).unwrap();
    let source = "if true then 1 else 2";
    let parsed = env
        .parse(source.as_bytes(), CompileOptions::default())
        .unwrap();
    let root = parsed.expression();
    assert_eq!(root.span(), span(0, source.len(), 1, 1));
    let ExpressionKind::If {
        condition,
        then_branch,
        else_branch,
    } = root.kind()
    else {
        panic!("expected a conditional");
    };
    assert_eq!(text_at(source, condition), "true");
    assert_eq!(text_at(source, then_branch), "1");
    assert_eq!(text_at(source, else_branch), "2");
}

#[test]
fn for_exposes_list_or_range_and_body() {
    let env = Environment::new([] as [&str; 0]).unwrap();
    for (source, expected_start, expected_end) in [
        ("for x in [1, 2] return x", "[1, 2]", None),
        ("for x in 1 + 2..4 * 5 return x", "1 + 2", Some("4 * 5")),
    ] {
        let parsed = env
            .parse(source.as_bytes(), CompileOptions::default())
            .unwrap();
        let root = parsed.expression();
        assert_eq!(root.span(), span(0, source.len(), 1, 1));
        let ExpressionKind::Iteration {
            kind: IterationKind::For,
            source: start,
            range_end,
            body,
        } = root.kind()
        else {
            panic!("expected a for expression");
        };
        assert_eq!(text_at(source, start), expected_start);
        assert_eq!(range_end.map(|end| text_at(source, end)), expected_end);
        assert_eq!(text_at(source, body), "x");
        assert!(matches!(body.kind(), ExpressionKind::Local));
    }
}

#[test]
fn quantified_iterations_expose_kind_source_and_body() {
    let env = Environment::new([] as [&str; 0]).unwrap();
    for (source, expected_kind, expected_body) in [
        (
            "some x in [1] satisfies x = 1",
            IterationKind::Some,
            "x = 1",
        ),
        (
            "every x in [1] satisfies x > 0",
            IterationKind::Every,
            "x > 0",
        ),
    ] {
        let parsed = env
            .parse(source.as_bytes(), CompileOptions::default())
            .unwrap();
        let root = parsed.expression();
        assert_eq!(root.span(), span(0, source.len(), 1, 1));
        let ExpressionKind::Iteration {
            kind,
            source: input,
            range_end: None,
            body,
        } = root.kind()
        else {
            panic!("expected an iteration over a list");
        };
        assert_eq!(kind, expected_kind);
        assert_eq!(text_at(source, input), "[1]");
        assert_eq!(text_at(source, body), expected_body);
    }
}

#[test]
fn nested_iterations_expose_each_binding_as_a_separate_node() {
    let env = Environment::new([] as [&str; 0]).unwrap();
    let source = "for x in [1] return for y in [2] return x + y";
    let parsed = env
        .parse(source.as_bytes(), CompileOptions::default())
        .unwrap();
    let root = parsed.expression();
    assert_eq!(root.span(), span(0, source.len(), 1, 1));
    let ExpressionKind::Iteration {
        kind: IterationKind::For,
        source: outer_input,
        range_end: None,
        body: inner,
    } = root.kind()
    else {
        panic!("expected an outer for expression");
    };
    assert_eq!(text_at(source, outer_input), "[1]");
    assert_eq!(text_at(source, inner), "for y in [2] return x + y");
    let ExpressionKind::Iteration {
        kind: IterationKind::For,
        source: inner_input,
        range_end: None,
        body,
    } = inner.kind()
    else {
        panic!("expected an inner for expression");
    };
    assert_eq!(text_at(source, inner_input), "[2]");
    assert_eq!(text_at(source, body), "x + y");
    let ExpressionKind::Binary { left, right, .. } = body.kind() else {
        panic!("expected a sum of the iteration variables");
    };
    for (variable, name) in [(left, "x"), (right, "y")] {
        assert_eq!(text_at(source, variable), name);
        assert!(matches!(variable.kind(), ExpressionKind::Local));
    }
}

#[test]
fn list_literals_expose_items_in_written_order() {
    let env = Environment::new([] as [&str; 0]).unwrap();
    for (source, expected) in [("[]", &[][..]), ("[3, 1 + 2, [],]", &["3", "1 + 2", "[]"])] {
        let parsed = env
            .parse(source.as_bytes(), CompileOptions::default())
            .unwrap();
        let root = parsed.expression();
        assert_eq!(root.span(), span(0, source.len(), 1, 1));
        let ExpressionKind::List(list) = root.kind() else {
            panic!("expected a list");
        };
        let items: Vec<_> = list.items().map(|item| text_at(source, item)).collect();
        assert_eq!(items, expected);
    }
}

#[test]
fn context_literals_expose_written_entries_and_local_references() {
    let env = Environment::new([] as [&str; 0]).unwrap();
    let source = "{z: 1 + 2, a: z}";
    let parsed = env
        .parse(source.as_bytes(), CompileOptions::default())
        .unwrap();
    let root = parsed.expression();
    assert_eq!(root.span(), span(0, source.len(), 1, 1));
    let ExpressionKind::Context(context) = root.kind() else {
        panic!("expected a context");
    };
    let entries: Vec<_> = context.entries().collect();
    assert_eq!(
        entries
            .iter()
            .map(|entry| (entry.name, text_at(source, entry.value)))
            .collect::<Vec<_>>(),
        [("z", "1 + 2"), ("a", "z")]
    );
    assert!(matches!(entries[1].value.kind(), ExpressionKind::Local));
}

#[test]
fn defined_functions_expose_bodies_and_calls_with_written_argument_values() {
    let env = Environment::new([] as [&str; 0]).unwrap();
    let source = "{f: function(p, r) p, pos: f(1, 2), named: f(r: 1, p: 2)}";
    let parsed = env
        .parse(source.as_bytes(), CompileOptions::default())
        .unwrap();
    let root = parsed.expression();
    assert_eq!(root.span(), span(0, source.len(), 1, 1));
    let ExpressionKind::Context(context) = root.kind() else {
        panic!("expected a context");
    };
    let entries: Vec<_> = context.entries().collect();
    let definition = entries[0].value;
    assert_eq!(definition.span(), span(4, 20, 1, 5));
    assert_eq!(text_at(source, definition), "function(p, r) p");
    let ExpressionKind::Function { body } = definition.kind() else {
        panic!("expected a function definition");
    };
    assert_eq!(text_at(source, body), "p");
    assert!(matches!(body.kind(), ExpressionKind::Local));

    for (entry, written_call, arguments) in [
        (&entries[1], "f(1, 2)", [(None, 0, "1"), (None, 1, "2")]),
        (
            &entries[2],
            "f(r: 1, p: 2)",
            [(None, 1, "1"), (None, 0, "2")],
        ),
    ] {
        assert_eq!(text_at(source, entry.value), written_call);
        let view = call(entry.value);
        assert_eq!(view.function(), CalledFunction::Defined("f"));
        assert_arguments(view, source, &arguments);
    }
}

#[test]
fn instance_of_exposes_value_and_source_type_name() {
    let env = Environment::new([] as [&str; 0]).unwrap();
    for expected in ["number", "string", "boolean", "Any", "Null"] {
        let source = format!("(1 + 2) instance of {expected}");
        let parsed = env
            .parse(source.as_bytes(), CompileOptions::default())
            .unwrap();
        let root = parsed.expression();
        assert_eq!(root.span(), span(0, source.len(), 1, 1));
        let ExpressionKind::InstanceOf { value, type_name } = root.kind() else {
            panic!("expected an instance of expression");
        };
        assert_eq!(text_at(&source, value), "(1 + 2)");
        assert_eq!(type_name, expected);
    }
}

#[test]
fn multiline_host_argument_list_exposes_nested_host_calls_in_order() {
    let env = Environment::new([] as [&str; 0])
        .unwrap()
        .with_host_functions(vec![
            HostFunction::new("명령", &["주문갱신"], |_, _| {
                panic!("inspection must not evaluate")
            }),
            HostFunction::new("주문추가", &["주문ID", "수량"], |_, _| {
                panic!("inspection must not evaluate")
            }),
            HostFunction::new("주문삭제", &["주문ID"], |_, _| {
                panic!("inspection must not evaluate")
            }),
        ])
        .unwrap();
    let list_source = "[\n  주문추가(수량: 3, 주문ID: 10001),\n  주문삭제(주문ID: 10002),\n]";
    let source = format!("명령(주문갱신: {list_source})");
    let parsed = env
        .parse(source.as_bytes(), CompileOptions::default())
        .unwrap();
    let command = call(parsed.expression());
    assert_eq!(command.function(), CalledFunction::Host("명령"));
    assert_arguments(command, &source, &[(Some("주문갱신"), 0, list_source)]);
    let argument = command.arguments().next().unwrap();
    let ExpressionKind::List(list) = argument.value.kind() else {
        panic!("expected the order-update list");
    };
    let items: Vec<_> = list.items().collect();
    assert_eq!(items.len(), 2);
    assert_eq!(
        text_at(&source, items[0]),
        "주문추가(수량: 3, 주문ID: 10001)"
    );
    assert_eq!(text_at(&source, items[1]), "주문삭제(주문ID: 10002)");
    let add = call(items[0]);
    let delete = call(items[1]);
    assert_eq!(add.function(), CalledFunction::Host("주문추가"));
    assert_eq!(delete.function(), CalledFunction::Host("주문삭제"));
    assert_arguments(
        add,
        &source,
        &[(Some("수량"), 1, "3"), (Some("주문ID"), 0, "10001")],
    );
    assert_arguments(delete, &source, &[(Some("주문ID"), 0, "10002")]);
}

#[test]
fn parse_and_compile_report_the_same_diagnostics() {
    let env = Environment::from_declarations([Declaration::new("x", Shape::number())]).unwrap();
    let large_source = vec![b' '; 128 * 1024];
    let large_label = vec![b'a'; 8 * 1024];
    for (source, label, expected) in [
        (&b"1 +"[..], &b"syntax"[..], "SYNTAX_ERROR"),
        (b"\"unterminated", b"lexer", "SYNTAX_ERROR"),
        (b"\xff", b"source", "SYNTAX_ERROR"),
        (b"x between 1 and 2", b"subset", "SUBSET_UNSUPPORTED"),
        (b"x.member", b"shape", "TYPE_MISMATCH"),
        (&large_source, b"size", "COMPILE_LIMIT"),
        (b"1", b"\xff", "INVALID_OPTIONS"),
        (b"1", &large_label, "INVALID_OPTIONS"),
    ] {
        let options = CompileOptions { source_id: label };
        let parsed = env.parse(source, options).err().unwrap();
        let direct = env.compile_with_options(source, options).err().unwrap();
        assert_eq!(parsed.code, expected);
        assert_eq!(parsed, direct);
        assert_eq!(
            parsed.source_id().as_bytes(),
            if expected == "INVALID_OPTIONS" {
                b""
            } else {
                label
            }
        );
    }
}

#[test]
fn parsed_program_retains_source_and_environment_and_matches_direct_evaluation() {
    let env = Environment::new(["x"]).unwrap();
    let input = env.prepare_input([("x", Value::from(5_i64))]).unwrap();
    for source in ["x + 2", "x / 0"] {
        let parsed = {
            let parse_env = env.clone();
            let bytes = source.as_bytes().to_vec();
            let label = Vec::from(*b"rule");
            parse_env
                .parse(&bytes, CompileOptions { source_id: &label })
                .unwrap()
        };
        let program = parsed.compile();
        let direct = env
            .compile_with_options(source.as_bytes(), CompileOptions { source_id: b"rule" })
            .unwrap();
        for candidate in [&program, &direct] {
            assert_eq!(candidate.source(), source);
            assert_eq!(candidate.source_ref().text(), source);
            assert_eq!(candidate.source_ref().source_id(), "rule");
        }
        match (
            source,
            program.evaluate_prepared(&input).unwrap(),
            direct.evaluate_prepared(&input).unwrap(),
        ) {
            ("x + 2", EvaluationOutcome::Value(value), EvaluationOutcome::Value(expected)) => {
                assert_eq!(value.to_json(usize::MAX).unwrap(), b"7");
                assert_eq!(
                    value.to_json(usize::MAX).unwrap(),
                    expected.to_json(usize::MAX).unwrap()
                );
            }
            (
                "x / 0",
                EvaluationOutcome::NullWithError(error),
                EvaluationOutcome::NullWithError(expected),
            ) => {
                assert_eq!(error.code, "DIVISION_BY_ZERO");
                assert_eq!(error.source_id(), "rule");
                assert_eq!(error, expected);
            }
            (_, outcome, expected) => {
                panic!("unexpected outcomes for {source}: {outcome:?}, {expected:?}")
            }
        }
    }
}

#[test]
fn caller_selects_allowed_syntax_and_functions_with_its_own_error() {
    use BinaryOperator::{And, Eq, Ge, Gt, Le, Lt, Ne};

    #[derive(Debug)]
    enum RuleError {
        Parse(Diagnostic),
        Disallowed(Span),
    }

    fn check(expression: Expression<'_>) -> Result<(), RuleError> {
        match expression.kind() {
            ExpressionKind::Number(_) | ExpressionKind::Input(_) => Ok(()),
            ExpressionKind::Binary {
                operator: Eq | Ne | Lt | Le | Gt | Ge | And,
                left,
                right,
            } => {
                check(left)?;
                check(right)
            }
            ExpressionKind::Call(call) if call.function() == CalledFunction::Builtin("abs") => call
                .arguments()
                .try_for_each(|argument| check(argument.value)),
            _ => Err(RuleError::Disallowed(expression.span())),
        }
    }

    fn compile_rule(env: &Environment, source: &[u8]) -> Result<Program, RuleError> {
        let parsed = env
            .parse(source, CompileOptions::default())
            .map_err(RuleError::Parse)?;
        check(parsed.expression())?;
        Ok(parsed.compile())
    }

    let env = Environment::new(["x"]).unwrap();
    let program = compile_rule(&env, b"x > 0 and abs(x) <= 10").unwrap();
    let input = env.prepare_input([("x", Value::from(5_i64))]).unwrap();
    assert_eq!(
        program.evaluate_prepared_value(&input).unwrap().as_bool(),
        Some(true)
    );
    for (source, start, end) in [
        ("x > 0 and x <= floor(10)", 15, 24),
        ("abs(if x > 0 then 1 else 2) > 0", 4, 26),
        ("abs(n: sum(x)) > 0", 7, 13),
    ] {
        assert!(
            matches!(
                compile_rule(&env, source.as_bytes()),
                Err(RuleError::Disallowed(location)) if location == span(start, end, 1, start + 1)
            ),
            "{source}"
        );
    }
    assert!(matches!(
        compile_rule(&env, b"x >"),
        Err(RuleError::Parse(error)) if error.code == "SYNTAX_ERROR"
    ));
}
