// SPDX-License-Identifier: Apache-2.0
use feelite::{
    BinaryOperator, Call, CalledFunction, CompileOptions, Declaration, Diagnostic, Environment,
    EvaluationOutcome, Expression, ExpressionKind, HostCallReport, HostFunction, Program, Shape,
    Span, Value,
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

fn assert_arguments(call: Call<'_>, source: &str, expected: &[(Option<&str>, &str)]) {
    let arguments: Vec<_> = call
        .arguments()
        .map(|arg| (arg.name, text_at(source, arg.value)))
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
        let expected: Vec<_> = args.iter().map(|&arg| (None, arg)).collect();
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
            (Some("decimal separator"), r#"".""#),
            (Some("from"), r#""2""#),
            (Some("grouping separator"), r#"",""#),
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
                (Some("value"), "3"),
                (Some(key_name), key_expression),
                (Some("context"), "{}"),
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
    assert_arguments(view, source, &[(None, "x"), (None, "2")]);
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
    assert_arguments(view, source, &[(Some("alpha"), "2"), (Some("zeta"), "x")]);

    let source = "pick(alpha: 2)";
    let parsed = env
        .parse(source.as_bytes(), CompileOptions::default())
        .unwrap();
    assert_arguments(call(parsed.expression()), source, &[(Some("alpha"), "2")]);
}

#[test]
fn other_expressions_include_filters_and_scoped_constructs() {
    let env = Environment::new(["x"]).unwrap();
    for source in [
        "x[item > 1]",
        "if true then 1 else 2",
        "for x in [1] return x",
        "some x in [1] satisfies x = 1",
        "every x in [1] satisfies x = 1",
        "[1]",
        "{x: 1, y: x}",
        "{f: function(x) x}",
        "{f: function(x) x, y: f(1)}",
        "1 instance of number",
    ] {
        let parsed = env
            .parse(source.as_bytes(), CompileOptions::default())
            .unwrap();
        let root = parsed.expression();
        assert_eq!(root.span(), span(0, source.len(), 1, 1), "{source}");
        assert!(matches!(root.kind(), ExpressionKind::Other), "{source}");
    }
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
