// SPDX-License-Identifier: Apache-2.0
use feelite::{
    CompileOptions, Declaration, Environment, EvaluationLimits, EvaluationOutcome, ExpressionKind,
    HostCallReport, HostFunction, RuntimeFailure, Shape, Span, Value, ValueEvaluationError,
    compile,
};

#[test]
fn bare_name_reads_row_entry_before_outer_definition() {
    let value = compile("{x:0, result:[{x:2}][x > 1]}.result")
        .unwrap()
        .evaluate_value()
        .unwrap();
    assert_eq!(value.to_json(1024).unwrap(), br#"[{"x":2}]"#);
}

#[test]
fn row_lookup_resource_limit_uses_evaluate_and_the_name_span() {
    let env = Environment::new(["rows"])
        .unwrap()
        .with_evaluation_limits(EvaluationLimits {
            data_units: 2,
            ..Default::default()
        });
    let fields = (0..1024)
        .map(|index| format!(r#""key{index}":0"#))
        .collect::<Vec<_>>()
        .join(",");
    let rows = Value::from_json(format!(r#"[{{"active":true,"item":true,{fields}}}]"#).as_bytes())
        .unwrap();
    let input = env.prepare_input([("rows", rows)]).unwrap();

    for name in ["active", "item"] {
        let source = format!("rows[{name} = true]");
        let start = source.find(name).unwrap();
        let result = env.compile(&source).unwrap().evaluate_prepared(&input);
        let Err(RuntimeFailure::Diagnostic(error)) = result else {
            panic!("{source}: {result:?}");
        };
        assert_eq!(error.code, "RESOURCE_LIMIT", "{source}");
        assert_eq!(error.operation.as_ref(), "evaluate", "{source}");
        assert_eq!(
            error.span,
            Span {
                start,
                end: start + name.len(),
                line: 1,
                column: start + 1,
            },
            "{source}"
        );
    }
}

fn assert_values(cases: &[(&str, &str)]) {
    for (source, expected) in cases {
        let value = compile(source)
            .unwrap_or_else(|error| panic!("{source}: {error:?}"))
            .evaluate_value()
            .unwrap_or_else(|error| panic!("{source}: {error:?}"));
        assert_eq!(
            value.to_json(4096).unwrap(),
            expected.as_bytes(),
            "{source}"
        );
    }
}

#[test]
fn null_entry_wins_and_missing_keys_check_enclosing_definitions() {
    assert_values(&[
        ("{x:1, r:[{x:null},{}][x = 1]}.r", "[{}]"),
        (
            "{x:3, r:[{x:2, lines:[{x:1},{},{x:null}]}][count(lines[x=1])=1 and count(lines[x=2])=1 and count(lines[x=3])=0]}.r",
            r#"[{"x":2,"lines":[{"x":1},{},{"x":null}]}]"#,
        ),
        (
            "{x:3, r:[{lines:[{}]}][count(lines[x=3])=1]}.r",
            r#"[{"lines":[{}]}]"#,
        ),
        (
            "[{x:2, lines:[{}]}][{x:3, keep:count(lines[x=3])=1}.keep = true]",
            r#"[{"x":2,"lines":[{}]}]"#,
        ),
        (
            "{k:1, r:[{k:2,codes:[0,1]}][codes[k]=1]}.r",
            r#"[{"k":2,"codes":[0,1]}]"#,
        ),
        ("[{b:false}][{a:b,b:true}.a = true]", "[]"),
    ]);
}

#[test]
fn declared_input_is_only_required_after_row_miss() {
    let env = Environment::new(["x"]).unwrap();
    let input = env
        .prepare_input(std::iter::empty::<(&str, Value)>())
        .unwrap();
    let program = env.compile("[{x:2}][x=2]").unwrap();
    let value = program.evaluate_prepared_value(&input).unwrap();
    assert_eq!(value.to_json(1024).unwrap(), br#"[{"x":2}]"#);

    let program = env.compile("[{}][x=2]").unwrap();
    assert!(matches!(
        program.evaluate_prepared(&input),
        Ok(EvaluationOutcome::NullWithError(error))
            if error.code == "UNKNOWN_NAME" && error.operation.as_ref() == "x"
                && (error.span.start, error.span.end) == (5, 6)
    ));

    let index = env.compile("[10][(x)]").unwrap();
    assert!(matches!(
        index.evaluate_prepared(&input),
        Ok(EvaluationOutcome::NullWithError(error))
            if error.code == "UNKNOWN_NAME" && (error.span.start, error.span.end) == (5, 8)
    ));
}

#[test]
fn missing_row_names_distinguish_null_and_unsupported_receivers() {
    assert_values(&[
        ("[{},null][missing instance of Null]", "[{},null]"),
        ("[1][false and missing = 1]", "[]"),
        (
            "[{lines:[1]}][count(lines[missing instance of Null])=1]",
            r#"[{"lines":[1]}]"#,
        ),
    ]);
    for (source, start) in [("[1][x = 1]", 4), ("[[{x:1}]][x = 1]", 10)] {
        assert!(
            matches!(
                compile(source).unwrap().evaluate_value(),
                Err(ValueEvaluationError::Diagnostic(error))
                    if error.code == "TYPE_MISMATCH" && error.operation.as_ref() == "x"
                        && (error.span.start, error.span.end) == (start, start + 1)
            ),
            "{source}"
        );
    }
}

#[test]
fn function_names_are_row_keys_in_value_position_and_static_in_calls() {
    let env = Environment::new(["xs"])
        .unwrap()
        .with_host_functions(vec![identity("id")])
        .unwrap();
    let rows = Value::from_json(br#"[{"date":1,"count":0,"tags":[1,2],"id":1}]"#).unwrap();
    let input = env.prepare_input([("xs", rows)]).unwrap();
    let program = env
        .compile("xs[date=1 and id=1 and count(tags)>1 and id(count)=0]")
        .unwrap();
    let value = program.evaluate_prepared_value(&input).unwrap();
    assert_eq!(
        value.to_json(1024).unwrap(),
        br#"[{"date":1,"count":0,"tags":[1,2],"id":1}]"#
    );
    for (source, name) in [
        ("[{}][date != null]", "date"),
        ("[{}][id != null]", "id"),
        ("{f:function() 1, r:[{}][f != null]}.r", "f"),
    ] {
        assert!(
            matches!(
                env.compile(source).unwrap().evaluate(),
                Ok(EvaluationOutcome::Invalid { error, .. })
                    if error.code == "SUBSET_UNSUPPORTED" && error.operation.as_ref() == name
                        && &source[error.span.start..error.span.end] == name
            ),
            "{source}"
        );
    }
    for source in [
        "xs[partial = 1]",
        "xs[string length = 1]",
        "xs[date and time = 1]",
    ] {
        assert_eq!(
            env.compile(source).err().unwrap().code,
            "SUBSET_UNSUPPORTED",
            "{source}"
        );
    }
}

#[test]
fn bracket_classification_uses_boolean_form_and_its_own_free_names() {
    assert_values(&[
        ("{xs:[10,20,30],i:1,r:[xs[i],xs[i + 1]]}.r", "[10,20]"),
        ("{flag:true,r:[1,2][flag and true]}.r", "[1,2]"),
        ("{flag:true,r:[1,2][false or flag]}.r", "[1,2]"),
        (
            "[{active:true},{active:false}][active]",
            r#"[{"active":true}]"#,
        ),
        ("[[10]][count([{k:true}][k = true])]", "[10]"),
        ("[][if true then 1 else missing]", "[]"),
    ]);
    for (source, name) in [
        ("[{codes:[1],k:1}][codes[k] = 1]", "k"),
        ("[{lines:[{}]}][count(lines[active]) > 0]", "active"),
        ("[[10]][count([{k:true}][k])]", "k"),
        (
            "[{lines:[{}]}][count([[1]][count(lines[active])]) > 0]",
            "active",
        ),
    ] {
        let error = compile(source).err().unwrap();
        assert_eq!(error.code, "SUBSET_UNSUPPORTED", "{source}");
        assert_eq!(&source[error.span.start..error.span.end], name);
        assert!(error.message.contains("compare the field explicitly"));
    }
}

#[test]
fn item_binds_the_entry_or_row_unless_defined_inside_the_bracket() {
    assert_values(&[
        ("[{item:2},{item:1}][item > 1]", r#"[{"item":2}]"#),
        (
            "[{item:null},{}][item instance of Null]",
            r#"[{"item":null}]"#,
        ),
        ("[1,3,2][item > 2]", "[3]"),
        ("[10,20][{item:2, idx:item}.idx]", "20"),
        (
            "[{item:0}][some item in [1] satisfies item = 1]",
            r#"[{"item":0}]"#,
        ),
        (
            "[{item:2,x:1},{item:1,x:2}][item > 1 and x = 1]",
            r#"[{"item":2,"x":1}]"#,
        ),
        ("{item:0,r:[2][item > 1]}.r", "[2]"),
        ("[[1]][[10][{item:1,i:item}.i] = 10]", "[[1]]"),
    ]);
    for source in ["[1][[1][item = 1][1]]", "[[1]][count(item[item=1])>0]"] {
        let error = compile(source).err().unwrap();
        assert_eq!(error.code, "SUBSET_UNSUPPORTED");
        assert!(error.message.contains("implicit item"));
        assert_eq!(error.span.start, source.rfind("item").unwrap());
    }
}

fn identity(name: &str) -> HostFunction {
    HostFunction::new(name, &["item"], |_, args| {
        Ok(HostCallReport::Success {
            value: args[0].clone(),
            warnings: Vec::new(),
        })
    })
}

#[test]
fn item_outside_filter_is_an_ordinary_definition_and_call_target() {
    assert_values(&[
        ("{item:2, result:item}.result", "2"),
        ("{item:function() 2, result:item()}.result", "2"),
        ("{f:function(item) item, result:f(item:2)}.result", "2"),
        ("for item in [1,2] return item + 1", "[2,3]"),
        ("some item in [1,2] satisfies item = 2", "true"),
        ("every item in [1,2] satisfies item > 0", "true"),
    ]);
    let error = compile("item").err().unwrap();
    assert_eq!(error.code, "SUBSET_UNSUPPORTED");
    assert_eq!((error.span.start, error.span.end), (0, 4));

    let env = Environment::from_declarations([Declaration::new("item", Shape::number())]).unwrap();
    let input = env.prepare_input([("item", Value::from(2))]).unwrap();
    let value = env
        .compile("item + 1")
        .unwrap()
        .evaluate_prepared_value(&input)
        .unwrap();
    assert_eq!(value.to_json(100).unwrap(), b"3");

    let env = Environment::new(["xs"])
        .unwrap()
        .with_host_functions(vec![
            HostFunction::new("item", &[] as &[&str], |_, _| {
                Ok(HostCallReport::Success {
                    value: Value::from(1),
                    warnings: Vec::new(),
                })
            }),
            identity("id"),
        ])
        .unwrap();
    let input = env
        .prepare_input([("xs", Value::from_json(b"[10,20]").unwrap())])
        .unwrap();
    for (source, expected) in [("item()", "1"), ("id(item:2)", "2"), ("xs[item()]", "10")] {
        let value = env
            .compile(source)
            .unwrap()
            .evaluate_prepared_value(&input)
            .unwrap();
        assert_eq!(value.to_json(100).unwrap(), expected.as_bytes(), "{source}");
    }
}

#[test]
fn shape_checks_follow_index_brackets_until_a_condition() {
    let shape = Shape::context([("value", Shape::number())], []).unwrap();
    let env = Environment::from_declarations([Declaration::new("p", shape)]).unwrap();
    for source in ["p.missing", "[10][p.missing]", "[[10]][[1][p.missing]]"] {
        let error = env.compile(source).err().unwrap();
        let start = source.find("missing").unwrap();
        assert_eq!(error.code, "MISSING_FIELD", "{source}");
        assert_eq!(
            (error.span.start, error.span.end),
            (start, start + 7),
            "{source}"
        );
    }
    for source in [
        "[{p:{missing:1}}][p.missing = 1]",
        "[{p:{missing:1}}][[1][p.missing] = 1]",
        "[{p:{missing:1}}][count([[10]][[1][p.missing]]) = 1]",
    ] {
        let value = env.compile(source).unwrap().evaluate_value().unwrap();
        assert_eq!(
            value.to_json(100).unwrap(),
            br#"[{"p":{"missing":1}}]"#,
            "{source}"
        );
    }
}

#[test]
fn sequential_parser_retains_row_resolution_for_each_expression() {
    let env = Environment::new(["i"]).unwrap();
    let input = env.prepare_input([("i", Value::from(1))]).unwrap();
    let mut reader = env.expression_parser(
        "[{x:2}][x>1]\nfor k in [1] return [10,20][i]\nif true then [{y:3}][y=3] else []",
    );
    for expected in [r#"[{"x":2}]"#, "[10]", r#"[{"y":3}]"#] {
        let (parsed, next) = reader.expression().unwrap();
        let value = parsed.compile().evaluate_prepared_value(&input).unwrap();
        assert_eq!(value.to_json(100).unwrap(), expected.as_bytes());
        reader = next;
    }
    assert!(reader.at_end());
}

#[test]
fn inspection_exposes_row_names_with_their_outer_definition() {
    let env = Environment::new(["xs", "x", "i"]).unwrap();
    let source = "for n in [1] return [xs[(x) > n and missing = item],xs[i],xs[n]]";
    let parsed = env
        .parse(source.as_bytes(), CompileOptions::default())
        .unwrap();
    let ExpressionKind::Iteration { body, .. } = parsed.expression().kind() else {
        panic!("expected an iteration");
    };
    let ExpressionKind::List(list) = body.kind() else {
        panic!("expected a list");
    };
    let mut items = list.items();
    let ExpressionKind::Filter { condition, .. } = items.next().unwrap().kind() else {
        panic!("expected a condition");
    };
    let ExpressionKind::Binary { left, right, .. } = condition.kind() else {
        panic!("expected and");
    };
    let ExpressionKind::Binary {
        left: x, right: n, ..
    } = left.kind()
    else {
        panic!("expected a comparison");
    };
    let ExpressionKind::Binary {
        left: missing,
        right: item,
        ..
    } = right.kind()
    else {
        panic!("expected a comparison");
    };
    let ExpressionKind::RowName {
        name: "x",
        outer: Some(outer),
    } = x.kind()
    else {
        panic!("expected a row name with an input");
    };
    assert!(matches!(outer.kind(), ExpressionKind::Input("x")));
    assert_eq!(&source[outer.span().start..outer.span().end], "x");
    assert!(matches!(
        n.kind(),
        ExpressionKind::RowName { name: "n", outer: Some(outer) }
            if matches!(outer.kind(), ExpressionKind::Local)
    ));
    assert!(matches!(
        missing.kind(),
        ExpressionKind::RowName {
            name: "missing",
            outer: None
        }
    ));
    assert!(matches!(item.kind(), ExpressionKind::Local));

    let ExpressionKind::Index { index, .. } = items.next().unwrap().kind() else {
        panic!("expected an index");
    };
    assert!(matches!(index.kind(), ExpressionKind::Input("i")));
    let ExpressionKind::Index { index, .. } = items.next().unwrap().kind() else {
        panic!("expected an index");
    };
    assert!(matches!(index.kind(), ExpressionKind::Local));
    assert!(items.next().is_none());
}
