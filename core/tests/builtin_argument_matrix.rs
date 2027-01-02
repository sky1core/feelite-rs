// SPDX-License-Identifier: Apache-2.0
use feelite::{EvaluationOutcome, compile};

#[derive(Clone, Copy, PartialEq)]
enum Domain {
    Any,
    Number,
    Integer,
    Text,
    Context,
    List,
    TextList,
    ContextList,
}
use Domain::*;

/// Every form with parameters of fixed domains, and arguments it accepts.
const FORMS: &[(&str, &[(Domain, &str)])] = &[
    ("string", &[(Any, "1")]),
    (
        "number",
        &[(Text, r#""1""#), (Text, r#"" ""#), (Text, r#"".""#)],
    ),
    ("contains", &[(Text, r#""a""#), (Text, r#""a""#)]),
    ("starts with", &[(Text, r#""a""#), (Text, r#""a""#)]),
    ("ends with", &[(Text, r#""a""#), (Text, r#""a""#)]),
    ("substring before", &[(Text, r#""a""#), (Text, r#""a""#)]),
    ("substring after", &[(Text, r#""a""#), (Text, r#""a""#)]),
    ("substring", &[(Text, r#""a""#), (Integer, "1")]),
    (
        "substring",
        &[(Text, r#""a""#), (Integer, "1"), (Integer, "1")],
    ),
    ("string length", &[(Text, r#""a""#)]),
    ("upper case", &[(Text, r#""a""#)]),
    ("lower case", &[(Text, r#""a""#)]),
    ("string join", &[(TextList, r#"["a"]"#)]),
    ("string join", &[(TextList, r#"["a"]"#), (Text, r#""-""#)]),
    ("matches", &[(Text, r#""a""#), (Text, r#""a""#)]),
    (
        "matches",
        &[(Text, r#""a""#), (Text, r#""a""#), (Text, r#""i""#)],
    ),
    (
        "replace",
        &[(Text, r#""a""#), (Text, r#""a""#), (Text, r#""b""#)],
    ),
    (
        "replace",
        &[
            (Text, r#""a""#),
            (Text, r#""a""#),
            (Text, r#""b""#),
            (Text, r#""i""#),
        ],
    ),
    ("split", &[(Text, r#""a""#), (Text, r#""a""#)]),
    ("list contains", &[(List, "[1,2]"), (Any, "1")]),
    ("index of", &[(List, "[1,2]"), (Any, "1")]),
    ("count", &[(List, "[1,2]")]),
    ("distinct values", &[(List, "[1,2]")]),
    ("reverse", &[(List, "[1,2]")]),
    ("flatten", &[(List, "[1,2]")]),
    ("sublist", &[(List, "[1,2]"), (Integer, "1")]),
    (
        "sublist",
        &[(List, "[1,2]"), (Integer, "1"), (Integer, "1")],
    ),
    (
        "insert before",
        &[(List, "[1,2]"), (Integer, "1"), (Any, "1")],
    ),
    (
        "list replace",
        &[(List, "[1,2]"), (Integer, "1"), (Any, "1")],
    ),
    ("remove", &[(List, "[1,2]"), (Integer, "1")]),
    ("decimal", &[(Number, "1"), (Integer, "1")]),
    ("floor", &[(Number, "1")]),
    ("floor", &[(Number, "1"), (Integer, "1")]),
    ("ceiling", &[(Number, "1")]),
    ("ceiling", &[(Number, "1"), (Integer, "1")]),
    ("round up", &[(Number, "1")]),
    ("round up", &[(Number, "1"), (Integer, "1")]),
    ("round down", &[(Number, "1")]),
    ("round down", &[(Number, "1"), (Integer, "1")]),
    ("round half up", &[(Number, "1")]),
    ("round half up", &[(Number, "1"), (Integer, "1")]),
    ("round half down", &[(Number, "1")]),
    ("round half down", &[(Number, "1"), (Integer, "1")]),
    ("abs", &[(Number, "1")]),
    ("modulo", &[(Number, "1"), (Number, "1")]),
    ("div", &[(Number, "1"), (Number, "1")]),
    ("divround", &[(Number, "1"), (Number, "1")]),
    ("sqrt", &[(Number, "1")]),
    ("log", &[(Number, "1")]),
    ("exp", &[(Number, "1")]),
    ("odd", &[(Number, "1")]),
    ("even", &[(Number, "1")]),
    ("is", &[(Any, "1"), (Any, "1")]),
    ("get value", &[(Context, "{k:1}"), (Text, r#""k""#)]),
    ("get entries", &[(Context, "{k:1}")]),
    ("context merge", &[(ContextList, "[{k:1}]")]),
    ("context", &[(ContextList, r#"[{key:"k",value:1}]"#)]),
];

/// The functions that take one list or its items, the item domain and two
/// items of it.
const AGGREGATES: &[(&str, &str, [&str; 2])] = &[
    ("sum", "number", ["1", "2"]),
    ("mean", "number", ["1", "2"]),
    ("median", "number", ["1", "2"]),
    ("mode", "number", ["1", "2"]),
    ("product", "number", ["1", "2"]),
    ("stddev", "number", ["1", "2"]),
    ("min", "number", ["1", "2"]),
    ("max", "number", ["1", "2"]),
    ("min", "string", [r#""a""#, r#""b""#]),
    ("max", "string", [r#""a""#, r#""b""#]),
    ("all", "boolean", ["true", "true"]),
    ("any", "boolean", ["false", "false"]),
];

const ITEMS: &[(&str, &str)] = &[
    ("boolean", "true"),
    ("number", "7"),
    ("string", r#""x""#),
    ("context", "{q:1}"),
];

fn code(source: &str) -> Option<String> {
    let outcome = compile(source)
        .unwrap_or_else(|error| panic!("{source}: {error:?}"))
        .evaluate()
        .unwrap_or_else(|error| panic!("{source}: {error:?}"));
    match outcome {
        EvaluationOutcome::Value(feelite::Value::Null) => Some("value null".to_owned()),
        EvaluationOutcome::Value(_) => None,
        EvaluationOutcome::NullWithError(error) => Some(format!("null {}", error.code)),
        EvaluationOutcome::Invalid { error, .. } => Some(format!("refused {}", error.code)),
        other => panic!("{source}: {other:?}"),
    }
}

fn check(source: &str, expected: Option<&str>) {
    let actual = code(source);
    if expected.is_none() && actual.as_deref() == NULL_VALUE {
        return;
    }
    assert_eq!(actual.as_deref(), expected, "{source}");
}

const ARITY: Option<&str> = Some("null INVALID_ARITY");
const MISMATCH: Option<&str> = Some("null TYPE_MISMATCH");
const NULL_VALUE: Option<&str> = Some("value null");
const NO_CONVERSION: Option<&str> = Some("refused SUBSET_UNSUPPORTED");

/// The outcome for an argument outside its domain. The subset refuses a call
/// that singleton conversion would change, whether to a list or from one.
fn outside(domain: Domain, kind: &str, singleton: bool) -> Option<Option<&'static str>> {
    let item = match domain {
        Any => return None,
        Number | Integer => "number",
        Text => "string",
        Context => "context",
        List if singleton => return None,
        List => return Some(NO_CONVERSION),
        TextList | ContextList => {
            let taken = kind
                == if domain == TextList {
                    "string"
                } else {
                    "context"
                };
            return match (taken, singleton) {
                (true, true) => None,
                (true, false) => Some(NO_CONVERSION),
                (false, _) => Some(MISMATCH),
            };
        }
    };
    match (kind == item, singleton) {
        (true, true) => Some(NO_CONVERSION),
        (true, false) => None,
        (false, _) => Some(MISMATCH),
    }
}

/// Arguments outside a domain, and the outcome for each in a call that
/// otherwise conforms.
fn replacements(domain: Domain) -> Vec<(String, Option<&'static str>)> {
    let mut values = Vec::new();
    for (kind, item) in ITEMS {
        values.extend(
            outside(domain, kind, false)
                .flatten()
                .map(|code| ((*item).to_owned(), Some(code))),
        );
        values.extend(
            outside(domain, kind, true)
                .flatten()
                .map(|code| (format!("[{item}]"), Some(code))),
        );
    }
    if domain == Integer {
        values.push(("1.5".to_owned(), NO_CONVERSION));
        values.push(("[1.5]".to_owned(), NO_CONVERSION));
    }
    values
}

#[test]
fn an_argument_outside_its_domain_is_a_mismatch_unless_a_conversion_would_accept_it() {
    for (name, arguments) in FORMS {
        let call = |position: usize, replacement: &str| {
            let list: Vec<_> = arguments
                .iter()
                .enumerate()
                .map(|(i, (_, sample))| if i == position { replacement } else { sample })
                .collect();
            format!("{name}({})", list.join(","))
        };
        check(&call(usize::MAX, ""), None);
        for (position, (domain, sample)) in arguments.iter().enumerate() {
            for (kind, item) in ITEMS {
                if let Some(expected) = outside(*domain, kind, false) {
                    check(&call(position, item), expected);
                }
                if let Some(expected) = outside(*domain, kind, true) {
                    check(&call(position, &format!("[{item}]")), expected);
                    if expected == NO_CONVERSION {
                        check(&call(position, &format!("[{item},{item}]")), MISMATCH);
                        check(&call(position, &format!("[[{item}]]")), MISMATCH);
                    }
                }
            }
            if *domain == Integer {
                check(&call(position, "1.5"), NO_CONVERSION);
                check(&call(position, "[1.5]"), NO_CONVERSION);
                check(&call(position, "[1.5,1.5]"), MISMATCH);
            }
            if matches!(domain, TextList | ContextList) {
                check(&call(position, &format!("[{sample}]")), NO_CONVERSION);
                check(&call(position, &format!("[{sample},{sample}]")), MISMATCH);
            }
        }
    }
}

#[test]
fn a_mismatch_in_one_argument_outweighs_a_conversion_of_another() {
    for (name, arguments) in FORMS {
        let choices: Vec<Vec<_>> = arguments
            .iter()
            .map(|(domain, sample)| {
                let mut values = replacements(*domain);
                values.push(((*sample).to_owned(), None));
                values.push(("null".to_owned(), None));
                values
            })
            .collect();
        for first in 0..choices.len() {
            for second in first + 1..choices.len() {
                for (left, left_result) in &choices[first] {
                    for (right, right_result) in &choices[second] {
                        let expected = if [left_result, right_result].contains(&&MISMATCH) {
                            MISMATCH
                        } else if [left_result, right_result].contains(&&NO_CONVERSION) {
                            NO_CONVERSION
                        } else {
                            continue;
                        };
                        let values: Vec<_> = arguments
                            .iter()
                            .enumerate()
                            .map(|(i, (_, sample))| match i {
                                _ if i == first => left.as_str(),
                                _ if i == second => right.as_str(),
                                _ => sample,
                            })
                            .collect();
                        check(&format!("{name}({})", values.join(",")), expected);
                    }
                }
            }
        }
    }
}

#[test]
fn every_function_reports_a_wrong_number_of_arguments_the_same_way() {
    let mut names: Vec<_> = FORMS.iter().map(|(name, _)| *name).collect();
    names.extend(["not", "context put", "before", "after", "coincides"]);
    names.sort_unstable();
    names.dedup();
    for name in names {
        let accepted: Vec<usize> = match name {
            "number" => vec![1, 3],
            "not" => vec![1],
            "context put" => vec![3],
            "before" | "after" | "coincides" => vec![2],
            _ => FORMS
                .iter()
                .filter(|(form, _)| *form == name)
                .map(|(_, arguments)| arguments.len())
                .collect(),
        };
        for count in (0..=5).filter(|count| !accepted.contains(count)) {
            check(&format!("{name}({})", vec!["null"; count].join(",")), ARITY);
            check(&format!("{name}({})", vec!["1"; count].join(",")), ARITY);
        }
    }
    for (name, ..) in AGGREGATES {
        check(&format!("{name}()"), ARITY);
    }
    check("append()", ARITY);
    check("{f:function(a) a,r:f()}.r", ARITY);
    check("{f:function(a) a,r:f(1,2)}.r", ARITY);
}

#[test]
fn a_list_and_separate_items_are_classified_alike() {
    for (name, domain, [first, second]) in AGGREGATES {
        let mut calls = vec![
            (format!("{first},{second}"), None),
            (format!("[{first},{second}]"), None),
            (format!("[[{first},{second}]]"), NO_CONVERSION),
            (format!("[[{first}]]"), NO_CONVERSION),
            (format!("[[[{first}]]]"), MISMATCH),
            (format!("[[{first}],[{second}]]"), MISMATCH),
            (format!("[{first}],[{second}]"), NO_CONVERSION),
            (format!("[{first}],{second}"), NO_CONVERSION),
            (format!("{first},[{second}]"), NO_CONVERSION),
            (format!("{first},[{first},{second}]"), MISMATCH),
            (format!("[{first},{second}],{first}"), MISMATCH),
            (format!("{first},[[{second}]]"), MISMATCH),
            (format!("{first},[]"), MISMATCH),
            (format!("[{first},[{second}]]"), MISMATCH),
            ("null".to_owned(), NULL_VALUE),
        ];
        let null_item = if *domain == "boolean" {
            None
        } else {
            NULL_VALUE
        };
        for (left, right) in [(*first, "null"), ("null", *second)] {
            calls.push((format!("{left},{right}"), null_item));
            calls.push((format!("[{left},{right}]"), null_item));
            calls.push((format!("[[{left},{right}]]"), NO_CONVERSION));
        }
        calls.push((format!("null,[{second}]"), NO_CONVERSION));
        calls.push((format!("[{first}],null"), NO_CONVERSION));
        for (_, item) in ITEMS.iter().filter(|(kind, _)| kind != domain) {
            for (left, right) in [(*first, *item), (*item, *second)] {
                calls.push((format!("{left},{right}"), MISMATCH));
                calls.push((format!("[{left},{right}]"), MISMATCH));
                calls.push((format!("[{left}],[{right}]"), MISMATCH));
                calls.push((format!("[[{left},{right}]]"), MISMATCH));
                calls.push((format!("{left},null,{right}"), MISMATCH));
            }
            let alone = !matches!(*name, "min" | "max") || !matches!(*item, "7" | r#""x""#);
            if alone {
                calls.push(((*item).to_owned(), MISMATCH));
                calls.push((format!("[{item}]"), MISMATCH));
                calls.push((format!("[[{item}]]"), MISMATCH));
            }
        }
        for (arguments, expected) in calls {
            check(&format!("{name}({arguments})"), expected);
        }
    }
}

#[test]
fn a_named_list_argument_that_is_not_a_list_is_refused_only_in_the_item_domain() {
    for (name, domain, [first, _]) in AGGREGATES {
        check(&format!("{name}(list:[{first}])"), None);
        check(&format!("{name}(list:{first})"), NO_CONVERSION);
        check(&format!("{name}(list:[[{first}]])"), NO_CONVERSION);
        check(&format!("{name}(list:null)"), NULL_VALUE);
        for (kind, item) in ITEMS {
            let taken = kind == domain
                || matches!(*name, "min" | "max") && matches!(*kind, "number" | "string");
            let expected = if taken { NO_CONVERSION } else { MISMATCH };
            check(&format!("{name}(list:{item})"), expected);
        }
    }
}

#[test]
fn a_function_with_two_overloads_accepts_arguments_of_one_kind() {
    for name in ["before", "after", "coincides"] {
        for (arguments, expected) in [
            ("1,2", None),
            (r#""a","b""#, None),
            (r#"1,"b""#, MISMATCH),
            (r#""a",2"#, MISMATCH),
            ("true,false", MISMATCH),
            ("{},{}", MISMATCH),
            ("1,true", MISMATCH),
            ("[1],2", NO_CONVERSION),
            ("1,[2]", NO_CONVERSION),
            (r#"["a"],["b"]"#, NO_CONVERSION),
            (r#"[1],"b""#, MISMATCH),
            ("[1,2],2", MISMATCH),
            ("[[1]],2", MISMATCH),
        ] {
            check(&format!("{name}({arguments})"), expected);
        }
    }
    for (arguments, expected) in [
        (r#"{},"k",1"#, None),
        (r#"{},["k"],1"#, None),
        ("{},1,1", MISMATCH),
        ("{},[1],1", MISMATCH),
        ("{},{},1", MISMATCH),
        (r#"[{}],"k",1"#, NO_CONVERSION),
        (r#"[{}],["k"],1"#, NO_CONVERSION),
        (r#"1,"k",1"#, MISMATCH),
        (r#"[{},{}],"k",1"#, MISMATCH),
    ] {
        check(&format!("context put({arguments})"), expected);
    }
    for (argument, expected) in [
        ("true", None),
        ("null", None),
        ("1", MISMATCH),
        ("[true]", NO_CONVERSION),
        ("[null]", NO_CONVERSION),
        ("[true,true]", MISMATCH),
        ("[1]", MISMATCH),
        ("[]", MISMATCH),
        ("{}", MISMATCH),
    ] {
        check(&format!("not({argument})"), expected);
    }
}
