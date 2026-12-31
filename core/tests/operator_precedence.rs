// SPDX-License-Identifier: Apache-2.0
use feelite::{
    CompileOptions, Environment, EvaluationOutcome, ExpressionKind, IterationKind, compile,
};
use std::collections::BTreeMap;

// Lowest to highest: the order of the alternatives in DMN 1.6 grammar rules 2 and 4.
const LEVELS: [&[&str]; 6] = [
    &["or"],
    &["and"],
    &["=", "!=", "<", "<=", ">", ">=", "in"],
    &["+", "-"],
    &["*", "/"],
    &["**"],
];
const OPERANDS: [&str; 10] = [
    "true",
    "false",
    "null",
    "0",
    "2",
    "3",
    r#""a""#,
    "[2]",
    "[true]",
    "(10 ** 37 * 10)",
];
const TAILED: [(&str, &str); 8] = [
    ("[2,3]", "[1]"),
    ("[true,2]", "[1]"),
    ("[[2],[3]]", "[1]"),
    ("append([2], 3)", "[1]"),
    ("{a:2}", ".a"),
    ("{a:[2]}", ".a"),
    ("{b:2}", ".a"),
    (r#"context put({a:0}, "a", true)"#, ".a"),
];
const INSTANCES: [&str; 5] = [
    " instance of number",
    " instance of string",
    " instance of boolean",
    " instance of Any",
    " instance of Null",
];

fn observe(source: &str) -> String {
    let program = compile(source).unwrap_or_else(|error| panic!("{source}: {error:?}"));
    match program.evaluate().unwrap() {
        EvaluationOutcome::Value(value) => {
            String::from_utf8(value.to_json(usize::MAX).unwrap()).unwrap()
        }
        EvaluationOutcome::NullWithError(error) => {
            format!("null {} {}", error.code, error.operation)
        }
        EvaluationOutcome::Invalid { error, .. } => {
            format!("invalid {} {}", error.code, error.operation)
        }
        outcome => panic!("{source}: {outcome:?}"),
    }
}

/// Checks that `plain` reads as `expected`, and returns whether `other` differs.
fn reads_as(plain: &str, expected: &str, other: &str) -> bool {
    let actual = observe(plain);
    assert_eq!(actual, observe(expected), "{plain} must read as {expected}");
    actual != observe(other)
}

fn infix() -> impl Iterator<Item = (usize, &'static str)> {
    LEVELS
        .iter()
        .enumerate()
        .flat_map(|(level, operators)| operators.iter().map(move |operator| (level, *operator)))
}

fn tailed() -> impl Iterator<Item = (&'static str, &'static str)> {
    let instances = INSTANCES
        .iter()
        .flat_map(|tail| OPERANDS.iter().map(move |operand| (*operand, *tail)));
    TAILED.into_iter().chain(instances)
}

/// The combinations for which no input separated the two readings.
fn undecided<K: Ord>(decided: BTreeMap<K, bool>) -> Vec<K> {
    decided
        .into_iter()
        .filter_map(|(key, decided)| (!decided).then_some(key))
        .collect()
}

#[test]
fn every_infix_pair_follows_the_grammar_order_and_groups_left() {
    let mut decided = BTreeMap::new();
    for (first_level, first) in infix() {
        for (second_level, second) in infix() {
            let decided = decided.entry((first, second)).or_insert(false);
            for a in OPERANDS {
                for b in OPERANDS {
                    for c in OPERANDS {
                        let plain = format!("{a} {first} {b} {second} {c}");
                        let left = format!("({a} {first} {b}) {second} {c}");
                        let right = format!("{a} {first} ({b} {second} {c})");
                        *decided |= if first_level >= second_level {
                            reads_as(&plain, &left, &right)
                        } else {
                            reads_as(&plain, &right, &left)
                        };
                    }
                }
            }
        }
    }
    // Three-valued `and` and `or` are associative.
    assert_eq!(undecided(decided), [("and", "and"), ("or", "or")]);
}

#[test]
fn unary_minus_binds_tighter_than_every_infix_operator() {
    let mut decided = BTreeMap::new();
    let before = infix()
        .map(|(_, operator)| format!("2 {operator} "))
        .chain([String::new()]);
    for before in before {
        for minus in ["-", "--"] {
            for (_, operator) in infix() {
                let decided = decided.entry((minus, operator)).or_insert(false);
                for a in OPERANDS {
                    for b in OPERANDS {
                        *decided |= reads_as(
                            &format!("{before}{minus}{a} {operator} {b}"),
                            &format!("{before}({minus}{a}) {operator} {b}"),
                            &format!("{before}{minus}({a} {operator} {b})"),
                        );
                    }
                }
            }
        }
    }
    assert_eq!(undecided(decided), []);
}

#[test]
fn operand_tails_bind_tighter_than_every_operator() {
    let mut decided = BTreeMap::new();
    let prefixes = infix()
        .flat_map(|(_, operator)| OPERANDS.map(|a| (operator, format!("{a} {operator} "))))
        .chain([("unary -", "-".to_owned())]);
    for (operator, prefix) in prefixes {
        for (operand, tail) in tailed() {
            *decided.entry((operator, tail)).or_insert(false) |= reads_as(
                &format!("{prefix}{operand}{tail}"),
                &format!("{prefix}({operand}{tail})"),
                &format!("({prefix}{operand}){tail}"),
            );
        }
    }
    assert_eq!(undecided(decided), []);
}

#[test]
fn trailing_bodies_take_the_whole_expression() {
    let env = Environment::new([] as [&str; 0]).unwrap();
    let parsed = env
        .parse(b"for x in [true] return {b:2}.a", CompileOptions::default())
        .unwrap();
    assert!(matches!(
        parsed.expression().kind(),
        ExpressionKind::Iteration {
            kind: IterationKind::For,
            body,
            ..
        } if matches!(body.kind(), ExpressionKind::Member { name: "a", .. })
    ));
    let mut decided = BTreeMap::from([(("for", ".a"), true)]);
    for (form, head) in [
        ("if", "if true then [7] else "),
        ("for", "for x in [true] return "),
        ("some", "some x in [true] satisfies "),
        ("some", "some x in [2,false] satisfies "),
        ("every", "every x in [true] satisfies "),
        ("every", "every x in [false,2] satisfies "),
    ] {
        let mut check = |a: &str, rest: &str, operator| {
            // The outer `x` differs, so an operand read outside the body shows.
            *decided.entry((form, operator)).or_insert(false) |= reads_as(
                &format!("{{x:false, r:{head}{a}{rest}}}.r"),
                &format!("{{x:false, r:{head}({a}{rest})}}.r"),
                &format!("{{x:false, r:({head}{a}){rest}}}.r"),
            );
        };
        for (_, operator) in infix() {
            for a in OPERANDS {
                for b in OPERANDS.into_iter().chain(["x"]) {
                    check(a, &format!(" {operator} {b}"), operator);
                }
            }
        }
        for (operand, tail) in tailed().chain(INSTANCES.map(|tail| ("x", tail))) {
            check(operand, tail, tail);
        }
    }
    assert_eq!(undecided(decided), []);
}

#[test]
fn function_bodies_take_the_whole_expression() {
    let same = |body: &str| {
        let plain = format!("{{f:function() {body}, r:f()}}.r");
        let expected = format!("{{f:function() ({body}), r:f()}}.r");
        assert_eq!(observe(&plain), observe(&expected), "{plain}");
    };
    for (_, operator) in infix() {
        for a in OPERANDS {
            for b in OPERANDS {
                same(&format!("{a} {operator} {b}"));
            }
        }
    }
    for (operand, tail) in tailed() {
        same(&format!("{operand}{tail}"));
    }
}

#[test]
fn unparenthesized_expressions_have_their_calculated_values() {
    for (source, expected) in [
        ("true or false and false", "true"),
        ("1 < 2 = true", "true"),
        ("1 + 2 * 3", "7"),
        ("10 - 4 - 3", "3"),
        ("12 / 3 / 2", "2"),
        ("0 * (10 ** 37 * 10) * (10 ** 37 * 10)", "0"),
        ("2 * 3 ** 2", "18"),
        ("2 ** 3 ** 2", "64"),
        ("-4 ** 2", "16"),
        ("2 ** -3 ** 2", "0.015625"),
        ("2 ** --3 ** 2", "64"),
        ("1 + append([2], 3)[1]", "3"),
        (r#"1 + context put({a:0}, "a", 2).a"#, "3"),
        ("1 instance of number = true", "true"),
        ("1 instance of number instance of boolean", "true"),
        ("1 instance of number[1]", "invalid SUBSET_UNSUPPORTED ["),
        ("if true then [7] else [8][1]", "[7]"),
        ("{x:0, r:some x in [1] satisfies true and x = 1}.r", "true"),
        ("{f:function() [10,20][2], r:f()}.r", "20"),
    ] {
        assert_eq!(observe(source), expected, "{source}");
    }
}
