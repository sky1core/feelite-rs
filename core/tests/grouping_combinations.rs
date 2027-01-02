// SPDX-License-Identifier: Apache-2.0
// DMN 1.6 grammar rule 2: a parenthesized expression is the expression inside.
use feelite::{Diagnostic, EvaluationOutcome, compile};
use std::collections::BTreeMap;

/// A text whose `§` marks stand for operands. Each operand has the lowest
/// precedence level that needs no parentheses there.
struct Form {
    text: &'static str,
    level: u8,
    slots: &'static [u8],
}

const fn form(text: &'static str, level: u8, slots: &'static [u8]) -> Form {
    Form { text, level, slots }
}

const FORMS: [Form; 50] = [
    form("§ or §", 1, &[1, 2]),
    form("§ and §", 2, &[2, 3]),
    form("§ = §", 3, &[3, 4]),
    form("§ != §", 3, &[3, 4]),
    form("§ < §", 3, &[3, 4]),
    form("§ >= §", 3, &[3, 4]),
    form("§ in §", 3, &[3, 4]),
    form("§ + §", 4, &[4, 5]),
    form("§ - §", 4, &[4, 5]),
    form("§ * §", 5, &[5, 6]),
    form("§ / §", 5, &[5, 6]),
    form("§ ** §", 6, &[6, 7]),
    form("-§", 7, &[7]),
    form("§ instance of number", 7, &[8]),
    form("§ instance of Null", 7, &[8]),
    form("§.a", 9, &[9]),
    form("§[§]", 9, &[9, 0]),
    form("§[item > §]", 9, &[9, 4]),
    form("§[item = § or item.a = §]", 9, &[9, 4, 4]),
    form("[§, §]", 9, &[0, 0]),
    form("[1, 2, 3][§]", 9, &[0]),
    form("{a: §, b: §}", 9, &[0, 0]),
    form("{a: §, b: a}.b", 9, &[0]),
    form("if § then § else §", 0, &[0, 0, 0]),
    form("for i in § return §", 0, &[0, 0]),
    form("for i in § return [i, §]", 0, &[0, 0]),
    form("for i in §..§ return i", 0, &[0, 0]),
    form("some i in § satisfies §", 0, &[0, 0]),
    form("every i in § satisfies i = §", 0, &[0, 4]),
    form("count(§)", 9, &[0]),
    form("sum(§)", 9, &[0]),
    form("sum(§, §)", 9, &[0, 0]),
    form("max(§, §)", 9, &[0, 0]),
    form("all(§, §)", 9, &[0, 0]),
    form("not(§)", 9, &[0]),
    form("abs(§)", 9, &[0]),
    form("abs(n: §)", 9, &[0]),
    form("decimal(§, §)", 9, &[0, 0]),
    form("decimal(scale: §, n: §)", 9, &[0, 0]),
    form("string(§)", 9, &[0]),
    form("contains(§, §)", 9, &[0, 0]),
    form("substring(§, §, §)", 9, &[0, 0, 0]),
    form("append(§, §)", 9, &[0, 0]),
    form("concatenate(§, §)", 9, &[0, 0]),
    form("list contains(§, §)", 9, &[0, 0]),
    form("is(§, §)", 9, &[0, 0]),
    form("get value(§, §)", 9, &[0, 0]),
    form("matches(§, §)", 9, &[0, 0]),
    form("missing(§)", 9, &[0]),
    form("§[count([{}][active]) > 0]", 9, &[9]),
];

const LEAVES: [(&str, u8); 13] = [
    ("1", 8),
    ("[1, 2]", 9),
    ("null", 9),
    (r#""a""#, 9),
    ("true", 9),
    ("{a: 1}", 9),
    ("2", 8),
    ("[true, null]", 9),
    ("0.5", 8),
    ("[{a: 1}, {b: 2}]", 9),
    ("false", 9),
    ("[]", 9),
    ("[[1]]", 9),
];

/// A program text and the byte range of every operand in it.
#[derive(Clone)]
struct Text {
    source: String,
    level: u8,
    operands: Vec<(usize, usize)>,
}

fn leaf(index: usize) -> Text {
    let (source, level) = LEAVES[index % LEAVES.len()];
    Text {
        source: source.to_owned(),
        level,
        operands: Vec::new(),
    }
}

fn fill(form: &Form, operands: Vec<Text>) -> Text {
    let mut source = String::new();
    let mut ranges = Vec::new();
    let mut pieces = form.text.split('§');
    source.push_str(pieces.next().unwrap());
    assert_eq!(operands.len(), form.slots.len());
    for ((operand, needed), piece) in operands.iter().zip(form.slots).zip(pieces) {
        let grouped = operand.level < *needed;
        if grouped {
            source.push('(');
        }
        let from = source.len();
        source.push_str(&operand.source);
        ranges.push((from, source.len()));
        ranges.extend(operand.operands.iter().map(|(a, b)| (from + a, from + b)));
        if grouped {
            source.push(')');
        }
        source.push_str(piece);
    }
    Text {
        source,
        level: form.level,
        operands: ranges,
    }
}

type Issue = (String, String, String, String, usize, usize);

#[derive(Debug, PartialEq, Eq)]
struct Observation {
    kind: &'static str,
    value: Vec<u8>,
    issue: Option<Issue>,
}

/// `original` gives the offset before the added parentheses.
fn observe(source: &str, original: impl Fn(usize) -> usize) -> Observation {
    let issue = |d: Diagnostic| {
        (
            d.code.into_owned(),
            d.operation.into_string(),
            d.message.into_string(),
            d.cause.into_string(),
            original(d.span.start),
            original(d.span.end),
        )
    };
    let seen = |kind, value, issue| Observation { kind, value, issue };
    let program = match compile(source) {
        Ok(program) => program,
        Err(error) => return seen("refused", Vec::new(), Some(issue(error))),
    };
    match program.evaluate() {
        Ok(EvaluationOutcome::Value(value)) => {
            seen("value", value.to_json(usize::MAX).unwrap(), None)
        }
        Ok(EvaluationOutcome::NullWithError(error)) => {
            seen("error", Vec::new(), Some(issue(error)))
        }
        Ok(EvaluationOutcome::Invalid { error, .. }) => {
            seen("invalid", Vec::new(), Some(issue(error)))
        }
        outcome => panic!("{source}: {outcome:?}"),
    }
}

fn check(text: &Text, kinds: &mut BTreeMap<&'static str, usize>) {
    let plain = observe(&text.source, |offset| offset);
    *kinds.entry(plain.kind).or_default() += 1;
    let whole = (0, text.source.len());
    for &(from, to) in text.operands.iter().chain([&whole]) {
        for (open, close) in [("(", ")"), ("((", "))"), ("( /* 가 */ ", "\n)")] {
            let (before, rest) = text.source.split_at(from);
            let (inside, after) = rest.split_at(to - from);
            let grouped = format!("{before}{open}{inside}{close}{after}");
            let original = |offset: usize| {
                let inner = from + open.len();
                let outer = inner + inside.len();
                if offset <= inner {
                    offset.min(from)
                } else if offset <= outer {
                    offset - open.len()
                } else {
                    to.max(offset.saturating_sub(open.len() + close.len()))
                }
            };
            assert_eq!(
                observe(&grouped, original),
                plain,
                "{grouped}\nagainst\n{}",
                text.source
            );
        }
    }
}

#[test]
fn parentheses_around_any_operand_keep_the_value_and_the_diagnostic() {
    let mut kinds = BTreeMap::new();
    for (row, outer) in FORMS.iter().enumerate() {
        for first in 0..LEAVES.len() {
            for step in [0, 1, 5] {
                let operands = (0..outer.slots.len()).map(|slot| leaf(first + slot * step));
                check(&fill(outer, operands.collect()), &mut kinds);
            }
        }
        for slot in 0..outer.slots.len() {
            for (column, inner) in FORMS.iter().enumerate() {
                for turn in 0..3 {
                    let seed = row + column + slot + turn * 4;
                    let nested = (0..inner.slots.len()).map(|at| leaf(seed + at));
                    let nested = fill(inner, nested.collect());
                    let mut operands = (0..outer.slots.len())
                        .map(|at| leaf(seed + 6 + at))
                        .collect::<Vec<_>>();
                    operands[slot] = nested;
                    check(&fill(outer, operands), &mut kinds);
                }
            }
        }
    }
    for kind in ["value", "error", "invalid", "refused"] {
        assert!(kinds[kind] > 500, "{kinds:?}");
    }
}

#[test]
fn parentheses_keep_the_places_where_the_outermost_context_is_read() {
    let definition = |open: &str, close: &str| {
        [
            format!("{{f: {open}function(a, b) a - b{close}, r: f(3, 1)}}.r"),
            format!("{{f: function(a, b) {open}a - b{close}, r: f(3, 1)}}.r"),
            format!("{{f: function(a, b) a - b, r: {open}f(3, 1){close}}}.r"),
            format!("{{f: function(a, b) a - b, r: f({open}3{close}, {open}1{close})}}.r"),
            format!("{{f: function(a, b) a - b, r: f(b: {open}1{close}, a: {open}3{close})}}.r"),
            format!("{open}{{f: function(a, b) a - b, r: f(3, 1)}}{close}.r"),
            format!("{open}{{f: function(a, b) a - b, r: f(3, 1)}}.r{close}"),
        ]
    };
    for (open, close) in [("", ""), ("(", ")"), ("((", "))"), ("( ", " )")] {
        for source in definition(open, close) {
            let value = compile(&source).unwrap().evaluate_value().unwrap();
            assert_eq!(value.to_json(usize::MAX).unwrap(), b"2", "{source}");
        }
    }
    // Everywhere else a definition is refused, with or without parentheses.
    for text in [
        "§",
        "[§]",
        "{a: [§]}",
        "{a: {f: §}}",
        "{f: §}.f",
        "{f: if true then § else null}",
        "{f: function(b) §}",
        "count(§)",
        "[1][§]",
        "§ = 1",
        "for i in [1] return §",
        "{f: -§}",
    ] {
        for (open, close) in [("", ""), ("(", ")"), ("((", "))")] {
            let source = text.replace('§', &format!("{open}function(a) a{close}"));
            let error = compile(&source).err().unwrap_or_else(|| panic!("{source}"));
            assert_eq!(error.code, "SUBSET_UNSUPPORTED", "{source}");
        }
    }
}
