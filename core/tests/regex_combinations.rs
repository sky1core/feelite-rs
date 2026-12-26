// SPDX-License-Identifier: Apache-2.0
// Expected results come from the matcher and the grammar below, written from
// XPath F&O 2.0 §7.6 and XML Schema 1.0 Appendix F.
use feelite::{Environment, EvaluationOutcome, PreparedInput, Program, Value};
use std::{collections::BTreeSet, fmt::Write};

#[derive(Clone, Debug)]
enum Node {
    Char(char),
    Dot,
    Class {
        negated: bool,
        members: &'static str,
    },
    Start,
    End,
    Group(Box<Node>),
    Seq(Vec<Node>),
    Alt(Vec<Node>),
    Repeat(Box<Node>, &'static str),
    Reference(usize),
}
use Node::{Alt, Char, Class, Dot, End, Group, Reference, Repeat, Seq, Start};

fn group(inner: Node) -> Node {
    Group(Box::new(inner))
}

fn repeat(inner: Node, quantifier: &'static str) -> Node {
    if quantifier.is_empty() {
        inner
    } else {
        Repeat(Box::new(inner), quantifier)
    }
}

fn bounds(quantifier: &str) -> (usize, usize, bool) {
    let lazy = quantifier.len() > 1 && quantifier.ends_with('?');
    let body = if lazy {
        &quantifier[..quantifier.len() - 1]
    } else {
        quantifier
    };
    let (minimum, maximum) = match body {
        "?" => (0, 1),
        "*" => (0, usize::MAX),
        "+" => (1, usize::MAX),
        _ => {
            let digits = &body[1..body.len() - 1];
            match digits.split_once(',') {
                None => (digits.parse().unwrap(), digits.parse().unwrap()),
                Some((low, "")) => (low.parse().unwrap(), usize::MAX),
                Some((low, high)) => (low.parse().unwrap(), high.parse().unwrap()),
            }
        }
    };
    (minimum, maximum, lazy)
}

fn write_pattern(node: &Node, out: &mut String) {
    match node {
        Char('\n') => out.push_str(r"\n"),
        Char(ch) => out.push(*ch),
        Dot => out.push('.'),
        Class { negated, members } => {
            write!(out, "[{}{members}]", if *negated { "^" } else { "" }).unwrap();
        }
        Start => out.push('^'),
        End => out.push('$'),
        Group(inner) => {
            out.push('(');
            write_pattern(inner, out);
            out.push(')');
        }
        Seq(nodes) => nodes.iter().for_each(|node| write_pattern(node, out)),
        Alt(branches) => {
            for (index, branch) in branches.iter().enumerate() {
                if index > 0 {
                    out.push('|');
                }
                write_pattern(branch, out);
            }
        }
        Repeat(inner, quantifier) => {
            write_pattern(inner, out);
            out.push_str(quantifier);
        }
        Reference(number) => write!(out, "\\{number}").unwrap(),
    }
}

fn groups(node: &Node) -> usize {
    match node {
        Group(inner) => 1 + groups(inner),
        Repeat(inner, _) => groups(inner),
        Seq(nodes) | Alt(nodes) => nodes.iter().map(groups).sum(),
        _ => 0,
    }
}

fn references(node: &Node, found: &mut BTreeSet<usize>) {
    match node {
        Reference(number) => {
            found.insert(*number);
        }
        Group(inner) | Repeat(inner, _) => references(inner, found),
        Seq(nodes) | Alt(nodes) => nodes.iter().for_each(|node| references(node, found)),
        _ => {}
    }
}

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
struct State {
    position: usize,
    captures: Vec<Option<(usize, usize)>>,
}

#[derive(Clone, Copy, Default)]
struct Flags {
    insensitive: bool,
    multiline: bool,
    dotall: bool,
}

struct Matcher<'a> {
    input: Vec<char>,
    flags: Flags,
    referenced: &'a BTreeSet<usize>,
}

impl Matcher<'_> {
    fn same(&self, left: char, right: char) -> bool {
        left == right || self.flags.insensitive && left.eq_ignore_ascii_case(&right)
    }

    fn one(&self, state: &State, accepts: impl Fn(char) -> bool) -> Vec<State> {
        match self.input.get(state.position) {
            Some(&ch) if accepts(ch) => vec![State {
                position: state.position + 1,
                captures: state.captures.clone(),
            }],
            _ => Vec::new(),
        }
    }

    fn atom(&self, node: &Node, state: &State) -> Vec<State> {
        let at = state.position;
        let holds = match node {
            Char(ch) => return self.one(state, |actual| self.same(*ch, actual)),
            Dot => {
                return self.one(state, |ch| self.flags.dotall || !matches!(ch, '\n' | '\r'));
            }
            Class { negated, members } => {
                return self.one(state, |ch| {
                    members.chars().any(|member| self.same(member, ch)) != *negated
                });
            }
            Reference(number) => {
                let text =
                    state.captures[number - 1].map_or(&[][..], |(from, to)| &self.input[from..to]);
                let rest = &self.input[at..];
                let same = rest.len() >= text.len()
                    && text.iter().zip(rest).all(|(a, b)| self.same(*a, *b));
                return if same {
                    vec![State {
                        position: at + text.len(),
                        captures: state.captures.clone(),
                    }]
                } else {
                    Vec::new()
                };
            }
            Start => {
                at == 0
                    || self.flags.multiline && at < self.input.len() && self.input[at - 1] == '\n'
            }
            // F&O §7.6.1.1: a final newline does not start or end a further line.
            End if self.flags.multiline => match self.input.get(at) {
                Some(ch) => *ch == '\n',
                None => self.input.last() != Some(&'\n'),
            },
            End => at == self.input.len(),
            _ => unreachable!("compound nodes are matched by the callers"),
        };
        if holds {
            vec![state.clone()]
        } else {
            Vec::new()
        }
    }

    fn captured(&self, from: usize, number: usize, mut state: State) -> State {
        state.captures[number - 1] = Some((from, state.position));
        state
    }

    /// Every state a node can reach. A quantifier admits each count in its
    /// bounds, so its result is the union over those counts.
    fn reachable(&self, node: &Node, first: usize, from: &BTreeSet<State>) -> BTreeSet<State> {
        match node {
            Group(inner) => from
                .iter()
                .flat_map(|start| {
                    self.reachable(inner, first + 1, &BTreeSet::from([start.clone()]))
                        .into_iter()
                        .map(|state| self.captured(start.position, first, state))
                })
                .collect(),
            Seq(nodes) => {
                let mut number = first;
                let mut states = from.clone();
                for node in nodes {
                    states = self.reachable(node, number, &states);
                    number += groups(node);
                }
                states
            }
            Alt(branches) => {
                let mut number = first;
                let mut states = BTreeSet::new();
                for branch in branches {
                    states.append(&mut self.reachable(branch, number, from));
                    number += groups(branch);
                }
                states
            }
            Repeat(inner, quantifier) => {
                let (minimum, maximum, _) = bounds(quantifier);
                let mut current = from.clone();
                for _ in 0..minimum {
                    current = self.reachable(inner, first, &current);
                }
                let mut all = current.clone();
                let mut count = minimum;
                while count < maximum && !current.is_empty() {
                    let next = self.reachable(inner, first, &current);
                    current = next.difference(&all).cloned().collect();
                    all.extend(current.iter().cloned());
                    count += 1;
                }
                all
            }
            _ => from
                .iter()
                .flat_map(|state| self.atom(node, state))
                .collect(),
        }
    }

    /// The states in order of preference: earlier branches first, more
    /// iterations first for a greedy quantifier and fewer first otherwise.
    fn preferred(&self, node: &Node, first: usize, state: &State) -> Vec<State> {
        match node {
            Group(inner) => self
                .preferred(inner, first + 1, state)
                .into_iter()
                .map(|end| self.captured(state.position, first, end))
                .collect(),
            Seq(nodes) => {
                let mut number = first;
                let mut states = vec![state.clone()];
                for node in nodes {
                    states = states
                        .iter()
                        .flat_map(|state| self.preferred(node, number, state))
                        .collect();
                    number += groups(node);
                }
                states
            }
            Alt(branches) => {
                let mut number = first;
                let mut states = Vec::new();
                for branch in branches {
                    states.extend(self.preferred(branch, number, state));
                    number += groups(branch);
                }
                states
            }
            Repeat(inner, quantifier) => {
                self.iterations(inner, first, bounds(quantifier), 0, state, false)
            }
            _ => self.atom(node, state),
        }
    }

    fn iterations(
        &self,
        inner: &Node,
        first: usize,
        limits: (usize, usize, bool),
        count: usize,
        state: &State,
        ended: bool,
    ) -> Vec<State> {
        let (minimum, maximum, lazy) = limits;
        let further = || {
            self.preferred(inner, first, state)
                .iter()
                .flat_map(|next| {
                    let ended = next.position == state.position && !self.empties(state, next);
                    self.iterations(inner, first, limits, count + 1, next, ended)
                })
                .collect::<Vec<_>>()
        };
        if count < minimum {
            return further();
        }
        let mut states = vec![state.clone()];
        if count < maximum && !ended {
            if lazy {
                states.extend(further());
            } else {
                states.splice(0..0, further());
            }
        }
        states
    }

    fn empties(&self, before: &State, after: &State) -> bool {
        let empty = |span: &Option<(usize, usize)>| span.is_none_or(|(from, to)| from == to);
        self.referenced.iter().any(|number| {
            !empty(&before.captures[number - 1]) && empty(&after.captures[number - 1])
        })
    }
}

struct Case {
    root: Node,
    text: String,
    groups: usize,
    referenced: BTreeSet<usize>,
}

impl Case {
    fn new(root: Node) -> Self {
        let mut text = String::new();
        write_pattern(&root, &mut text);
        let mut referenced = BTreeSet::new();
        references(&root, &mut referenced);
        Self {
            text,
            groups: groups(&root),
            referenced,
            root,
        }
    }

    fn matcher(&self, input: &str, flags: Flags) -> Matcher<'_> {
        Matcher {
            input: input.chars().collect(),
            flags,
            referenced: &self.referenced,
        }
    }

    fn state(&self, position: usize) -> State {
        State {
            position,
            captures: vec![None; self.groups],
        }
    }

    fn matches(&self, input: &str, flags: Flags) -> bool {
        let matcher = self.matcher(input, flags);
        let starts = (0..=matcher.input.len()).map(|at| self.state(at)).collect();
        !matcher.reachable(&self.root, 1, &starts).is_empty()
    }

    fn segments(&self, input: &str, flags: Flags) -> (Vec<String>, Vec<String>) {
        let matcher = self.matcher(input, flags);
        let text = |from: usize, to: usize| matcher.input[from..to].iter().collect::<String>();
        let (mut between, mut found) = (Vec::new(), Vec::new());
        let (mut from, mut at) = (0, 0);
        while at < matcher.input.len() {
            let Some(end) = matcher
                .preferred(&self.root, 1, &self.state(at))
                .into_iter()
                .next()
            else {
                at += 1;
                continue;
            };
            between.push(text(from, at));
            let mut shown = String::new();
            for capture in &end.captures {
                let (from, to) = capture.unwrap_or((0, 0));
                write!(shown, "<{}>", text(from, to)).unwrap();
            }
            found.push(format!("{shown}!"));
            at = end.position;
            from = at;
        }
        between.push(text(from, matcher.input.len()));
        (between, found)
    }
}

struct Evaluator {
    environment: Environment,
    matches: Program,
    replace: Program,
    split: Program,
}

fn string(text: &str) -> Value {
    Value::new_string(text.as_bytes()).unwrap()
}

impl Evaluator {
    fn new() -> Self {
        let environment = Environment::new(["inputs", "pattern", "shown", "flags"]).unwrap();
        let program = |source| environment.compile(source).unwrap();
        Self {
            matches: program("for text in inputs return matches(text, pattern, flags)"),
            replace: program("for text in inputs return replace(text, pattern, shown, flags)"),
            split: program("for text in inputs return split(text, pattern)"),
            environment,
        }
    }

    fn input(&self, inputs: &[String], case: &str, groups: usize, flags: &str) -> PreparedInput {
        let shown = (1..=groups).fold(String::new(), |shown, n| format!("{shown}<${n}>")) + "!";
        self.environment
            .prepare_input([
                (
                    "inputs",
                    Value::new_list(inputs.iter().map(|text| string(text)).collect()).unwrap(),
                ),
                ("pattern", string(case)),
                ("shown", string(&shown)),
                ("flags", string(flags)),
            ])
            .unwrap()
    }

    fn check(&self, root: Node, inputs: &[String], flags: &str) {
        let case = Case::new(root);
        let set = Flags {
            insensitive: flags.contains('i'),
            multiline: flags.contains('m'),
            dotall: flags.contains('s'),
        };
        let prepared = self.input(inputs, &case.text, case.groups, flags);
        let list = |program: &Program| {
            let value = program.evaluate_prepared_value(&prepared);
            let value =
                value.unwrap_or_else(|error| panic!("{:?} {flags:?}: {error:?}", case.text));
            assert_eq!(value.as_list().unwrap().len(), inputs.len());
            value
        };
        let actual = list(&self.matches);
        for (input, actual) in inputs.iter().zip(actual.as_list().unwrap()) {
            assert_eq!(
                actual.as_bool(),
                Some(case.matches(input, set)),
                "matches({input:?}, {:?}, {flags:?})",
                case.text
            );
        }
        let programs: &[_] = if flags.is_empty() {
            &[&self.replace, &self.split]
        } else {
            &[&self.replace]
        };
        if case.matches("", set) {
            for program in programs {
                let outcome = program.evaluate_prepared(&prepared);
                assert!(
                    matches!(&outcome, Ok(EvaluationOutcome::NullWithError(error))
                        if error.code == "INVALID_ARGUMENT"
                            && &*error.cause == "XPath2.0/FORX0003"),
                    "{:?} {flags:?}: {outcome:?}",
                    case.text
                );
            }
            return;
        }
        let expected = inputs
            .iter()
            .map(|input| case.segments(input, set))
            .collect::<Vec<_>>();
        let replaced = list(&self.replace);
        for ((input, (between, found)), actual) in inputs
            .iter()
            .zip(&expected)
            .zip(replaced.as_list().unwrap())
        {
            let joined = between
                .iter()
                .zip(found.iter().map(String::as_str).chain([""]))
                .fold(String::new(), |out, (text, found)| out + text + found);
            assert_eq!(
                actual.as_str(),
                Some(joined.as_str()),
                "replace({input:?}, {:?}, {flags:?})",
                case.text
            );
        }
        if flags.is_empty() {
            let separated = list(&self.split);
            for ((input, (between, _)), actual) in inputs
                .iter()
                .zip(&expected)
                .zip(separated.as_list().unwrap())
            {
                let actual = actual.as_list().unwrap().iter();
                let actual = actual
                    .map(|part| part.as_str().unwrap())
                    .collect::<Vec<_>>();
                let expected = if input.is_empty() { &[][..] } else { between };
                assert_eq!(actual, expected, "split({input:?}, {:?})", case.text);
            }
        }
    }
}

fn texts(alphabet: &str, longest: usize) -> Vec<String> {
    let mut all = vec![String::new()];
    let mut from = 0;
    for _ in 0..longest {
        let next = all[from..]
            .iter()
            .flat_map(|text| alphabet.chars().map(move |ch| format!("{text}{ch}")))
            .collect::<Vec<_>>();
        from = all.len();
        all.extend(next);
    }
    all
}

const QUANTIFIERS: [&str; 18] = [
    "", "?", "*", "+", "{0}", "{1}", "{2}", "{0,2}", "{1,2}", "{2,}", "??", "*?", "+?", "{0}?",
    "{2}?", "{0,2}?", "{1,2}?", "{2,}?",
];
const FEW: [&str; 7] = ["", "?", "*", "+?", "{2}", "{0,2}?", "{1,}"];

fn atoms() -> Vec<Node> {
    let empty = || Seq(Vec::new());
    let optional = |ch, quantifier| repeat(Char(ch), quantifier);
    vec![
        Char('a'),
        Dot,
        Class {
            negated: false,
            members: "ab",
        },
        Class {
            negated: true,
            members: "a",
        },
        group(empty()),
        group(Char('a')),
        group(Alt(vec![Char('a'), Char('b')])),
        group(Alt(vec![Char('a'), empty()])),
        group(Alt(vec![empty(), Char('a')])),
        group(Alt(vec![Char('a'), Seq(vec![Char('a'), Char('b')])])),
        group(optional('a', "?")),
        group(optional('a', "*?")),
        group(Alt(vec![group(Char('a')), Char('b')])),
        group(Alt(vec![group(optional('a', "?")), group(Char('b'))])),
    ]
}

#[test]
fn every_atom_with_every_quantifier_matches_replaces_and_splits() {
    let evaluator = Evaluator::new();
    let inputs = texts("ab", 4);
    for atom in atoms() {
        for quantifier in QUANTIFIERS {
            let piece = || repeat(atom.clone(), quantifier);
            let mut shapes = vec![
                piece(),
                Seq(vec![Start, piece(), End]),
                Seq(vec![Char('b'), piece()]),
                Seq(vec![piece(), Char('b')]),
                Alt(vec![piece(), Char('b')]),
                Alt(vec![Char('b'), piece()]),
            ];
            for number in 1..=groups(&atom) {
                shapes.push(Seq(vec![piece(), Reference(number)]));
                shapes.push(Seq(vec![Start, piece(), Reference(number), End]));
                shapes.push(Seq(vec![piece(), Reference(number), Char('b')]));
            }
            for shape in shapes {
                evaluator.check(shape, &inputs, "");
            }
        }
    }
}

#[test]
fn every_pair_of_quantified_pieces_shares_the_input() {
    let evaluator = Evaluator::new();
    let inputs = texts("ab", 3);
    let atoms = atoms();
    let atoms = [0, 1, 5, 8, 10, 12].map(|index: usize| atoms[index].clone());
    for left in &atoms {
        for first in FEW {
            for right in &atoms {
                for second in FEW {
                    let pair = vec![repeat(left.clone(), first), repeat(right.clone(), second)];
                    evaluator.check(Seq(pair.clone()), &inputs, "");
                    let numbers = groups(left) + groups(right);
                    if numbers > 0 {
                        let mut referring = vec![Start];
                        referring.extend(pair);
                        referring.extend([Reference(numbers), End]);
                        evaluator.check(Seq(referring), &inputs, "");
                    }
                }
            }
        }
    }
}

#[test]
fn a_quantified_group_repeats_quantified_pieces() {
    let evaluator = Evaluator::new();
    let inputs = texts("ab", 3);
    for inner in atoms() {
        for first in FEW {
            for second in FEW {
                let nested = repeat(group(repeat(inner.clone(), first)), second);
                for number in 1..=1 + groups(&inner) {
                    evaluator.check(Seq(vec![nested.clone(), Reference(number)]), &inputs, "");
                }
                evaluator.check(nested, &inputs, "");
                let branches = Alt(vec![
                    group(repeat(inner.clone(), first)),
                    group(repeat(Char('b'), first)),
                ]);
                let last = 2 + groups(&inner);
                evaluator.check(
                    Seq(vec![
                        Start,
                        repeat(group(branches), second),
                        Reference(2),
                        Reference(1 + last),
                        End,
                    ]),
                    &inputs,
                    "",
                );
            }
        }
    }
}

#[test]
fn anchors_and_flags_apply_inside_groups_repeats_and_references() {
    let evaluator = Evaluator::new();
    let inputs = texts("aA\n", 3);
    let class = |negated| Class {
        negated,
        members: "a",
    };
    let shapes = [
        Seq(vec![Start, Char('a')]),
        Seq(vec![Char('a'), End]),
        Seq(vec![Start, Dot, End]),
        Seq(vec![Start, repeat(Dot, "+"), End]),
        Seq(vec![Dot, Dot]),
        class(false),
        class(true),
        Seq(vec![group(Char('a')), Reference(1)]),
        Seq(vec![group(Dot), Reference(1)]),
        Seq(vec![group(Seq(vec![Start, Char('a')])), Dot]),
        repeat(
            group(Alt(vec![Seq(vec![Start, Char('a')]), Char('A')])),
            "{2}",
        ),
        repeat(
            group(Seq(vec![Char('a'), End, repeat(Char('\n'), "?")])),
            "+",
        ),
        Alt(vec![Seq(vec![Char('A'), End]), Seq(vec![Start, Char('a')])]),
        Seq(vec![Start, repeat(class(true), "*"), Char('a')]),
        Seq(vec![Char('\n'), Start]),
        Seq(vec![End, Char('\n')]),
        Seq(vec![Start, End]),
        repeat(group(Start), "*"),
    ];
    for shape in shapes {
        for flags in 0..8 {
            let flags = ["i", "m", "s"]
                .iter()
                .enumerate()
                .filter(|(bit, _)| flags >> bit & 1 == 1)
                .map(|(_, flag)| *flag)
                .collect::<String>();
            evaluator.check(shape.clone(), &inputs, &flags);
        }
    }
}

#[test]
fn the_x_flag_removes_white_space_outside_classes_only() {
    let evaluator = Evaluator::new();
    let inputs = texts(r" a[]\", 2);
    let outcome = |pattern: &str, flags: &str| {
        let prepared = evaluator.input(&inputs, pattern, 0, flags);
        let value = evaluator.matches.evaluate_prepared_value(&prepared);
        let value = value.unwrap_or_else(|error| panic!("{pattern:?} {flags:?}: {error:?}"));
        let items = value.as_list().unwrap().iter();
        items
            .map(|item| item.as_bool().unwrap())
            .collect::<Vec<_>>()
    };
    // A class stays whole. White space may stand between any other characters.
    // Next to its parts, every piece names the texts that it matches.
    type Piece = (&'static [&'static str], &'static [&'static str]);
    let pieces: [Piece; 14] = [
        (&["a"], &["a"]),
        (&["\\", "["], &["["]),
        (&["\\", "]"], &["]"]),
        (&["\\", "\\"], &["\\"]),
        (&["\\", "s"], &[" "]),
        (&["a", "?"], &["", "a"]),
        (&["(", "a", "|", "\\", "[", ")"], &["a", "["]),
        (&["a", "{", "2", "}"], &["aa"]),
        (&["[ ]"], &[" "]),
        (&["[a ]"], &["a", " "]),
        (&["[^ ]"], &["a", "[", "]", "\\"]),
        (&[r"[\[ ]"], &["[", " "]),
        (&[r"[ \]]"], &[" ", "]"]),
        (&["[a-z-[ a]]"], &[]),
    ];
    for (first, starts) in pieces {
        for (second, ends) in pieces {
            let parts = [first, second].concat();
            let matched = |text: &String| {
                let mut pairs = starts
                    .iter()
                    .flat_map(|start| ends.iter().map(move |end| (start, end)));
                pairs.any(|(start, end)| text.contains(&format!("{start}{end}")))
            };
            let required = inputs.iter().map(matched).collect::<Vec<_>>();
            assert_eq!(outcome(&parts.concat(), ""), required, "{parts:?}");
            for space in [" ", "\t", "\n", "\r"] {
                let everywhere = format!("{space}{}{space}", parts.join(space));
                assert_eq!(outcome(&everywhere, "x"), required, "{everywhere:?}");
            }
            for at in 0..=parts.len() {
                let once = [&parts[..at], &[" "], &parts[at..]].concat().concat();
                assert_eq!(outcome(&once, "x"), required, "{once:?}");
            }
        }
    }
}

#[test]
fn every_class_accepts_the_characters_its_parts_name() {
    const TEXTS: &str = "abcdefkABCDEFK\u{212a}1-^[]\\ éÉ";
    // Members, and what the i flag adds to the characters written themselves.
    const PARTS: [(&str, &str, &str); 11] = [
        ("a", "a", "A"),
        ("C", "C", "c"),
        ("k", "k", "K\u{212a}"),
        ("^", "^", ""),
        ("b-d", "bcd", "BCD"),
        ("a-a", "a", "A"),
        (r"\--1", "-1", ""),
        (r"\]-a", "]^a", "A"),
        (r"\[\\", r"[\", ""),
        (r"\d", "1", ""),
        (r"\p{Ll}", "abcdefké", ""),
    ];
    struct Set {
        text: String,
        members: String,
    }
    // A dash is a member next to either end; a subtracted class is last.
    fn class(negated: bool, body: &Set, subtracted: Option<&Set>) -> Set {
        let sign = if negated { "^" } else { "" };
        let end = subtracted.map_or(String::new(), |set| format!("-{}", set.text));
        let members = TEXTS
            .chars()
            .filter(|&ch| body.members.contains(ch) != negated)
            .filter(|&ch| subtracted.is_none_or(|set| !set.members.contains(ch)))
            .collect();
        Set {
            text: format!("[{sign}{}{end}]", body.text),
            members,
        }
    }
    let environment = Environment::new(["text", "pattern", "flags"]).unwrap();
    let program = environment
        .compile(r#"replace(text, pattern, "", flags)"#)
        .unwrap();
    for flags in ["", "i"] {
        let set = |before: &str, parts: &[(&str, &str, &str)], after: &str| {
            let (mut text, mut members) = (before.to_owned(), format!("{before}{after}"));
            for (part, named, variants) in parts {
                text.push_str(part);
                members.push_str(named);
                if flags == "i" {
                    members.push_str(variants);
                }
            }
            text.push_str(after);
            Set { text, members }
        };
        let mut bodies = vec![set("-", &[], "")];
        for first in PARTS {
            for (before, after) in [("", ""), ("-", ""), ("", "-"), ("-", "-")] {
                if before.is_empty() && first.0 == "^" {
                    continue;
                }
                bodies.push(set(before, &[first], after));
                bodies.extend(PARTS.map(|second| set(before, &[first, second], after)));
            }
        }
        let outer = set("", &[("a-f", "abcdef", "ABCDEF")], "-");
        let mut subtracted = Vec::new();
        for negated in [false, true] {
            for body in [
                set("", &PARTS[..1], ""),
                set("-", &[], ""),
                set("", &PARTS[1..2], "-"),
                set("", &PARTS[9..10], ""),
            ] {
                let inner = class(negated, &body, None);
                subtracted.push(class(false, &outer, Some(&inner)));
                subtracted.push(inner);
            }
        }
        for body in &bodies {
            for negated in [false, true] {
                for removed in std::iter::once(None).chain(subtracted.iter().map(Some)) {
                    let Set { text, members } = class(negated, body, removed);
                    let slots = [
                        ("text", string(TEXTS)),
                        ("pattern", string(&text)),
                        ("flags", string(flags)),
                    ];
                    let input = environment.prepare_input(slots).unwrap();
                    let left = program.evaluate_prepared_value(&input);
                    let left = left.unwrap_or_else(|error| panic!("{text:?} {flags:?}: {error:?}"));
                    let required = TEXTS.replace(|ch| members.contains(ch), "");
                    assert_eq!(left.as_str(), Some(required.as_str()), "{text:?} {flags:?}");
                }
            }
        }
    }
}

#[test]
fn every_one_character_escape_names_its_characters_or_is_refused() {
    let environment = Environment::new(["text", "pattern"]).unwrap();
    let source = r#"replace(text, pattern, "")"#;
    let program = environment.compile(source).unwrap();
    let text = "\t\n\r".chars().chain(' '..='\u{7f}').collect::<String>();
    let punctuation = |ch: char| ch.is_ascii_punctuation() && !"$+<=>^`|~".contains(ch);
    let name_start = |ch: char| ch.is_ascii_alphabetic() || "_:".contains(ch);
    for escaped in text.chars() {
        let named = |ch: char| match escaped {
            'n' => Some(ch == '\n'),
            'r' => Some(ch == '\r'),
            't' => Some(ch == '\t'),
            's' | 'S' => Some(" \t\n\r".contains(ch)),
            'd' | 'D' => Some(ch.is_ascii_digit()),
            'w' | 'W' => Some(!ch.is_ascii_control() && ch != ' ' && !punctuation(ch)),
            'i' | 'I' => Some(name_start(ch)),
            'c' | 'C' => Some(name_start(ch) || ch.is_ascii_digit() || ".-".contains(ch)),
            _ => r"\|.?*+(){}$-[]^"
                .contains(escaped)
                .then_some(ch == escaped),
        };
        for pattern in [format!(r"\{escaped}"), format!(r"[\{escaped}]")] {
            let slots = [("text", string(&text)), ("pattern", string(&pattern))];
            let input = environment.prepare_input(slots).unwrap();
            let outcome = program.evaluate_prepared(&input).unwrap();
            let left = text
                .chars()
                .filter_map(|ch| {
                    let removed = named(ch)? != "SDWIC".contains(escaped);
                    Some(if removed { String::new() } else { ch.into() })
                })
                .collect::<String>();
            match outcome {
                EvaluationOutcome::Value(value) => {
                    assert!(named('a').is_some(), "{pattern:?} was accepted");
                    assert_eq!(value.as_str(), Some(left.as_str()), "{pattern:?}");
                }
                EvaluationOutcome::NullWithError(error) => {
                    assert!(named('a').is_none(), "{pattern:?} was refused: {error:?}");
                    assert_eq!(error.code, "INVALID_ARGUMENT", "{pattern:?}");
                    assert_eq!(error.cause.as_ref(), "XPath2.0/FORX0002", "{pattern:?}");
                    assert_eq!(error.operation.as_ref(), "replace", "{pattern:?}");
                    let place = error.span.start..error.span.end;
                    assert_eq!(place, 0..source.len(), "{pattern:?}");
                }
                outcome => panic!("{pattern:?}: {outcome:?}"),
            }
        }
    }
}

/// All ends of a phrase of the grammar that starts at `at`.
struct Grammar {
    text: Vec<char>,
}

impl Grammar {
    fn literal(&self, at: usize, ch: char) -> Vec<usize> {
        if self.text.get(at) == Some(&ch) {
            vec![at + 1]
        } else {
            Vec::new()
        }
    }

    fn one_or_more(&self, at: usize, phrase: impl Fn(usize) -> Vec<usize>) -> Vec<usize> {
        let mut ends = BTreeSet::new();
        let mut open = phrase(at);
        while let Some(end) = open.pop() {
            if ends.insert(end) {
                open.extend(phrase(end));
            }
        }
        ends.into_iter().collect()
    }

    // regExp ::= branch ( '|' branch )*, branch ::= piece*
    fn regular_expression(&self, at: usize) -> Vec<usize> {
        let mut ends = BTreeSet::new();
        let mut open = self.branch(at);
        while let Some(end) = open.pop() {
            if ends.insert(end) {
                let after = self.literal(end, '|');
                open.extend(after.into_iter().flat_map(|next| self.branch(next)));
            }
        }
        ends.into_iter().collect()
    }

    fn branch(&self, at: usize) -> Vec<usize> {
        let mut ends = self.one_or_more(at, |at| self.piece(at));
        ends.push(at);
        ends
    }

    // piece ::= atom ( quantifier '?'? )?
    fn piece(&self, at: usize) -> Vec<usize> {
        let mut ends = self.atom(at);
        for end in ends.clone() {
            for quantified in self.quantifier(end) {
                ends.push(quantified);
                ends.extend(self.literal(quantified, '?'));
            }
        }
        ends
    }

    // quantifier ::= [?*+] | '{' quantity '}'
    // quantity ::= digits ( ',' digits? )?, with the bounds in order
    fn quantifier(&self, at: usize) -> Vec<usize> {
        match self.text.get(at) {
            Some('?' | '*' | '+') => vec![at + 1],
            Some('{') => {
                let Some(length) = self.text[at..].iter().position(|ch| *ch == '}') else {
                    return Vec::new();
                };
                let body = self.text[at + 1..at + length].iter().collect::<String>();
                let number = |text: &str| {
                    let digits = !text.is_empty() && text.bytes().all(|byte| byte.is_ascii_digit());
                    digits.then(|| text.parse::<u32>().unwrap())
                };
                let valid = match body.split_once(',') {
                    None => number(&body).is_some(),
                    Some((low, "")) => number(low).is_some(),
                    Some((low, high)) => {
                        matches!((number(low), number(high)), (Some(low), Some(high)) if low <= high)
                    }
                };
                if valid {
                    vec![at + length + 1]
                } else {
                    Vec::new()
                }
            }
            _ => Vec::new(),
        }
    }

    // atom ::= Char | charClass | '(' regExp ')' | '^' | '$' | backReference
    fn atom(&self, at: usize) -> Vec<usize> {
        match self.text.get(at) {
            None | Some('?' | '*' | '+' | '{' | '}' | ')' | ']' | '|') => Vec::new(),
            Some('(') => self
                .regular_expression(at + 1)
                .into_iter()
                .flat_map(|end| self.literal(end, ')'))
                .collect(),
            Some('[') => self.class(at),
            Some('\\') => self.escape(at),
            Some(_) => vec![at + 1],
        }
    }

    // In four characters only `()` can close group 1 before `\1`.
    fn escape(&self, at: usize) -> Vec<usize> {
        let single = |ch: &char| r"\|.?*+(){}$-[]^".contains(*ch);
        match self.text.get(at + 1) {
            Some(ch) if single(ch) => vec![at + 2],
            Some('1') if self.text[..at] == ['(', ')'] => vec![at + 2],
            _ => Vec::new(),
        }
    }

    // charClassExpr ::= '[' charGroup ']'
    // charGroup ::= '^'? posCharGroup ( '-' charClassExpr )?
    fn class(&self, at: usize) -> Vec<usize> {
        let mut ends = BTreeSet::new();
        for open in self.literal(at, '[') {
            let first = open + usize::from(self.text.get(open) == Some(&'^'));
            for end in self.one_or_more(first, |at| self.member(first, at)) {
                ends.extend(self.literal(end, ']'));
                for dash in self.literal(end, '-') {
                    for inner in self.class(dash) {
                        ends.extend(self.literal(inner, ']'));
                    }
                }
            }
        }
        ends.into_iter().collect()
    }

    // A dash stands for itself only at the start or the end of the group.
    fn member(&self, first: usize, at: usize) -> Vec<usize> {
        let endpoint = |at: usize| match self.text.get(at) {
            None | Some('-' | '[' | ']') => None,
            Some('\\') => self
                .escape(at)
                .first()
                .copied()
                .filter(|_| self.text.get(at + 1) != Some(&'1')),
            Some(_) => Some(at + 1),
        };
        let Some(end) = endpoint(at) else {
            let closes = |at: usize| match self.text.get(at) {
                Some(']') => true,
                Some('-') => self.text.get(at + 1) == Some(&'['),
                _ => false,
            };
            return if self.text.get(at) == Some(&'-') && (at == first || closes(at + 1)) {
                vec![at + 1]
            } else {
                Vec::new()
            };
        };
        let mut ends = vec![end];
        if self.text.get(end) == Some(&'-')
            && let Some(high) = endpoint(end + 1)
        {
            let value = |end: usize| self.text[end - 1];
            if value(end) <= value(high) {
                ends.push(high);
            }
        }
        ends
    }

    fn accepts(text: &str) -> bool {
        let grammar = Self {
            text: text.chars().collect(),
        };
        let end = grammar.text.len();
        grammar.regular_expression(0).contains(&end)
    }
}

#[test]
fn every_short_pattern_text_is_accepted_exactly_when_the_grammar_derives_it() {
    let environment = Environment::new(["pattern"]).unwrap();
    let program = environment.compile(r#"matches("a", pattern)"#).unwrap();
    let mut patterns = texts(r"a1()|*?{}[]^-\,$", 4);
    patterns.extend(texts(r"ab-^[]\", 5).iter().map(|body| format!("[{body}]")));
    patterns.extend(
        texts("12,", 4)
            .iter()
            .flat_map(|body| ["", "?", "*", "{1}"].map(|suffix| format!("a{{{body}}}{suffix}"))),
    );
    let mut accepted = 0;
    for pattern in patterns {
        let input = environment
            .prepare_input([("pattern", string(&pattern))])
            .unwrap();
        let valid = Grammar::accepts(&pattern);
        accepted += usize::from(valid);
        match program.evaluate_prepared(&input).unwrap() {
            EvaluationOutcome::Value(value) => {
                assert!(
                    valid && value.as_bool().is_some(),
                    "{pattern:?} was accepted"
                );
            }
            EvaluationOutcome::NullWithError(error) => {
                assert_eq!(error.code, "INVALID_ARGUMENT", "{pattern:?}");
                assert!(!valid, "{pattern:?} was refused: {error:?}");
            }
            outcome => panic!("{pattern:?}: {outcome:?}"),
        }
    }
    assert!(accepted > 1_000);
}
