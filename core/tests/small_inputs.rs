// SPDX-License-Identifier: Apache-2.0
//! All small inputs of an operation against a model written from its
//! definition. The model uses only integers, Rust strings and item classes.
use feelite::{EvaluationOutcome, Value, compile};

const FAR: [i64; 8] = [
    i64::MIN,
    i64::MIN + 1,
    -(1 << 32),
    -(1 << 31),
    1 << 31,
    1 << 32,
    i64::MAX - 1,
    i64::MAX,
];

fn run(source: &str) -> EvaluationOutcome {
    compile(source).unwrap().evaluate().unwrap()
}

fn yields(source: &str, json: &str) {
    match run(source) {
        EvaluationOutcome::Value(value) => {
            let required = Value::from_json(json.as_bytes()).unwrap();
            let written =
                |value: Value| String::from_utf8(value.to_json(usize::MAX).unwrap()).unwrap();
            assert_eq!(written(value), written(required), "{source}");
        }
        outcome => panic!("{source} requires {json}: {outcome:?}"),
    }
}

fn fails(source: &str, code: &str) {
    let error = match run(source) {
        EvaluationOutcome::Invalid { error, .. } if code == "SUBSET_UNSUPPORTED" => error,
        EvaluationOutcome::NullWithError(error) if code != "SUBSET_UNSUPPORTED" => error,
        outcome => panic!("{source} requires {code}: {outcome:?}"),
    };
    assert_eq!(error.code, code, "{source}");
    assert_eq!((error.span.start, error.span.end), (0, source.len()));
}

fn in_domain(source: &str, json: Option<&str>) {
    match json {
        Some(json) => yields(source, json),
        None => fails(source, "INVALID_ARGUMENT"),
    }
}

fn list(items: &[&str]) -> String {
    format!("[{}]", items.join(","))
}

/// JSON text as a FEEL literal, whose keys are names.
fn literal(json: &str) -> String {
    let mut parts = json.split('"');
    let mut literal = String::from(parts.next().unwrap());
    while let Some(string) = parts.next() {
        let after = parts.next().unwrap();
        if after.starts_with(':') {
            literal += string;
        } else {
            literal += &text(string);
        }
        literal += after;
    }
    literal
}

fn text(part: &str) -> String {
    format!("\"{part}\"")
}

/// Every sequence of at most `longest` items.
fn sequences<T: Copy>(items: &[T], longest: usize) -> Vec<Vec<T>> {
    let mut all = vec![Vec::new()];
    let mut start = 0;
    for _ in 0..longest {
        let end = all.len();
        for index in start..end {
            for &item in items {
                let mut longer = all[index].clone();
                longer.push(item);
                all.push(longer);
            }
        }
        start = end;
    }
    all
}

/// `count / 10^places` as a JSON number.
fn decimal(count: i128, places: usize) -> String {
    let sign = if count < 0 { "-" } else { "" };
    let digits = format!("{:0width$}", count.unsigned_abs(), width = places + 1);
    let (whole, fraction) = digits.split_at(digits.len() - places);
    if places == 0 {
        format!("{sign}{whole}")
    } else {
        format!("{sign}{whole}.{fraction}")
    }
}

fn half_even(dividend: i128, divisor: i128) -> i128 {
    let quotient = dividend.div_euclid(divisor);
    match (2 * dividend.rem_euclid(divisor)).cmp(&divisor) {
        std::cmp::Ordering::Less => quotient,
        std::cmp::Ordering::Greater => quotient + 1,
        std::cmp::Ordering::Equal => quotient + quotient.rem_euclid(2),
    }
}

fn near(limit: i64) -> impl Iterator<Item = i64> {
    (-limit..=limit).chain(FAR)
}

/// The start as an offset from the front, when `position` is in `[-L..L]`
/// without zero.
fn offset(position: i64, length: usize) -> Option<usize> {
    let length = i64::try_from(length).unwrap();
    let offset = match position {
        0 => return None,
        1.. => position - 1,
        _ => position.checked_add(length)?,
    };
    (0..length)
        .contains(&offset)
        .then(|| usize::try_from(offset).unwrap())
}

/// The part of `count` items after `at`, when `count` is in `[1..E]`.
fn part<T>(items: &[T], at: Option<usize>, count: i64) -> Option<&[T]> {
    let count = usize::try_from(count).ok().filter(|&count| count > 0)?;
    items[at?..].get(..count)
}

#[test]
fn list_positions() {
    let all = ["1", "\"b\"", "{\"c\":3}", "[4]", "null"];
    for length in 0..=all.len() {
        let items = &all[..length];
        let source = literal(&list(items));
        for position in near(7) {
            let at = offset(position, length);
            let changed = |change: fn(&mut Vec<&str>, usize)| {
                at.map(|at| {
                    let mut items = items.to_vec();
                    change(&mut items, at);
                    list(&items)
                })
            };
            yields(
                &format!("{source}[{position}]"),
                at.map_or("null", |at| items[at]),
            );
            in_domain(
                &format!("list replace({source},{position},9)"),
                changed(|items, at| items[at] = "9").as_deref(),
            );
            in_domain(
                &format!("insert before({source},{position},9)"),
                changed(|items, at| items.insert(at, "9")).as_deref(),
            );
            in_domain(
                &format!("remove({source},{position})"),
                changed(|items, at| _ = items.remove(at)).as_deref(),
            );
            in_domain(
                &format!("sublist({source},{position})"),
                at.map(|at| list(&items[at..])).as_deref(),
            );
            for count in near(7) {
                in_domain(
                    &format!("sublist({source},{position},{count})"),
                    part(items, at, count).map(list).as_deref(),
                );
            }
        }
    }
}

#[test]
fn string_positions() {
    let all = ["a", "é", "한", "𝒳", "e", "\u{301}"];
    for length in 0..=all.len() {
        let items = &all[..length];
        let source = text(&items.concat());
        yields(&format!("string length({source})"), &length.to_string());
        for position in near(8) {
            let at = offset(position, length);
            in_domain(
                &format!("substring({source},{position})"),
                at.map(|at| text(&items[at..].concat())).as_deref(),
            );
            for count in near(8) {
                in_domain(
                    &format!("substring({source},{position},{count})"),
                    part(items, at, count)
                        .map(|part| text(&part.concat()))
                        .as_deref(),
                );
            }
        }
    }
}

#[test]
fn string_searches() {
    let letters = ["a", "b", "é"];
    let concat = |parts: Vec<Vec<&str>>| -> Vec<(Vec<char>, String)> {
        parts
            .into_iter()
            .map(|part| (part.concat().chars().collect(), text(&part.concat())))
            .collect()
    };
    let inputs = concat(sequences(&letters, 4));
    let matches = concat(sequences(&letters, 2));
    let text = |part: &[char]| text(&part.iter().collect::<String>());
    for (input, source) in &inputs {
        for (needle, wanted) in &matches {
            let found = (0..=input.len()).find(|&at| input[at..].starts_with(needle));
            let ends =
                input.len() >= needle.len() && input[input.len() - needle.len()..] == needle[..];
            for (name, holds) in [
                ("contains", found.is_some()),
                ("starts with", found == Some(0)),
                ("ends with", ends),
            ] {
                yields(&format!("{name}({source},{wanted})"), &holds.to_string());
            }
            let before = found.map_or(&input[..0], |at| &input[..at]);
            yields(
                &format!("substring before({source},{wanted})"),
                &text(before),
            );
            let after = found.map_or(&input[..0], |at| &input[at + needle.len()..]);
            yields(&format!("substring after({source},{wanted})"), &text(after));
        }
    }
}

#[test]
fn string_orders() {
    let all: Vec<String> = sequences(&["A", "a", "é", "\u{ffff}", "𝒳"], 2)
        .into_iter()
        .map(|part| part.concat())
        .collect();
    for left in &all {
        for right in &all {
            let order = left.chars().cmp(right.chars());
            for (operator, holds) in [
                ("=", order.is_eq()),
                ("!=", order.is_ne()),
                ("<", order.is_lt()),
                ("<=", order.is_le()),
                (">", order.is_gt()),
                (">=", order.is_ge()),
            ] {
                yields(
                    &format!("\"{left}\"{operator}\"{right}\""),
                    &holds.to_string(),
                );
            }
            for (name, holds) in [
                ("before", order.is_lt()),
                ("after", order.is_gt()),
                ("coincides", order.is_eq()),
                ("is", order.is_eq()),
            ] {
                yields(
                    &format!("{name}(\"{left}\",\"{right}\")"),
                    &holds.to_string(),
                );
            }
            yields(
                &format!("\"{left}\"+\"{right}\""),
                &text(&format!("{left}{right}")),
            );
        }
        let (least, greatest) = all.iter().fold((left, left), |(least, greatest), item| {
            (least.min(item), greatest.max(item))
        });
        let joined = all
            .iter()
            .map(|item| text(item))
            .chain([text(left)])
            .collect::<Vec<_>>()
            .join(",");
        yields(&format!("min([{joined}])"), &text(least));
        yields(&format!("max({joined})"), &text(greatest));
    }
}

#[test]
fn string_joins() {
    for items in sequences(&["\"a\"", "\"\"", "\"é,\"", "null"], 4) {
        let source = list(&items);
        let present: Vec<&str> = items
            .iter()
            .filter(|&&item| item != "null")
            .map(|item| item.trim_matches('"'))
            .collect();
        yields(&format!("string join({source})"), &text(&present.concat()));
        for delimiter in ["", ",", "--"] {
            yields(
                &format!("string join({source},\"{delimiter}\")"),
                &text(&present.join(delimiter)),
            );
        }
    }
}

#[test]
fn list_functions_over_equal_and_unequal_items() {
    // Items of one class are equal.
    let all = [
        (0, "1", "1"),
        (0, "1.0", "1"),
        (1, "\"1\"", "\"1\""),
        (2, "null", "null"),
        (3, "[1]", "1"),
        (3, "[[1.0][1]]", "1"),
        (4, "[]", ""),
        (5, "{a:1,b:2}", "{\"a\":1,\"b\":2}"),
        (5, "{b:2,a:1}", "{\"b\":2,\"a\":1}"),
        (6, "true", "true"),
    ];
    let json = |items: &[usize]| {
        let items: Vec<&str> = items
            .iter()
            .map(|&item| match all[item] {
                (3, ..) => "[1]",
                (4, ..) => "[]",
                (_, _, json) => json,
            })
            .collect();
        list(&items)
    };
    let source = |items: &[usize]| {
        let items: Vec<&str> = items.iter().map(|&item| all[item].1).collect();
        list(&items)
    };
    let firsts = |items: &[usize]| {
        let mut classes = Vec::new();
        let mut firsts = items.to_vec();
        firsts.retain(|&item| {
            let new = !classes.contains(&all[item].0);
            classes.push(all[item].0);
            new
        });
        firsts
    };
    let indices: Vec<usize> = (0..all.len()).collect();
    for items in sequences(&indices, 3) {
        let list_source = source(&items);
        yields(&format!("count({list_source})"), &items.len().to_string());
        yields(
            &format!("distinct values({list_source})"),
            &json(&firsts(&items)),
        );
        let reversed: Vec<usize> = items.iter().rev().copied().collect();
        yields(&format!("reverse({list_source})"), &json(&reversed));
        let flat: Vec<&str> = items
            .iter()
            .map(|&item| all[item].2)
            .filter(|item| !item.is_empty())
            .collect();
        yields(&format!("flatten({list_source})"), &list(&flat));
        for (class, wanted, _) in all {
            let found: Vec<String> = (1..)
                .zip(&items)
                .filter(|&(_, &item)| all[item].0 == class)
                .map(|(position, _): (usize, _)| position.to_string())
                .collect();
            yields(
                &format!("list contains({list_source},{wanted})"),
                &(!found.is_empty()).to_string(),
            );
            yields(
                &format!("index of({list_source},{wanted})"),
                &format!("[{}]", found.join(",")),
            );
        }
    }
    let short = sequences(&indices, 2);
    for left in &short {
        for right in &short {
            let both = [&left[..], &right[..]].concat();
            let arguments = format!("{},{}", source(left), source(right));
            yields(&format!("concatenate({arguments})"), &json(&both));
            yields(&format!("union({arguments})"), &json(&firsts(&both)));
        }
        for &item in &indices {
            let longer = [&left[..], &[item, 0]].concat();
            yields(
                &format!("append({},{},1)", source(left), all[item].1),
                &json(&longer),
            );
        }
    }
}

#[derive(Clone)]
enum Item {
    Null,
    Boolean,
    Number,
    String,
    List(Vec<Item>),
    Context(Vec<(&'static str, Item)>),
}

struct Mismatch;

fn equal(left: &Item, right: &Item) -> Result<bool, Mismatch> {
    use Item::{Boolean, Context, List, Null, Number, String};
    match (left, right) {
        (Null, Null) | (Boolean, Boolean) | (Number, Number) | (String, String) => Ok(true),
        (Null, _) | (_, Null) => Ok(false),
        (List(left), List(right)) if left.len() != right.len() => Ok(false),
        (List(left), List(right)) => {
            for (left, right) in left.iter().zip(right) {
                if !equal(left, right)? {
                    return Ok(false);
                }
            }
            Ok(true)
        }
        (Context(left), Context(right)) => {
            let sorted = |entries: &Vec<(&'static str, Item)>| {
                let mut entries = entries.clone();
                entries.sort_by_key(|entry| entry.0);
                entries
            };
            let (left, right) = (sorted(left), sorted(right));
            if !left.iter().map(|e| e.0).eq(right.iter().map(|e| e.0)) {
                return Ok(false);
            }
            for ((_, left), (_, right)) in left.iter().zip(&right) {
                if !equal(left, right)? {
                    return Ok(false);
                }
            }
            Ok(true)
        }
        _ => Err(Mismatch),
    }
}

fn item_source(item: &Item) -> String {
    let join = |items: Vec<String>| items.join(",");
    match item {
        Item::Null => "null".into(),
        Item::Boolean => "true".into(),
        Item::Number => "1".into(),
        Item::String => "\"a\"".into(),
        Item::List(items) => format!("[{}]", join(items.iter().map(item_source).collect())),
        Item::Context(entries) => {
            let entries = entries
                .iter()
                .map(|(key, item)| format!("{key}:{}", item_source(item)));
            format!("{{{}}}", join(entries.collect()))
        }
    }
}

#[test]
fn equality_of_nested_values() {
    let atoms = [Item::Null, Item::Boolean, Item::Number, Item::String];
    let mut items = atoms.to_vec();
    items.push(Item::List(Vec::new()));
    items.push(Item::Context(Vec::new()));
    for one in &atoms {
        items.push(Item::List(vec![one.clone()]));
        for key in ["a", "b"] {
            items.push(Item::Context(vec![(key, one.clone())]));
        }
        for two in &atoms {
            let (one, two) = (one.clone(), two.clone());
            items.push(Item::List(vec![one.clone(), two.clone()]));
            items.push(Item::Context(vec![("a", one.clone()), ("b", two.clone())]));
            items.push(Item::Context(vec![("b", two), ("a", one)]));
        }
    }
    let nested: Vec<Item> = items
        .iter()
        .step_by(3)
        .flat_map(|item| {
            [
                Item::List(vec![item.clone()]),
                Item::Context(vec![("a", item.clone())]),
            ]
        })
        .collect();
    items.extend(nested);
    let items: Vec<(String, Item)> = items
        .into_iter()
        .map(|item| (item_source(&item), item))
        .collect();
    for (left_source, left) in &items {
        for (right_source, right) in &items {
            let same = matches!(equal(left, right), Ok(true));
            for (operator, wanted) in [("=", true), ("!=", false)] {
                let source = format!("{left_source}{operator}{right_source}");
                match equal(left, right) {
                    Ok(equal) => yields(&source, &(equal == wanted).to_string()),
                    Err(Mismatch) => fails(&source, "TYPE_MISMATCH"),
                }
            }
            for source in [
                format!("is({left_source},{right_source})"),
                format!("list contains([{left_source}],{right_source})"),
                format!("count(distinct values([{left_source},{right_source}]))=1"),
            ] {
                yields(&source, &same.to_string());
            }
        }
    }
}

#[test]
fn boolean_lists() {
    for items in sequences(&["true", "false", "null"], 4) {
        let every = |wanted| items.iter().all(|&item| item == wanted);
        let has = |wanted| items.contains(&wanted);
        let all = if has("false") {
            "false"
        } else if every("true") {
            "true"
        } else {
            "null"
        };
        let any = if has("true") {
            "true"
        } else if every("false") {
            "false"
        } else {
            "null"
        };
        let source = list(&items);
        yields(&format!("all({source})"), all);
        yields(&format!("any({source})"), any);
        yields(&format!("every x in {source} satisfies x"), all);
        yields(&format!("some x in {source} satisfies x"), any);
        if items.len() > 1 {
            yields(&format!("all({})", items.join(",")), all);
            yields(&format!("any({})", items.join(",")), any);
            yields(&items.join(" and "), all);
            yields(&items.join(" or "), any);
        }
    }
}

#[test]
fn rounding_functions() {
    for count in -260..=260_i128 {
        let number = decimal(count, 2);
        for scale in -3..=3_i32 {
            let unit = 10_i128.pow(u32::try_from((2 - scale).max(0)).unwrap());
            let (low, rest) = (count.div_euclid(unit), count.rem_euclid(unit));
            let high = low + i128::from(rest != 0);
            let (toward_zero, from_zero) = if count < 0 { (high, low) } else { (low, high) };
            let nearest = |tie| match (2 * rest).cmp(&unit) {
                std::cmp::Ordering::Less => low,
                std::cmp::Ordering::Equal => tie,
                std::cmp::Ordering::Greater => high,
            };
            for (name, rounded) in [
                ("floor", low),
                ("ceiling", high),
                ("round up", from_zero),
                ("round down", toward_zero),
                ("round half up", nearest(from_zero)),
                ("round half down", nearest(toward_zero)),
                ("decimal", half_even(count, unit)),
            ] {
                let json = decimal(rounded * unit, 2);
                yields(&format!("{name}({number},{scale})"), &json);
                if scale == 0 && name != "decimal" {
                    yields(&format!("{name}({number})"), &json);
                }
            }
        }
    }
}

#[test]
fn integer_parts_of_quotients() {
    for left in -30..=30_i128 {
        let dividend = decimal(left * 25, 2);
        let integral = left % 4 == 0;
        for (name, holds) in [("odd", left % 8 != 0), ("even", left % 8 == 0)] {
            in_domain(
                &format!("{name}({dividend})"),
                integral.then(|| holds.to_string()).as_deref(),
            );
        }
        yields(&format!("abs({dividend})"), &decimal(left.abs() * 25, 2));
        for right in -30..=30_i128 {
            let source = format!("modulo({dividend},{})", decimal(right * 25, 2));
            if right == 0 {
                fails(&source, "DIVISION_BY_ZERO");
                continue;
            }
            let rest = left.rem_euclid(right.abs());
            let rest = if right < 0 && rest != 0 {
                rest + right
            } else {
                rest
            };
            yields(&source, &decimal(rest * 25, 2));
        }
    }
}

/// The decimal places of a rounded result without options.
const SCALE: u32 = 19;

/// The result is a multiple of `10^-SCALE` at most two units from the root of
/// `part / whole`, and the root itself when it is a finite decimal. `whole`
/// divides 48, so a rational root is a finite decimal.
fn is_root(source: &str, (part, whole): (i128, i128)) {
    let EvaluationOutcome::Value(value) = run(source) else {
        panic!("{source}: no value");
    };
    let written = String::from_utf8(value.to_json(usize::MAX).unwrap()).unwrap();
    let (integer, fraction) = written.split_once('.').unwrap_or((&written, ""));
    let missing = SCALE.checked_sub(fraction.len() as u32).expect(source);
    let units = format!("{integer}{fraction}")
        .parse::<u128>()
        .expect(source)
        .checked_mul(10_u128.pow(missing))
        .expect(source);
    let (part, whole) = (part.unsigned_abs(), whole.unsigned_abs());
    let unit = 10_u128.pow(SCALE);
    let product = |left: u128, right: u128| {
        let (low, high) = left.carrying_mul(right, 0);
        (high, low)
    };
    let required = product(unit * unit, part);
    let square = |units: u128| product(units, units.checked_mul(whole).expect(source));
    assert!(
        square(units.saturating_sub(2)) <= required && required <= square(units + 2),
        "{source}: {written}"
    );
    let root = (part * whole).isqrt();
    if root * root == part * whole {
        assert_eq!(units * whole, root * unit, "{source}: {written}");
    }
}

#[test]
fn numeric_lists() {
    // The items are halves.
    for halves in sequences(&[-5, -2, 0, 1, 2, 7_i128], 4) {
        let items: Vec<String> = halves.iter().map(|&half| decimal(half * 5, 1)).collect();
        let source = items.join(",");
        let check = |name: &str, json: &str| {
            yields(&format!("{name}([{source}])"), json);
            if !halves.is_empty() {
                yields(&format!("{name}({source})"), json);
            }
        };
        let mut sorted = halves.clone();
        sorted.sort_unstable();
        let mut modes = sorted.clone();
        modes.dedup();
        let times = |wanted: i128| halves.iter().filter(|&&half| half == wanted).count();
        let most = modes.iter().map(|&half| times(half)).max().unwrap_or(0);
        modes.retain(|&half| times(half) == most);
        let modes: Vec<String> = modes.iter().map(|&half| decimal(half * 5, 1)).collect();
        check("mode", &format!("[{}]", modes.join(",")));
        let (Some(&least), Some(&greatest)) = (sorted.first(), sorted.last()) else {
            for name in ["min", "max", "sum", "mean", "median", "product", "stddev"] {
                check(name, "null");
            }
            continue;
        };
        let count = halves.len();
        let sum: i128 = halves.iter().sum();
        check("min", &decimal(least * 5, 1));
        check("max", &decimal(greatest * 5, 1));
        check("sum", &decimal(sum * 5, 1));
        let middle = sorted[count / 2] + sorted[(count - 1) / 2];
        check("median", &decimal(middle * 25, 2));
        let product: i128 = halves.iter().map(|&half| half * 5).product();
        check("product", &decimal(product, count));
        let n = count as i128;
        check(
            "mean",
            &decimal(half_even(sum * 10_i128.pow(SCALE), 2 * n), SCALE as usize),
        );
        if count == 1 {
            check("stddev", "null");
        } else {
            let squares: i128 = halves.iter().map(|&half| half * half).sum();
            let variance = (n * squares - sum * sum, 4 * n * (n - 1));
            is_root(&format!("stddev([{source}])"), variance);
            is_root(&format!("stddev({source})"), variance);
        }
    }
}

#[test]
fn numeric_ranges() {
    for start in -4..=4_i32 {
        for end in start..=4 {
            let items = |change: fn(i32) -> i32| {
                let items: Vec<String> = (start..=end).map(|at| change(at).to_string()).collect();
                format!("[{}]", items.join(","))
            };
            yields(
                &format!("for i in {start}..{end} return i"),
                &items(|at| at),
            );
            yields(
                &format!("for i in {start}..{end} return i*i-1"),
                &items(|at| at * at - 1),
            );
            if start < end {
                match run(&format!("for i in {end}..{start} return i")) {
                    EvaluationOutcome::Invalid { error, .. } => {
                        assert_eq!(error.code, "SUBSET_UNSUPPORTED");
                    }
                    outcome => panic!("{end}..{start}: {outcome:?}"),
                }
            }
        }
    }
}

type Entries<'a> = Vec<(&'a str, &'a str)>;

fn entries_json(entries: &[(&str, &str)]) -> String {
    let entries: Vec<String> = entries
        .iter()
        .map(|(key, value)| format!("\"{key}\":{value}"))
        .collect();
    format!("{{{}}}", entries.join(","))
}

fn put<'a>(entries: &[(&'a str, &'a str)], key: &'a str, value: &'a str) -> Entries<'a> {
    let mut entries = entries.to_vec();
    match entries.iter_mut().find(|entry| entry.0 == key) {
        Some(entry) => entry.1 = value,
        None => entries.push((key, value)),
    }
    entries
}

#[test]
fn context_functions() {
    let pairs = [("a", "1"), ("b", "2"), ("a", "[]"), ("c", "null")];
    let contexts: Vec<Entries> = sequences(&pairs, 3)
        .into_iter()
        .filter(|entries| {
            (1..entries.len()).all(|at| entries[..at].iter().all(|e| e.0 != entries[at].0))
        })
        .collect();
    for entries in &contexts {
        let json = entries_json(entries);
        let source = literal(&json);
        let records: Vec<String> = entries
            .iter()
            .map(|(key, value)| format!("{{\"key\":\"{key}\",\"value\":{value}}}"))
            .collect();
        let records = format!("[{}]", records.join(","));
        yields(&format!("get entries({source})"), &records);
        yields(&format!("context({})", literal(&records)), &json);
        for key in ["a", "b", "c", "d"] {
            let found = entries.iter().find(|entry| entry.0 == key);
            yields(
                &format!("get value({source},\"{key}\")"),
                found.map_or("null", |entry| entry.1),
            );
            yields(
                &format!("context put({source},\"{key}\",\"v\")"),
                &entries_json(&put(entries, key, "\"v\"")),
            );
            yields(
                &format!("context put({source},[\"{key}\"],\"v\")"),
                &entries_json(&put(entries, key, "\"v\"")),
            );
        }
        for other in &contexts {
            let merged = other.iter().fold(entries.clone(), |merged, (key, value)| {
                put(&merged, key, value)
            });
            yields(
                &format!(
                    "context merge([{source},{}])",
                    literal(&entries_json(other))
                ),
                &entries_json(&merged),
            );
        }
    }
}

#[test]
fn context_put_paths() {
    for (between, result) in [
        ("{}", Ok("{\"b\":9}")),
        ("{\"b\":1}", Ok("{\"b\":9}")),
        ("{\"c\":1}", Ok("{\"c\":1,\"b\":9}")),
        ("{\"b\":{\"b\":1},\"c\":2}", Ok("{\"b\":9,\"c\":2}")),
        ("null", Err("INVALID_ARGUMENT")),
        ("true", Err("INVALID_ARGUMENT")),
        ("1", Err("INVALID_ARGUMENT")),
        ("\"b\"", Err("INVALID_ARGUMENT")),
        ("[]", Err("INVALID_ARGUMENT")),
        ("[1]", Err("INVALID_ARGUMENT")),
        ("[null]", Err("INVALID_ARGUMENT")),
        ("[[{\"b\":1}]]", Err("INVALID_ARGUMENT")),
        ("[{\"b\":1},{\"b\":1}]", Err("INVALID_ARGUMENT")),
        ("[{\"b\":1}]", Err("SUBSET_UNSUPPORTED")),
        ("[{}]", Err("SUBSET_UNSUPPORTED")),
    ] {
        for (context, path) in [
            ("{\"x\":0,\"a\":@,\"y\":[0]}", "\"a\""),
            ("{\"a\":{\"x\":0,\"a\":@},\"y\":[0]}", "\"a\",\"a\""),
            (
                "{\"a\":{\"c\":{\"x\":0,\"a\":@},\"b\":7}}",
                "\"a\",\"c\",\"a\"",
            ),
        ] {
            let source = format!(
                "context put({},[{path},\"b\"],9)",
                literal(&context.replace('@', between))
            );
            match result {
                Ok(result) => yields(&source, &context.replace('@', result)),
                Err(code) => fails(&source, code),
            }
        }
    }
    for path in ["\"a\",\"b\"", "\"a\",\"b\",\"c\""] {
        fails(&format!("context put({{}},[{path}],9)"), "INVALID_ARGUMENT");
    }
}
