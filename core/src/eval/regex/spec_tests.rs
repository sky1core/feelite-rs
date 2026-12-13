// SPDX-License-Identifier: Apache-2.0
// Independent examples of XPath F&O 2.0 §7.6 semantics and FEELite resource rules.
use super::*;

// Drive the real evaluator with prepared host values, so literal-escaping
// details do not become part of the independent XPath expectations.
fn execute(
    operation: Operation,
    input: &str,
    pattern: &str,
    replacement: &str,
    flags: &str,
) -> Result<Value, Diagnostic> {
    let (source, names): (&str, &[&str]) = match operation {
        Operation::Matches => ("matches(i, p, f)", &["i", "p", "f"]),
        Operation::Replace => ("replace(i, p, r, f)", &["i", "p", "r", "f"]),
        Operation::Split => ("split(i, p)", &["i", "p"]),
    };
    let env = crate::Environment::new(names.iter().copied()).unwrap();
    let values = [
        ("i", input),
        ("p", pattern),
        ("r", replacement),
        ("f", flags),
    ];
    let prepared = env
        .prepare_input(
            values
                .into_iter()
                .filter(|(name, _)| names.contains(name))
                .map(|(name, value)| (name, Value::String(value.into()))),
        )
        .unwrap();
    let program = env.compile(source).unwrap();
    match program.evaluate_with_options(
        Some(&prepared),
        &EvaluationContext::new(),
        crate::EvaluationOptions::default(),
    ) {
        Ok(crate::EvaluationOutcome::Value(value)) => Ok(value),
        Ok(crate::EvaluationOutcome::NullWithError(d)) => Err(d),
        unexpected => panic!("unexpected public regex outcome: {unexpected:?}"),
    }
}

#[test]
fn xpath_matching_uses_unanchored_search_and_xml_character_sets() {
    for (input, pattern, flags, expected) in [
        ("abracadabra", "bra", "", true),
        ("abracadabra", "^bra", "", false),
        ("line\nword\n", "^word$", "m", true),
        ("alpha\nbeta", "alpha.beta", "s", true),
        ("alpha\nbeta", "alpha.beta", "", false),
        ("name:value", r"^\i\c*$", "", true),
        ("2value", r"^\i\c*$", "", false),
        ("٢३4", r"^\d+$", "", true),
        ("abc🙂", r"^\w+$", "", true),
        ("abc_def", r"^\w+$", "", false),
        (" \n\r\t", r"^\s+$", "", true),
        ("\u{a0}", r"^\s+$", "", false),
        ("bcdf", "^[a-z-[aeiou]]+$", "", true),
        ("bcde", "^[a-z-[aeiou]]+$", "", false),
        ("prefix", "[a-[a]]", "", false),
        ("hello world", r"hello\ sworld", "x", true),
        ("hello world", r"hello[ ]world", "x", true),
    ] {
        assert_eq!(
            execute(Operation::Matches, input, pattern, "", flags)
                .unwrap()
                .as_bool(),
            Some(expected),
            "{pattern:?} / {input:?}"
        );
    }
}

#[test]
fn full_mapping_case_equivalence_does_not_take_a_transitive_closure() {
    for (input, pattern, expected) in [
        ("K", "^k$", true),
        ("ς", "^Σ$", true),
        ("ı", "^I$", true),
        ("İ", "^i$", false),
        ("ß", "^ẞ$", true),
        ("SS", "^ß$", false),
        ("a", r"^\p{Lu}$", false),
        ("A", r"^[a]$", true),
        ("kK", r"^(k)\1$", true),
        ("iİ", r"^(i)\1$", false),
    ] {
        assert_eq!(
            execute(Operation::Matches, input, pattern, "", "i")
                .unwrap()
                .as_bool(),
            Some(expected),
            "{pattern} / {input}"
        );
    }
}

#[test]
fn wide_case_fold_and_long_property_run_match_unicode_boundaries() {
    // Unicode 17 Deseret U+10400..10427 uppercase corresponds to
    // U+10428..1044F lowercase. U+10450 starts the next block (Shavian).
    for (input, pattern, expected) in [
        ("𐐨", "^[A-𐐧]$", true),
        ("𐑏", "^[A-𐐧]$", true),
        ("𐑐", "^[A-𐐧]$", false),
        ("\u{10fffd}", r"^\p{IsSupplementaryPrivateUseArea-B}$", true),
        ("\u{10fffe}", r"^\p{IsSupplementaryPrivateUseArea-B}$", true),
        ("\u{ffffd}", r"^\p{IsSupplementaryPrivateUseArea-B}$", false),
    ] {
        assert_eq!(
            execute(Operation::Matches, input, pattern, "", "i")
                .unwrap()
                .as_bool(),
            Some(expected),
            "{pattern:?} / {input:?}"
        );
    }
}

#[test]
fn xpath_captures_replacements_and_reluctant_quantifiers_follow_the_spec() {
    for (input, pattern, replacement, expected) in [
        ("abracadabra", "bra", "*", "a*cada*"),
        ("abracadabra", "a.*a", "*", "*"),
        ("abracadabra", "a.*?a", "*", "*c*bra"),
        ("abc", "(a)(b)(c)", "$3$2$1", "cba"),
        ("abc", "(a)", "$12", "a2bc"),
        ("a", "a", "$10", "0"),
        ("a", "(a)", "$0000012", "a2"),
        ("a", "(a)", r"\$1\\$0", "$1\\a"),
        ("b", "(a)?b", "<$1>", "<>"),
    ] {
        assert_eq!(
            execute(Operation::Replace, input, pattern, replacement, "")
                .unwrap()
                .as_str(),
            Some(expected),
            "{pattern:?}, {replacement:?}"
        );
    }
    assert_eq!(
        execute(Operation::Matches, "b", r"^(a)?b\1$", "", "")
            .unwrap()
            .as_bool(),
        Some(true)
    );
    assert_eq!(
        execute(Operation::Matches, "aba2", r"^(a)(b)\12$", "", "")
            .unwrap()
            .as_bool(),
        Some(true)
    );
}

#[test]
fn replacement_digit_fallback_matches_decimal_right_stripping() {
    // XPath F&O 2.0 §7.6.3: keep the longest valid numeric capture
    // prefix (or one digit), leaving the remaining digits as text.
    for groups in 0usize..=128 {
        for number in 0usize..=999 {
            let mut capture = number;
            let mut suffix = String::new();
            while capture > groups && capture > 9 {
                suffix.insert(0, char::from(b'0' + (capture % 10) as u8));
                capture /= 10;
            }
            let mut expected = Vec::new();
            if capture <= groups {
                expected.push(Replacement::Group(capture));
            }
            if !suffix.is_empty() {
                expected.push(Replacement::Literal(&suffix));
            }
            assert_eq!(parts(&format!("${number}"), groups).unwrap(), expected);
        }
    }
    let long = format!("${}12", "0".repeat(10_000));
    assert_eq!(
        parts(&long, 1).unwrap(),
        [Replacement::Group(1), Replacement::Literal("2")]
    );
    let twelve = "(a)(b)(c)(d)(e)(f)(g)(h)(i)(j)(k)(l)";
    let hundred = format!("{twelve}{}(Z)", "()".repeat(87));
    let ten = format!("(a){}(b)", "()".repeat(8));
    for (input, pattern, replacement, expected) in [
        ("a", "a", "$00", "a"),
        ("a", "a", "$987", "87"),
        ("a", "(a)", "$123", "a23"),
        ("ab", &ten, "$10", "b"),
        ("a", "(a)", &long, "a2"),
        ("abcdefghijkl", twelve, "$12", "l"),
        ("abcdefghijkl", twelve, "$123", "l3"),
        ("abcdefghijkl", twelve, "$130", "a30"),
        ("abcdefghijklZ", &hundred, "$100", "Z"),
        ("abcdefghijklZ", &hundred, "$101", "j1"),
    ] {
        assert_eq!(
            execute(Operation::Replace, input, pattern, replacement, "")
                .unwrap()
                .as_str(),
            Some(expected),
            "replacement length {}, suffix {:?}",
            replacement.len(),
            &replacement[replacement.len().saturating_sub(8)..]
        );
    }
}

#[test]
fn invalid_replacement_and_zero_length_patterns_keep_distinct_errors() {
    for replacement in ["$", "$x", "\\", r"\q"] {
        assert!(matches!(
            execute(Operation::Replace, "a", "a", replacement, ""),
            Err(d) if d.code == "INVALID_ARGUMENT" && d.cause.as_ref() == "XPath2.0/FORX0004"
        ));
    }
    for operation in [Operation::Replace, Operation::Split] {
        for pattern in ["", "a*", "^$"] {
            assert!(matches!(
                execute(operation, "abc", pattern, "", ""),
                Err(d) if d.code == "INVALID_ARGUMENT" && d.cause.as_ref() == "XPath2.0/FORX0003"
            ));
        }
    }
    for (input, expected) in [("a,b,,c,", r#"["a","b","","c",""]"#), ("", "[]")] {
        assert_eq!(
            execute(Operation::Split, input, ",", "", "")
                .unwrap()
                .to_json()
                .unwrap(),
            expected.as_bytes()
        );
    }
}

#[test]
fn backreferences_and_backtracking_keep_their_xpath_meaning_across_batches() {
    let repeated = "a".repeat(2048);
    assert_eq!(
        execute(Operation::Matches, &repeated, r"^(a{1024})\1$", "", "")
            .unwrap()
            .as_bool(),
        Some(true)
    );
    let mismatched = format!("{}z", "a".repeat(2047));
    assert_eq!(
        execute(Operation::Matches, &mismatched, r"^(a{1024})\1$", "", "")
            .unwrap()
            .as_bool(),
        Some(false)
    );
    let requires_rollback = format!("{}Z", "a".repeat(700));
    assert_eq!(
        execute(
            Operation::Replace,
            &requires_rollback,
            "^(a{400}|a{700})Z$",
            "[$1]",
            "",
        )
        .unwrap()
        .as_str(),
        Some(format!("[{}]", "a".repeat(700)).as_str())
    );
}
