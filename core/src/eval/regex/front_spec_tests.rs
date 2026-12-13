// SPDX-License-Identifier: Apache-2.0
// Grammar assertions use XML Schema 1.0 Appendix F and XPath F&O 2.0 §7.6.1.
use super::*;

fn parsed(text: &str, flags: &str) -> Result<Pattern, RegexError> {
    parse(SourceText::new(text)?, Flags::from_bytes(flags.as_bytes())?)
}

fn includes(ranges: &[Range], cp: u32) -> bool {
    ranges
        .iter()
        .any(|&(first, last)| first <= cp && cp <= last)
}

fn scalar_set(mask: u8) -> Vec<Range> {
    (0..6)
        .filter(|bit| mask & (1 << bit) != 0)
        .map(|bit| (bit, bit))
        .collect()
}

#[test]
fn intervals_obey_finite_set_union_and_difference() {
    for left in 0u8..64 {
        let source = scalar_set(left);
        let mut redundant = source.iter().rev().copied().collect::<Vec<_>>();
        redundant.extend_from_slice(&source);
        let canonical = normalize(redundant);
        for cp in 0..6 {
            assert_eq!(includes(&canonical, cp), left & (1 << cp) != 0);
        }
        assert!(canonical.windows(2).all(|pair| pair[0].1 + 1 < pair[1].0));
        for right in 0u8..64 {
            let excluded = normalize(scalar_set(right));
            let result = difference(&canonical, &excluded).unwrap();
            for cp in 0..6 {
                assert_eq!(includes(&result, cp), (left & !right) & (1 << cp) != 0);
            }
            assert!(result.windows(2).all(|pair| pair[0].1 + 1 < pair[1].0));
        }
    }
    assert_eq!(
        difference(&[(0, MAX_CP)], &[(0, 0), (MAX_CP, MAX_CP)]).unwrap(),
        [(1, MAX_CP - 1)]
    );
    assert!(
        difference(&[(0, MAX_CP)], &[(0, MAX_CP)])
            .unwrap()
            .is_empty()
    );
}

#[test]
fn class_subtraction_is_recursive_set_difference() {
    let examples = [
        ("[a-z-[aeiou]]", "bcdfghjklmnpqrstvwxyz"),
        ("[a-f-[b-e-[cd]]]", "acdf"),
        ("[-a-c-[b]]", "-ac"),
        ("[a--[b]]", "-a"),
        (r"[\--0]", "-./0"),
    ];
    for (text, accepted) in examples {
        let Expr::Class(ranges) = parsed(text, "").unwrap().root else {
            panic!("{text}")
        };
        for cp in 0..128 {
            assert_eq!(
                includes(&ranges, cp),
                accepted.chars().any(|ch| u32::from(ch) == cp),
                "{text}: {cp}"
            );
        }
    }
    let Expr::Class(negated) = parsed("[^a-[b]]", "").unwrap().root else {
        panic!()
    };
    assert!(!includes(&negated, u32::from('a')));
    assert!(!includes(&negated, u32::from('b')));
    assert!(includes(&negated, u32::from('c')));
}

#[test]
fn backreferences_use_the_longest_preceding_group_number() {
    let pattern = parsed(r"(a)(b)\12", "").unwrap();
    let Expr::Seq(nodes) = pattern.root else {
        panic!()
    };
    assert!(matches!(nodes[2], Expr::Backref { group: 1, .. }));
    assert_eq!(
        nodes[3],
        Expr::Class(vec![(u32::from('2'), u32::from('2'))])
    );
    let many = format!("{}{}", "()".repeat(12), r"\12");
    let Expr::Seq(nodes) = parsed(&many, "i").unwrap().root else {
        panic!()
    };
    assert!(matches!(
        nodes.last(),
        Some(Expr::Backref {
            group: 12,
            insensitive: true
        })
    ));
    for text in [r"\1(a)", r"(a\1)", r"((a)\1)", r"(a)\0", r"[\1]"] {
        assert!(
            matches!(parsed(text, ""), Err(RegexError::InvalidPattern(_))),
            "{text}"
        );
    }
    assert!(parsed(r"((a)\2)", "").is_ok());
}

#[test]
fn flag_processing_keeps_class_whitespace_and_folds_only_character_ranges() {
    assert_eq!(
        parsed(r" a\ s [ ] ", "x").unwrap(),
        parsed(r"a\s[ ]", "").unwrap()
    );
    let Expr::Class(range) = parsed("[k]", "i").unwrap().root else {
        panic!()
    };
    for ch in ['k', 'K', 'K'] {
        assert!(includes(&range, u32::from(ch)));
    }
    let Expr::Class(category) = parsed(r"\p{Lu}", "i").unwrap().root else {
        panic!()
    };
    assert!(includes(&category, u32::from('K')));
    assert!(!includes(&category, u32::from('k')));
    assert!(matches!(parsed("a", "q"), Err(RegexError::InvalidFlag(_))));
    assert_eq!(parsed(".", "ss").unwrap(), parsed(".", "s").unwrap());
}

#[test]
fn invalid_grammar_is_rejected_without_accepting_host_regex_extensions() {
    for text in [
        "(",
        ")",
        "[",
        "[]",
        "[^]",
        "[a",
        "[a-[b]c]",
        "[-[a]]",
        "[b-a]",
        "[a--b]",
        r"[\p{L}-z]",
        "a{,2}",
        "a{2,1}",
        "a**",
        "a??+",
        "(?:a)",
        "(?=a)",
        "(?<=a)",
        r"\b",
        r"\x41",
        r"\u0041",
        r"\p{lu}",
        r"\p{Cs}",
        "\\",
    ] {
        assert!(
            matches!(parsed(text, ""), Err(RegexError::InvalidPattern(_))),
            "{text}"
        );
    }
}

// Fixed caps bound pattern length, nesting, captures, repeats and class size.
#[test]
fn native_preparation_and_grammar_caps_bound_costly_patterns() {
    assert!(parsed(&"a".repeat(1024), "").is_ok());
    assert!(matches!(
        parsed(&"a".repeat(MAX_SOURCE * 2), ""),
        Err(RegexError::SubsetRestriction(_))
    ));
    let group_depth = |count| format!("{}a{}", "(".repeat(count), ")".repeat(count));
    assert!(parsed(&group_depth(16), "").is_ok());
    assert!(matches!(
        parsed(&group_depth(MAX_DEPTH * 2), ""),
        Err(RegexError::SubsetRestriction(_))
    ));
    assert!(parsed(&"()".repeat(32), "").is_ok());
    assert!(matches!(
        parsed(&"()".repeat(MAX_GROUPS * 2), ""),
        Err(RegexError::SubsetRestriction(_))
    ));
    assert!(parsed("a{1024}", "").is_ok());
    assert!(matches!(
        parsed(&format!("a{{{}}}", MAX_REPEAT * 2), ""),
        Err(RegexError::SubsetRestriction(_))
    ));
    assert!(matches!(
        parsed(&format!("[{}]", r"\p{L}".repeat(64)), ""),
        Err(RegexError::SubsetRestriction(_))
    ));
}

#[test]
fn sequences_match_empty_optional_and_concatenated_patterns() {
    use super::super::vm::{Progress, Vm};

    for (source, input, expected) in [
        ("", "a", Some((0, 0))),
        ("a?", "aa", Some((0, 1))),
        ("a?", "b", Some((0, 0))),
        ("aa", "zaaz", Some((1, 3))),
        ("aa", "ab", None),
    ] {
        let pattern = parsed(source, "").unwrap();
        let vm = Vm::new(&pattern);
        let input: Vec<char> = input.chars().collect();
        let mut search = vm.search(&input, 0, false);
        loop {
            if let Progress::Complete(matched) = search.advance().unwrap() {
                assert_eq!(matched, expected, "{source:?} / {input:?}");
                break;
            }
        }
    }
}
