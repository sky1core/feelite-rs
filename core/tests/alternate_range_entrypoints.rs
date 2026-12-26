// SPDX-License-Identifier: Apache-2.0
use feelite::{CompileOptions, Diagnostic, Environment, compile, compile_with_options};

// All compile front ends exclude standalone and alternate-bracket range values.
#[test]
fn operand_brackets_and_alternate_ranges_are_excluded() {
    let env = Environment::new(std::iter::empty::<&str>()).unwrap();
    for (source, code, start, end) in [
        ("for valid in ]", "SUBSET_UNSUPPORTED", 13, 14),
        ("{ok:]}", "SUBSET_UNSUPPORTED", 4, 5),
        ("{fn:function(ok) ]}", "SUBSET_UNSUPPORTED", 17, 18),
        ("]", "SUBSET_UNSUPPORTED", 0, 1),
        ("]1..", "SUBSET_UNSUPPORTED", 0, 1),
        ("]4..7", "SUBSET_UNSUPPORTED", 0, 1),
        ("]1+..2]", "SUBSET_UNSUPPORTED", 0, 1),
        ("]..2]", "SUBSET_UNSUPPORTED", 0, 1),
        ("]1..]", "SUBSET_UNSUPPORTED", 0, 1),
        ("[2 + ]", "SUBSET_UNSUPPORTED", 5, 6),
        ("]4..7]", "SUBSET_UNSUPPORTED", 0, 1),
        ("]4..7[", "SUBSET_UNSUPPORTED", 0, 1),
        ("]4..7)", "SUBSET_UNSUPPORTED", 0, 1),
        ("]-1..(2+3)]", "SUBSET_UNSUPPORTED", 0, 1),
        ("]lo..hi]", "SUBSET_UNSUPPORTED", 0, 1),
        ("{ok:\n ]1..2]}", "SUBSET_UNSUPPORTED", 6, 7),
        ("(..", "SUBSET_UNSUPPORTED", 0, 1),
        ("(..1)", "SUBSET_UNSUPPORTED", 0, 1),
        ("( ..1]", "SUBSET_UNSUPPORTED", 0, 1),
        ("((..1))", "SUBSET_UNSUPPORTED", 1, 2),
        ("1 in (..1)", "SUBSET_UNSUPPORTED", 5, 6),
        ("1 in (..1]", "SUBSET_UNSUPPORTED", 5, 6),
        ("[(..1)]", "SUBSET_UNSUPPORTED", 1, 2),
        ("{ok:(..1)}", "SUBSET_UNSUPPORTED", 4, 5),
        ("count((..1))", "SUBSET_UNSUPPORTED", 6, 7),
    ] {
        let expected = |d: &Diagnostic| {
            assert_eq!(d.code.as_ref(), code, "{source}: {d:?}");
            assert_eq!((d.span.start, d.span.end), (start, end), "{source}");
            let prefix = &source[..start];
            assert_eq!(
                (d.span.line, d.span.column),
                (
                    prefix.bytes().filter(|&b| b == b'\n').count() + 1,
                    prefix.rsplit('\n').next().unwrap().chars().count() + 1,
                ),
                "{source}"
            );
        };
        expected(&compile(source).err().unwrap());
        expected(&env.compile(source).err().unwrap());
        let options = CompileOptions::default();
        let raw = source.as_bytes();
        expected(&compile_with_options(raw, options).err().unwrap());
        expected(&env.compile_with_options(raw, options).err().unwrap());
    }
}

// The opening bracket of an excluded range is the diagnostic location.
#[test]
fn excluded_operand_bracket_preserves_its_source_location() {
    let env = Environment::new(std::iter::empty::<&str>()).unwrap();
    let options = CompileOptions::default();
    for (source, expected) in [("1 + ]", 4..5), ("]", 0..1), ("{a: 1, b: a, c: ]}", 16..17)] {
        let raw = source.as_bytes();
        for actual in [
            compile(source).err().unwrap(),
            env.compile_with_options(raw, options).err().unwrap(),
        ] {
            assert_eq!(actual.code, "SUBSET_UNSUPPORTED", "{source}");
            assert_eq!(actual.span.start..actual.span.end, expected, "{source}");
        }
    }
}
