// SPDX-License-Identifier: Apache-2.0
use feelite::{CompileOptions, Diagnostic, Environment, compile, compile_with_options};

fn rejection(source: &str, options: CompileOptions, defaults: bool, check: impl Fn(&Diagnostic)) {
    let env = Environment::new(std::iter::empty::<&str>()).unwrap();
    if defaults {
        check(&compile(source).err().unwrap());
        check(&env.compile(source).err().unwrap());
    }
    check(
        &compile_with_options(source.as_bytes(), options)
            .err()
            .unwrap(),
    );
    check(
        &env.compile_with_options(source.as_bytes(), options)
            .err()
            .unwrap(),
    );
}

fn expect(d: &Diagnostic, source: &str, code: &str, start: usize, end: usize) {
    assert_eq!(
        (d.code.as_ref(), d.span.start, d.span.end),
        (code, start, end),
        "{source}: {d:?}"
    );
}

// Standalone ranges and unary tests are unsupported. Ordinary value expressions still reject
// unbound names.
#[test]
fn unsupported_operands_report_the_exclusion() {
    let rows = [
        ("> y z w", 0),
        ("]y z w..2]", 0),
        ("[1..y z w]", 0),
        ("{r: ]y 1..2]}", 4),
        ("{r: [1..y 1]}", 4),
        ("]y..2]", 0),
        ("[1..y]", 0),
    ];
    for (source, start) in rows {
        rejection(source, CompileOptions::default(), true, |d| {
            expect(d, source, "SUBSET_UNSUPPORTED", start, start + 1)
        });
    }
    rejection("> y", CompileOptions::default(), true, |d| {
        expect(d, "> y", "SUBSET_UNSUPPORTED", 0, 1)
    });
}

// A standalone range is excluded at its opening token regardless of bound values.
#[test]
fn defined_endpoints_do_not_change_an_earlier_stop() {
    for source in [
        "{y:1, r: ]y 1..2]}",
        "{y:1, r: [1..y 1]}",
        "{y:1, r: [1..y]}",
        "{y:1, r: > y z w}",
        "{y:1, r: > y}",
    ] {
        rejection(source, CompileOptions::default(), true, |d| {
            expect(d, source, "SUBSET_UNSUPPORTED", 9, 10)
        });
    }
}

// Unregistered compound callees and comparison unary tests are unsupported.
#[test]
fn compound_calls_follow_the_grammar_of_their_operand() {
    for source in ["> y z()", "]y z()..2]", "[1..y z()]"] {
        rejection(source, CompileOptions::default(), true, |d| {
            expect(d, source, "SUBSET_UNSUPPORTED", 0, 1)
        });
    }
    rejection("y z()", CompileOptions::default(), true, |d| {
        expect(d, "y z()", "SUBSET_UNSUPPORTED", 0, 3)
    });
}
