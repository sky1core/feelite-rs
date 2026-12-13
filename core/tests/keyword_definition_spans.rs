// SPDX-License-Identifier: Apache-2.0

use feelite::{Environment, compile};

// Definition names cannot be compound names.
#[test]
fn terminated_keyword_compounds_are_not_identifier_definitions() {
    let environment = Environment::new(["host"]).unwrap();
    for (source, whole_name) in [
        ("{true 1abc:1}", "true 1abc"),
        ("{false x:1}", "false x"),
        ("{null x:1}", "null x"),
        ("for true 1abc in [1] return 0", "true 1abc"),
        ("some false x in [1] satisfies true", "false x"),
        ("every null x in [1] satisfies true", "null x"),
        ("{f:function(true 1abc) 1}", "true 1abc"),
        ("{f:function(false x,y) y}", "false x"),
        ("{f:function(y,null x) y}", "null x"),
    ] {
        let start = source.find(whole_name).unwrap();
        for diagnostic in [
            compile(source).err().expect("expected compile rejection"),
            environment
                .compile(source)
                .err()
                .expect("expected compile rejection"),
        ] {
            assert_eq!(diagnostic.code, "SUBSET_UNSUPPORTED", "{source}");
            assert_eq!(
                (diagnostic.span.start, diagnostic.span.end),
                (start, start + whole_name.len()),
                "{source}"
            );
        }
    }
}

// A definition name requires a delimiter. Standalone keywords are reserved.
#[test]
fn incomplete_keyword_compounds_stay_syntax_and_single_keywords_stay_reserved() {
    for source in [
        "{true 1abc",
        "{true 1abc }",
        "for true 1abc",
        "for true 1abc [1] return 0",
        "{f:function(true 1abc",
        "{f:function(true 1abc] 1}",
    ] {
        assert_eq!(
            compile(source)
                .err()
                .expect("expected compile rejection")
                .code,
            "SYNTAX_ERROR",
            "{source}"
        );
    }
    for source in [
        "{true:1}",
        "for true in [1] return 0",
        "{f:function(true) 1}",
    ] {
        let d = compile(source).err().expect("expected compile rejection");
        assert_eq!(d.code, "SUBSET_UNSUPPORTED", "{source}");
        let start = source.find("true").unwrap();
        assert_eq!((d.span.start, d.span.end), (start, start + 4), "{source}");
    }
}

// The ASCII identifier x_1 resolves to its visible definition.
#[test]
fn valid_definition_names_still_bind() {
    for source in [
        "{x_1:1}.x_1",
        "for x_1 in [1] return x_1",
        "{f:function(x_1) x_1,y:f(1)}.y",
    ] {
        assert!(
            compile(source).unwrap().evaluate_value().is_ok(),
            "{source}"
        );
    }
}
