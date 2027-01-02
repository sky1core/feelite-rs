// SPDX-License-Identifier: Apache-2.0
use feelite::{
    Declaration, Entry, Environment, HostCallReport, HostFunction, Shape, Value, ValueBuildError,
    compile,
};

#[test]
fn identifiers_are_exact_code_point_sequences() {
    for (source, result) in [
        ("{가:1}.가", "1"),
        ("{prénom:2}.prénom", "2"),
        ("{数量:3}.数量", "3"),
        ("{a:1,а:2,Ａ:3}.а", "2"),
        ("{a·b:4}.a·b", "4"),
        ("{आ:5,आकार:1,आँख:2}.आ", "5"),
        ("{名١:6}.名١", "6"),
        ("{ᄀ:1,ᅡ:2,가:3}.ᄀ", "1"),
        ("for 𐀀 in 1..2 return 𐀀", "[1,2]"),
        ("{고객등급:2}.고객등급+1", "3"),
        ("{합:function(값) 값+2,결과:합(값:3)}.결과", "5"),
        ("for 가1 in 1..2 return 가1", "[1,2]"),
        ("some 금액 in [0,1] satisfies 금액>0", "true"),
        ("every 거래 in [1,2] satisfies 거래>0", "true"),
        ("{힣:3}.힣", "3"),
        ("{가:1,각:2}.각", "2"),
        ("{a:1,가a:2,A:3,a가:4}.가a", "2"),
        ("{가_나:1,가나:2,가0나:3}.가_나", "1"),
        ("{if가:1}.if가", "1"),
        ("{x:1,x가:2}.x가", "2"),
        (r#"context put({},"고객등급",2).고객등급"#, "2"),
        (r#"context([{key:"키",value:true}]).키"#, "true"),
        (r#"get value({도시:1},"도시")"#, "1"),
        (r#"[{항목:1},{항목:2}].항목"#, "[1,2]"),
    ] {
        let value = compile(source)
            .unwrap_or_else(|d| panic!("{source}: {d:?}"))
            .evaluate_value()
            .unwrap();
        assert_eq!(
            value.to_json(usize::MAX).unwrap(),
            result.as_bytes(),
            "{source}"
        );
    }
}

#[test]
fn declaration_shape_host_and_interchange_use_the_same_names() {
    let parts = [("가", 1), ("각", 2), ("등급", 3), ("힣", 4)];
    let value = Value::new_context(
        parts
            .iter()
            .map(|&(name, n)| Entry {
                name: name.into(),
                value: Value::from(n),
            })
            .collect(),
    )
    .unwrap();
    let json = r#"{"가":1,"각":2,"\ub4f1\uae09":3,"\ud7a3":4}"#;
    let tagged = r#"["feelite/v1",["context",[["가",["number","1"]],["각",["number","2"]],["등급",["number","3"]],["힣",["number","4"]]]]]"#;
    let shape = Shape::context(parts.map(|(name, _)| (name, Shape::number())), []).unwrap();
    let env = Environment::from_declarations([Declaration::new("고객", shape)])
        .unwrap()
        .with_host_functions(vec![HostFunction::new(
            "선택",
            &["첫째", "둘째"],
            |_, args| {
                Ok(HostCallReport::Success {
                    value: Value::new_list(args.to_vec()).unwrap(),
                    warnings: vec![],
                })
            },
        )])
        .unwrap();
    let program = env.compile("선택(둘째:고객.등급,첫째:고객.각)").unwrap();
    for data in [
        value,
        Value::from_json(json.as_bytes()).unwrap(),
        Value::from_tagged_json(tagged.as_bytes()).unwrap(),
    ] {
        for (name, n) in parts {
            assert_eq!(
                data.get(name).unwrap().to_json(usize::MAX).unwrap(),
                n.to_string().as_bytes()
            );
        }
        let input = env.prepare_input([("고객", data)]).unwrap();
        let result = program.evaluate_prepared_value(&input).unwrap();
        assert_eq!(result.to_json(usize::MAX).unwrap(), b"[2,3]");
    }
    for source in [
        r#"{"e\u0301":1}"#,
        r#"{"\u1100\u1161":1}"#,
        r#"{"\u212a":1}"#,
    ] {
        assert!(Value::from_json(source.as_bytes()).is_err());
    }
    for key in ["e\u{301}", "\u{1100}\u{1161}", "\u{212a}"] {
        let json = format!(r#"["feelite/v1",["context",[["{key}",["null"]]]]]"#);
        assert!(Value::from_tagged_json(json.as_bytes()).is_err());
    }
    let names = Environment::new(["가", "각", "A가", "A", "a", "가a"]).unwrap();
    let input = names
        .prepare_input([("가", Value::from(1)), ("각", Value::from(2))])
        .unwrap();
    assert_eq!(
        names
            .compile("[가,각]")
            .unwrap()
            .evaluate_prepared_value(&input)
            .unwrap()
            .to_json(usize::MAX)
            .unwrap(),
        b"[1,2]"
    );
}

#[test]
fn name_boundaries_distinguish_invalid_syntax_and_exclusions() {
    for source in [
        "1가",
        "1.5가",
        "1·a",
        "1\u{301}",
        "1١",
        ".5·",
        ".5가",
        "1e2",
        "{1e2:1}",
        "function(1E-2) 1",
        "1else",
    ] {
        assert!(
            matches!(compile(source),Err(d) if d.code=="SYNTAX_ERROR"),
            "{source:?}"
        );
    }
    for source in [
        "?",
        "x?",
        "a’b",
        "a’",
        "{a’b:1}",
        "{a ’ b:1}",
        "function(1abc) 1",
        "for 1가 in [1] return 1",
        "{1가:1}",
        "{·가:1}",
        "{\u{301}x:1}",
        "{\u{203f}x:1}",
        "1’x",
        "·가",
        "\u{301}x",
        "\u{203f}x",
        "’",
        "’x",
        "1 ’ 2",
        "\u{f0000}",
        "\u{fffe}",
        "☃",
    ] {
        assert!(
            matches!(compile(source),Err(d) if d.code=="SUBSET_UNSUPPORTED"),
            "{source:?}"
        );
    }
    for ch in ['·', '١', '\u{301}', '\u{203f}'] {
        excluded_at(&format!("x + {ch}y"), 4, ch, 1, 5);
    }
    for (source, token) in [
        ("{é:1,e\u{301}:2}", "e\u{301}"),
        ("a.\u{1100}\u{1161}", "\u{1100}\u{1161}"),
        ("for K in [] return 1", "K"),
    ] {
        let err = match compile(source) {
            Err(e) => e,
            Ok(_) => panic!("{source}"),
        };
        let start = source.find(token).unwrap();
        assert_eq!(
            (err.code.as_ref(), err.span.start, err.span.end),
            ("SUBSET_UNSUPPORTED", start, start + token.len())
        );
    }
    for name in [
        "é",
        "А",
        "Ａ",
        "a·b",
        "가\u{203f}나",
        "東京",
        "𐀀",
        "𐐀",
        "प्रथम",
        "იმედი",
        "aノb",
        "a\u{0661}",
        "x\u{301}\u{301}",
        "ᄀ",
        "ᅡ",
    ] {
        let env = Environment::new([name]).unwrap();
        let input = env.prepare_input([(name, Value::Boolean(true))]).unwrap();
        let value = env
            .compile(name)
            .unwrap()
            .evaluate_prepared_value(&input)
            .unwrap();
        assert_eq!(value.to_json(usize::MAX).unwrap(), b"true", "{name:?}");
        assert!(
            Value::from_json(format!(r#"{{"{name}":1}}"#).as_bytes()).is_ok(),
            "{name:?}"
        );
    }
    for name in [
        "e\u{301}",
        "a\u{200c}b",
        "a\u{200d}b",
        "🐚",
        "K",
        "x\u{034f}",
        "x\u{fe0f}",
        "x\u{e0100}",
        "x\u{0600}",
        "ª",
        "µ",
        "º",
        "a\u{2054}b",
        "\u{13441}",
        "\u{13442}",
        "\u{16fe4}",
        "힤",
        "\u{abff}",
        "\u{1100}\u{1161}",
        "\u{3164}",
        "?",
        "x?",
        "a’b",
        "·가",
        "\u{300}a",
        "1가",
        "가\u{feff}나",
        "고객 등급",
        "a-b",
        "\u{f0000}",
    ] {
        assert!(Environment::new([name]).is_err(), "{name:?}");
        let env = || Environment::new([] as [&str; 0]).unwrap();
        for (function, parameter) in [(name, "인자"), ("함수", name)] {
            let callback = HostFunction::new(function, &[parameter], |_, _| panic!());
            assert!(
                env().with_host_functions(vec![callback]).is_err(),
                "{name:?}"
            );
        }
        assert!(
            Shape::context([(name, Shape::any())], []).is_err(),
            "{name:?}"
        );
        assert!(
            matches!(
                Value::new_context(vec![Entry {
                    name: name.into(),
                    value: Value::Null
                }]),
                Err(ValueBuildError::InvalidValue)
            ),
            "{name:?}"
        );
        assert!(
            Value::from_json(format!(r#"{{"{name}":1}}"#).as_bytes()).is_err(),
            "{name:?}"
        );
    }
}

fn excluded_at(source: &str, offset: usize, ch: char, line: usize, column: usize) {
    let Err(error) = compile(source) else {
        panic!("accepted {source:?}")
    };
    let span = error.span;
    assert_eq!(
        (
            error.code.as_ref(),
            span.start,
            span.end,
            span.line,
            span.column
        ),
        (
            "SUBSET_UNSUPPORTED",
            offset,
            offset + ch.len_utf8(),
            line,
            column
        ),
        "{source:?}"
    );
}

#[test]
fn only_source_initial_bom_and_ascii_whitespace_separate_tokens() {
    for ch in ['\t', '\n', '\u{b}', '\u{c}', '\r', ' '] {
        let source = format!("\u{feff}1{ch}+{ch}2");
        assert_eq!(
            compile(&source)
                .unwrap()
                .evaluate_value()
                .unwrap()
                .to_json(usize::MAX)
                .unwrap(),
            b"3"
        );
    }
    excluded_at("\u{feff}\u{feff}1", 3, '\u{feff}', 1, 2);
    for ch in [
        '\u{85}',
        '\u{a0}',
        '\u{1680}',
        '\u{180e}',
        '\u{2000}',
        '\u{200b}',
        '\u{2028}',
        '\u{2029}',
        '\u{202f}',
        '\u{205f}',
        '\u{3000}',
        '\u{feff}',
        'ª',
        'µ',
        'º',
        '\u{2054}',
        '\u{13441}',
        '\u{13442}',
        '\u{16fe4}',
        '\u{115f}',
        '\u{1160}',
        '\u{ffa0}',
        '\u{fe0f}',
        '\u{e0100}',
        '’',
        '🌊',
        '?',
    ] {
        for (start, end) in [
            ("{가", "나:1}"),
            ("1", " + 2"),
            ("x.", "가"),
            (" ", "1"),
            ("가", "()"),
        ] {
            excluded_at(
                &format!("{start}{ch}{end}"),
                start.len(),
                ch,
                1,
                start.chars().count() + 1,
            );
        }
    }
}

#[test]
fn raw_comment_and_literal_restrictions_leave_escaped_and_host_data_unchanged() {
    let forbidden = [
        (0, 8),
        (14, 31),
        (127, 160),
        (173, 173),
        (847, 847),
        (1536, 1541),
        (1564, 1564),
        (1757, 1757),
        (1807, 1807),
        (2192, 2193),
        (2274, 2274),
        (4447, 4448),
        (5760, 5760),
        (6068, 6069),
        (6155, 6159),
        (8192, 8207),
        (8232, 8239),
        (8287, 8303),
        (12288, 12288),
        (12644, 12644),
        (65024, 65039),
        (65279, 65279),
        (65440, 65440),
        (65520, 65531),
        (69821, 69821),
        (69837, 69837),
        (78896, 78911),
        (113824, 113827),
        (119155, 119162),
        (917504, 921599),
    ];
    for (first, last) in forbidden {
        for code in [first, last] {
            let ch = char::from_u32(code).unwrap();
            for (prefix, suffix, column) in [
                ("\"가", "나\"", 3),
                ("\"가\\", "나\"", 4),
                ("//가", "\r\n1", 4),
                ("/*가", "*/1", 4),
                ("/*가*", "/ 0 */1", 5),
                ("\"\\u00", "0\"", 6),
            ] {
                let source = format!("1 +\r\n{prefix}{ch}{suffix}");
                excluded_at(&source, 5 + prefix.len(), ch, 2, column);
            }
            let escaped = format!("\"\\U{code:06x}\"");
            let data = compile(&escaped).unwrap().evaluate_value().unwrap();
            let text = ch.to_string();
            assert_eq!(data.as_str(), Some(text.as_str()));
            assert_eq!(
                Value::new_string(text.as_bytes()).unwrap().as_str(),
                data.as_str()
            );
            assert_eq!(
                Value::from_json(&data.to_json(usize::MAX).unwrap())
                    .unwrap()
                    .as_str(),
                data.as_str()
            );
            assert_eq!(
                Value::from_tagged_json(&data.to_tagged_json(usize::MAX).unwrap())
                    .unwrap()
                    .as_str(),
                data.as_str()
            );
        }
    }
    for ch in ['\n', '\u{b}', '\u{c}', '\r'] {
        assert!(matches!(compile(&format!("\"a{ch}b\"")), Err(d) if d.code=="SYNTAX_ERROR"));
        if matches!(ch, '\u{b}' | '\u{c}') {
            excluded_at(&format!("//{ch}\n1"), 2, ch, 1, 3);
            excluded_at(&format!("/*{ch}*/1"), 2, ch, 1, 3);
        }
    }
    for source in [
        "1/***/+2",
        "1/**//**/+2",
        "1//*/0\r+2",
        "1//***\n+2",
        "3//*/",
        "3/*🌊*/",
    ] {
        assert_eq!(
            compile(source)
                .unwrap()
                .evaluate_value()
                .unwrap()
                .to_json(usize::MAX)
                .unwrap(),
            b"3",
            "{source:?}"
        );
    }
    for source in ["1/*/", "1/**", "1/*🌊"] {
        assert!(matches!(compile(source), Err(d) if d.code=="SYNTAX_ERROR"));
    }
    let prefix = "string length(\"🇺🇸👨";
    let raw = format!("{prefix}\u{200d}👨\u{200d}👧\u{200d}👦\")");
    excluded_at(
        &raw,
        prefix.len(),
        '\u{200d}',
        1,
        prefix.chars().count() + 1,
    );
    let visible = "é東京🌊\t＂א∗";
    let source = format!("/*\r\n{visible}*/\"{visible}\"//{visible}");
    assert_eq!(
        compile(&source).unwrap().evaluate_value().unwrap().as_str(),
        Some(visible)
    );
}
