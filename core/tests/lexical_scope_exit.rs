// SPDX-License-Identifier: Apache-2.0

#[test]
fn leaving_inner_scopes_restores_shadowed_lexical_bindings() {
    for (source, expected) in [
        (
            "{x:10, inner:{x:20, seen:x}, result:[inner.seen,x]}.result",
            "[20,10]",
        ),
        (
            "for x in [1,2] return [for x in [9] return x,x]",
            "[[[9],1],[[9],2]]",
        ),
    ] {
        let value = feelite::compile(source).unwrap().evaluate_value().unwrap();
        assert_eq!(
            value.to_json(usize::MAX).unwrap(),
            expected.as_bytes(),
            "{source}"
        );
    }
}
