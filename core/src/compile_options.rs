// SPDX-License-Identifier: Apache-2.0

use crate::{Diagnostic, Span};
use std::sync::Arc;

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct CompileOptions<'a> {
    pub source_id: &'a [u8],
    pub max_source_bytes: i64,
    pub max_depth: i64,
}

pub(crate) const MAX_DEPTH: usize = 128;
const MAX_SOURCE_BYTES: usize = 64 << 10;
const MAX_SOURCE_ID_BYTES: usize = 4096;

fn initial_span(end: usize) -> Span {
    Span {
        start: 0,
        end,
        line: 1,
        column: 1,
    }
}

pub(crate) fn check_source_options<'a, 'label>(
    source: &'a [u8],
    options: CompileOptions<'label>,
) -> Result<(&'a str, usize, Option<&'label str>), Diagnostic> {
    let invalid_label = || {
        Diagnostic::new(
            initial_span(0),
            "INVALID_OPTIONS",
            "source labels must be UTF-8 and fit within 4096 bytes",
        )
    };
    if options.source_id.len() > MAX_SOURCE_ID_BYTES {
        return Err(invalid_label());
    }
    let label = std::str::from_utf8(options.source_id).map_err(|_| invalid_label())?;
    let label = (!label.is_empty()).then_some(label);
    let invalid_limits = || {
        Diagnostic::new(
            initial_span(0),
            "INVALID_OPTIONS",
            "compile limits must lie within their permitted ranges",
        )
        .at_source(&label.map(Arc::<str>::from))
    };
    let source_bytes = crate::eval::configured_limits::configured_limit(
        options.max_source_bytes,
        MAX_SOURCE_BYTES,
    )
    .ok_or_else(invalid_limits)?;
    let depth = crate::eval::configured_limits::configured_limit(options.max_depth, MAX_DEPTH)
        .ok_or_else(invalid_limits)?;
    if source.len() > source_bytes {
        return Err(Diagnostic::new(
            initial_span(source.len()),
            "COMPILE_LIMIT",
            "source text exceeds the configured byte limit",
        )
        .at_source(&label.map(Arc::<str>::from)));
    }
    let source = std::str::from_utf8(source).map_err(|_| {
        Diagnostic::new(
            initial_span(source.len()),
            "SYNTAX_ERROR",
            "source bytes do not encode valid UTF-8",
        )
        .at_source(&label.map(Arc::<str>::from))
    })?;
    Ok((source, depth, label))
}

#[cfg(test)]
mod source_label_tests {
    use super::*;

    #[test]
    fn labels_accept_utf8_and_reject_malformed_bytes() {
        let utf8_label = "가".repeat(256);
        fn check_label(label: &[u8]) -> Result<Option<&str>, Diagnostic> {
            check_source_options(
                b"1",
                CompileOptions {
                    source_id: label,
                    ..CompileOptions::default()
                },
            )
            .map(|(_, _, label)| label)
        }
        assert_eq!(
            check_label(utf8_label.as_bytes()).unwrap(),
            Some(utf8_label.as_str())
        );
        assert!(matches!(check_label(&[0xff]), Err(d) if d.code == "INVALID_OPTIONS"));
    }
}
