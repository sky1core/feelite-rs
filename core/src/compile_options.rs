// SPDX-License-Identifier: Apache-2.0

use crate::{Diagnostic, Span};
use std::sync::Arc;

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct CompileOptions<'a> {
    pub source_id: &'a [u8],
}

pub(crate) const MAX_SOURCE_BYTES: usize = 64 << 10;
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
) -> Result<(&'a str, Option<&'label str>), Diagnostic> {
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
    if source.len() > MAX_SOURCE_BYTES {
        return Err(Diagnostic::new(
            initial_span(source.len()),
            "COMPILE_LIMIT",
            "source text exceeds the byte limit",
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
    Ok((source, label))
}

#[cfg(test)]
mod source_label_tests {
    use super::*;

    #[test]
    fn labels_accept_utf8_and_reject_malformed_bytes() {
        let utf8_label = "가".repeat(256);
        fn check_label(label: &[u8]) -> Result<Option<&str>, Diagnostic> {
            check_source_options(b"1", CompileOptions { source_id: label }).map(|(_, label)| label)
        }
        assert_eq!(
            check_label(utf8_label.as_bytes()).unwrap(),
            Some(utf8_label.as_str())
        );
        assert!(matches!(check_label(&[0xff]), Err(d) if d.code == "INVALID_OPTIONS"));
    }
}
