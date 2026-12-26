// SPDX-License-Identifier: Apache-2.0

use crate::{
    Entry, JsonError, Value,
    limits::{MAX_VALUE_BYTES, MAX_VALUE_ITEMS, MAX_VALUE_STRING_BYTES},
    number::{LOGICAL_NUMBER_BYTES, decimal_text::fits_output, literal},
    value::{Collection, LayoutUse, MAX_DEPTH, ValueLayout},
};
use std::{borrow::Cow, collections::BTreeSet, sync::Arc};

const MAX_JSON_INPUT_BYTES: usize = 16 << 20;
pub(crate) const VERSION: &str = "feelite/v1";

#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum Format {
    Standard,
    Tagged,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum WireError {
    Limit,
    NumberFormat(crate::number::DigitDomain),
    InvalidUnicode,
    Malformed,
    Trailing,
}

fn decoder(input: &[u8]) -> Result<Cursor<'_>, WireError> {
    if input.len() > MAX_JSON_INPUT_BYTES {
        return Err(WireError::Limit);
    }
    let data = std::str::from_utf8(input).map_err(|_| WireError::InvalidUnicode)?;
    Ok(Cursor {
        data,
        offset: 0,
        items: 0,
        bytes: 0,
    })
}

pub(crate) fn decode(input: &[u8]) -> Result<Value, JsonError> {
    let mut cursor = decoder(input)?;
    let root = cursor.value(Format::Standard)?;
    cursor.ensure_end()?;
    Ok(root)
}

pub(crate) fn decode_tagged(input: &[u8]) -> Result<Value, JsonError> {
    let mut cursor = decoder(input)?;
    cursor.opening(b'[')?;
    cursor.read_tag([(VERSION, ())])?;
    cursor.delimiter(b',')?;
    let result = cursor.value(Format::Tagged)?;
    cursor.delimiter(b']')?;
    cursor.ensure_end()?;
    Ok(result)
}

fn hex4(data: &[u8], start: usize) -> Result<u16, WireError> {
    data.get(start..start + 4)
        .ok_or(WireError::Malformed)?
        .iter()
        .try_fold(0u16, |acc, &b| {
            (b as char)
                .to_digit(16)
                .map(|digit| (acc << 4) | digit as u16)
                .ok_or(WireError::Malformed)
        })
}

fn short_escape(byte: u8) -> Option<char> {
    Some(match byte {
        b'"' => '"',
        b'\\' => '\\',
        b'/' => '/',
        b'b' => '\u{0008}',
        b'f' => '\u{000c}',
        b'n' => '\n',
        b'r' => '\r',
        b't' => '\t',
        _ => return None,
    })
}

fn escaped_char(data: &[u8], start: usize) -> Result<(char, usize), WireError> {
    let first = hex4(data, start)?;
    let mut end = start + 4;
    let decoded = if (0xd800..=0xdbff).contains(&first) {
        match data[end..] {
            [b'\\', b'u', ..] => {}
            [] | [b'\\'] | [0..=0x1f, ..] => return Err(WireError::Malformed),
            [b'\\', escape, ..] if short_escape(escape).is_none() => {
                return Err(WireError::Malformed);
            }
            _ => return Err(WireError::InvalidUnicode),
        }
        let low = hex4(data, end + 2)?;
        end += 6;
        char::decode_utf16([first, low]).next().and_then(Result::ok)
    } else {
        char::from_u32(u32::from(first))
    };
    Ok((decoded.ok_or(WireError::InvalidUnicode)?, end))
}

fn canonical_composition(
    ch: char,
    left: Option<char>,
    next_mark: Option<(char, u8)>,
    hidden_marks: &mut Vec<(char, u8, char)>,
) -> Option<char> {
    use unicode_normalization::char::{canonical_combining_class, compose, decompose_canonical};
    let mut first = true;
    let mut combined = None;
    decompose_canonical(ch, |part| {
        if first {
            first = false;
            if left.is_none_or(|s| compose(s, part).is_none()) {
                combined = Some(part);
            }
        } else if let Some(base) = combined {
            combined = compose(base, part);
            if combined.is_some() {
                let class = match next_mark {
                    Some((next, class)) if next == part => class,
                    _ => canonical_combining_class(part),
                };
                if class != 0 {
                    hidden_marks.push((part, class, base));
                }
            }
        }
    });
    combined.filter(|&s| s == ch)
}

fn checked_nfc_class(
    starter: &mut Option<(char, bool)>,
    previous_class: u8,
    hidden_marks: &mut Vec<(char, u8, char)>,
    ch: char,
) -> Option<u8> {
    use unicode_normalization::{
        IsNormalized,
        char::{canonical_combining_class, is_combining_mark},
        is_nfc_quick,
    };
    let class = if is_combining_mark(ch) {
        match hidden_marks.iter().find(|(mark, _, _)| *mark == ch) {
            Some(&(_, class, _)) => class,
            None => canonical_combining_class(ch),
        }
    } else {
        match is_nfc_quick([ch].into_iter()) {
            IsNormalized::No => return None,
            IsNormalized::Yes => {
                hidden_marks.clear();
                *starter = Some((ch, true));
                return Some(0);
            }
            IsNormalized::Maybe => 0,
        }
    };
    if class != 0 && previous_class > class {
        return None;
    }
    let mut left = None;
    if let Some((base, needs_parts)) = *starter
        && (previous_class == 0 || previous_class < class)
    {
        left = Some(base);
        if class != 0 {
            if needs_parts {
                canonical_composition(base, None, Some((ch, class)), hidden_marks)?;
                *starter = Some((base, false));
            }
            if let Some(&(_, _, prefix)) = hidden_marks.iter().find(|(_, k, _)| *k > class) {
                left = Some(prefix);
            }
        }
    }
    if class == 0 {
        hidden_marks.clear();
        *starter = Some((ch, false));
    }
    canonical_composition(ch, left, None, hidden_marks)?;
    Some(class)
}

enum StringRoom {
    Bytes(usize),
    Decimal,
}

struct Cursor<'a> {
    data: &'a str,
    offset: usize,
    items: usize,
    bytes: usize,
}

enum Tag {
    Null,
    Boolean,
    Number,
    String,
    List,
    Context,
}

impl Tag {
    fn of_json(first: u8) -> Option<Self> {
        Some(match first {
            b'n' => Self::Null,
            b't' | b'f' => Self::Boolean,
            b'-' | b'0'..=b'9' => Self::Number,
            b'"' => Self::String,
            b'[' => Self::List,
            b'{' => Self::Context,
            _ => return None,
        })
    }
}

enum Pending {
    List {
        rows: Vec<Value>,
        layout: ValueLayout,
    },
    Context {
        fields: ContextRows,
        key: Arc<str>,
    },
}

struct ContextRows {
    layout: ValueLayout,
    keys: BTreeSet<Arc<str>>,
    rows: Vec<Entry>,
}

impl ContextRows {
    fn new() -> Self {
        Self {
            layout: ValueLayout::empty(),
            keys: BTreeSet::new(),
            rows: Vec::new(),
        }
    }

    fn name(&mut self, cursor: &mut Cursor<'_>, format: Format) -> Result<Arc<str>, JsonError> {
        let tagged = format == Format::Tagged;
        if tagged {
            cursor.opening(b'[')?;
            cursor.opening(b'"')?;
        } else if !cursor.eat(b'"') {
            return Err(JsonError::Malformed);
        }
        let name = cursor.context_key()?;
        if !self.keys.insert(Arc::clone(&name)) {
            return Err(if tagged {
                JsonError::DuplicateContextKey
            } else {
                JsonError::DuplicateJsonKey
            });
        }
        if tagged {
            cursor.delimiter(b',')?;
        } else if !cursor.eat(b':') {
            return Err(JsonError::Malformed);
        }
        Ok(name)
    }

    fn push(&mut self, name: Arc<str>, value: Value) {
        self.layout.push(value.layout(), value.kind(), Some(&name));
        self.rows.push(Entry { name, value });
    }

    fn finish(self) -> Value {
        // All child sizes, decoded key identities, and prefix limits were
        // settled while reading; the cached layout needs no closing pass.
        Value::Context(Collection::with_layout(self.rows, self.layout))
    }
}

impl<'a> Cursor<'a> {
    fn peek(&mut self) -> Option<u8> {
        while self
            .raw()
            .is_some_and(|b| matches!(b, b' ' | b'\t' | b'\r' | b'\n'))
        {
            self.offset += 1;
        }
        self.raw()
    }
    fn raw(&self) -> Option<u8> {
        self.data.as_bytes().get(self.offset).copied()
    }

    fn eat(&mut self, want: u8) -> bool {
        if self.peek() == Some(want) {
            self.offset += 1;
            return true;
        }
        false
    }

    fn begin_value(&mut self, depth: usize) -> Result<(), WireError> {
        self.items += 1;
        if depth > MAX_DEPTH || self.items > MAX_VALUE_ITEMS {
            return Err(WireError::Limit);
        }
        Ok(())
    }

    fn decoded_bytes(&mut self, bytes: usize) -> Result<(), WireError> {
        self.bytes += bytes;
        if self.bytes > MAX_VALUE_BYTES {
            return Err(WireError::Limit);
        }
        Ok(())
    }

    fn decoded_number(&mut self, text: &str) -> Result<Value, JsonError> {
        let number = literal::parse(text, literal::TextStyle::Bare).map_err(|error| {
            error
                .bare_range_diagnostic(text)
                .map_or(JsonError::InvalidValue, JsonError::InvalidNumber)
        })?;
        self.decoded_bytes(LOGICAL_NUMBER_BYTES)?;
        Ok(Value::Number(number))
    }

    fn value(&mut self, format: Format) -> Result<Value, JsonError> {
        let tagged = format == Format::Tagged;
        let mut pending = Vec::new();
        'next_value: loop {
            self.begin_value(pending.len() + 1)?;
            let tag = if tagged {
                self.opening(b'[')?;
                let tag = self
                    .read_tag([
                        ("null", Some(Tag::Null)),
                        ("boolean", Some(Tag::Boolean)),
                        ("number", Some(Tag::Number)),
                        ("string", Some(Tag::String)),
                        ("list", Some(Tag::List)),
                        ("context", Some(Tag::Context)),
                        ("function", None),
                    ])?
                    .ok_or(JsonError::UnsupportedType)?;
                if !matches!(tag, Tag::Null) {
                    self.delimiter(b',')?;
                }
                tag
            } else {
                self.peek()
                    .and_then(Tag::of_json)
                    .ok_or(JsonError::Malformed)?
            };

            let mut value = match tag {
                Tag::Null => {
                    if !tagged {
                        self.consume_word("null")?;
                    }
                    self.decoded_bytes(LayoutUse::ATOM_BYTES)?;
                    Value::Null
                }
                Tag::Boolean => {
                    let value = match self.peek() {
                        Some(b't') => {
                            self.consume_word("true")?;
                            true
                        }
                        Some(b'f') => {
                            self.consume_word("false")?;
                            false
                        }
                        _ => return Err(self.other_value()),
                    };
                    self.decoded_bytes(LayoutUse::ATOM_BYTES)?;
                    Value::Boolean(value)
                }
                Tag::Number => {
                    if tagged {
                        let raw = self.read_string(StringRoom::Decimal)?;
                        self.decoded_number(&raw)?
                    } else {
                        let raw = self.number()?;
                        self.decoded_number(raw)?
                    }
                }
                Tag::String => Value::String(self.string()?),
                Tag::List => {
                    self.opening(b'[')?;
                    let layout = ValueLayout::empty();
                    if self.eat(b']') {
                        Value::List(Collection::with_layout(Vec::new(), layout))
                    } else {
                        pending.push(Pending::List {
                            rows: Vec::new(),
                            layout,
                        });
                        continue;
                    }
                }
                Tag::Context => {
                    self.opening(if tagged { b'[' } else { b'{' })?;
                    let mut fields = ContextRows::new();
                    if self.eat(if tagged { b']' } else { b'}' }) {
                        fields.finish()
                    } else {
                        let key = fields.name(self, format)?;
                        pending.push(Pending::Context { fields, key });
                        continue;
                    }
                }
            };

            loop {
                if tagged {
                    self.delimiter(b']')?;
                }
                match pending.pop() {
                    None => return Ok(value),
                    Some(Pending::List {
                        mut rows,
                        mut layout,
                    }) => {
                        layout.push(value.layout(), value.kind(), None);
                        rows.push(value);
                        if self.eat(b']') {
                            value = Value::List(Collection::with_layout(rows, layout));
                        } else {
                            if !self.eat(b',') {
                                return Err(JsonError::Malformed);
                            }
                            pending.push(Pending::List { rows, layout });
                            continue 'next_value;
                        }
                    }
                    Some(Pending::Context { mut fields, key }) => {
                        if tagged {
                            self.delimiter(b']')?;
                        }
                        fields.push(key, value);
                        if self.eat(if tagged { b']' } else { b'}' }) {
                            value = fields.finish();
                        } else {
                            if !self.eat(b',') {
                                return Err(JsonError::Malformed);
                            }
                            let key = fields.name(self, format)?;
                            pending.push(Pending::Context { fields, key });
                            continue 'next_value;
                        }
                    }
                }
            }
        }
    }

    fn ensure_end(&mut self) -> Result<(), WireError> {
        if self.peek().is_some() {
            Err(WireError::Trailing)
        } else {
            Ok(())
        }
    }

    fn opening(&mut self, expected: u8) -> Result<(), JsonError> {
        if self.eat(expected) {
            Ok(())
        } else {
            Err(self.other_value())
        }
    }

    fn delimiter(&mut self, expected: u8) -> Result<(), JsonError> {
        if self.eat(expected) {
            Ok(())
        } else if matches!(self.peek(), Some(b',' | b']')) {
            Err(JsonError::InvalidValue)
        } else {
            Err(JsonError::Malformed)
        }
    }

    /// The error where the tagged form takes a different value.
    fn other_value(&mut self) -> JsonError {
        let json = match self.peek() {
            Some(b']') => self.data[..self.offset].trim_ascii_end().ends_with('['),
            Some(first) => Tag::of_json(first).is_some(),
            None => false,
        };
        if json {
            JsonError::InvalidValue
        } else {
            JsonError::Malformed
        }
    }

    fn consume_word(&mut self, token: &str) -> Result<(), WireError> {
        if !self.data[self.offset..].starts_with(token) {
            return Err(WireError::Malformed);
        }
        self.offset += token.len();
        Ok(())
    }

    fn number(&mut self) -> Result<&'a str, WireError> {
        let start = self.offset;
        if self.raw() == Some(b'-') {
            self.offset += 1;
        }
        match self.raw() {
            Some(b'0') => self.offset += 1,
            Some(b'1'..=b'9') => {
                if self.digits(start)? {
                    return Ok(&self.data[start..self.offset]);
                }
            }
            _ => return Err(WireError::Malformed),
        }
        if self.raw() == Some(b'.') {
            self.offset += 1;
            if self.digits(start)? {
                return Ok(&self.data[start..self.offset]);
            }
        }
        // An exponent is legal RFC 8259 syntax. Scan that complete
        // lexeme (or the over-width prefix), then let the shared
        // decimal parser enforce the subset's exponent ban.
        if matches!(self.raw(), Some(b'e' | b'E')) {
            self.offset += 1;
            if matches!(self.raw(), Some(b'+' | b'-')) {
                self.offset += 1;
            }
            if self.digits(start)? {
                return Ok(&self.data[start..self.offset]);
            }
        }
        Ok(&self.data[start..self.offset])
    }

    // Stop scanning once the parser has enough bytes to decide the fixed
    // numeric-text contract. Only literal::parse classifies that prefix.
    fn digits(&mut self, token_start: usize) -> Result<bool, WireError> {
        let digit_start = self.offset;
        while matches!(self.raw(), Some(b'0'..=b'9')) {
            self.offset += 1;
            if self.offset - token_start > literal::MAX_DECIMAL_INPUT_BYTES {
                return Ok(true);
            }
        }
        if self.offset == digit_start {
            return Err(WireError::Malformed);
        }
        Ok(false)
    }

    fn string_room(&self) -> usize {
        MAX_VALUE_STRING_BYTES.min(MAX_VALUE_BYTES.saturating_sub(self.bytes))
    }

    fn context_key(&mut self) -> Result<Arc<str>, JsonError> {
        let room = self.string_room();
        let start = self.offset;
        let mut decoded = None;
        let mut len = 0;
        let mut hidden_marks = Vec::new();
        let mut starter = None;
        let mut previous_class = 0;
        loop {
            let char_start = self.offset;
            let escaped = self.raw() == Some(b'\\');
            let Some(ch) = self.string_char()? else {
                break;
            };
            if !crate::syntax::name_char(ch, len == 0) {
                return Err(JsonError::InvalidContextKey);
            }
            let class = if ch.is_ascii() || ('\u{ac00}'..='\u{d7a3}').contains(&ch) {
                hidden_marks.clear();
                starter = Some((ch, false));
                0
            } else {
                checked_nfc_class(&mut starter, previous_class, &mut hidden_marks, ch)
                    .ok_or(JsonError::InvalidContextKey)?
            };
            if !fits_output(len, ch.len_utf8(), room) {
                return Err(JsonError::ResourceLimit);
            }
            previous_class = class;
            if escaped && decoded.is_none() {
                decoded = Some(String::from(&self.data[start..char_start]));
            }
            if let Some(key) = &mut decoded {
                key.push(ch);
            }
            len += ch.len_utf8();
        }
        if len == 0 {
            return Err(JsonError::InvalidContextKey);
        }
        self.bytes += len;
        Ok(match decoded {
            Some(key) => key.into(),
            None => self.data[start..self.offset - 1].into(),
        })
    }

    fn string(&mut self) -> Result<Arc<str>, JsonError> {
        let text = self.read_string(StringRoom::Bytes(self.string_room()))?;
        self.bytes += text.len();
        Ok(Arc::from(text.as_ref()))
    }

    #[inline(always)]
    fn string_char(&mut self) -> Result<Option<char>, JsonError> {
        let byte = self.raw().ok_or(JsonError::Malformed)?;
        let start = self.offset;
        self.offset += 1;
        match byte {
            b'"' => return Ok(None),
            b'\\' => {}
            0..=0x1f => return Err(JsonError::Malformed),
            0x20..=0x7f => return Ok(Some(char::from(byte))),
            _ => {
                let ch = self.data[start..]
                    .chars()
                    .next()
                    .ok_or(JsonError::Malformed)?;
                self.offset = start + ch.len_utf8();
                return Ok(Some(ch));
            }
        }
        let escape = self.raw().ok_or(JsonError::Malformed)?;
        self.offset += 1;
        if escape != b'u' {
            return short_escape(escape).map(Some).ok_or(JsonError::Malformed);
        }
        let (ch, end) = escaped_char(self.data.as_bytes(), self.offset)?;
        self.offset = end;
        Ok(Some(ch))
    }

    fn read_tag<T, const N: usize>(&mut self, mut choices: [(&str, T); N]) -> Result<T, JsonError> {
        self.opening(b'"')?;
        let mut remaining = N;
        while let Some(ch) = self.string_char()? {
            for i in (0..remaining).rev() {
                if let Some(rest) = choices[i].0.strip_prefix(ch) {
                    choices[i].0 = rest;
                } else {
                    remaining -= 1;
                    choices.swap(i, remaining);
                }
            }
            if remaining == 0 {
                return Err(JsonError::InvalidValue);
            }
        }
        choices
            .into_iter()
            .take(remaining)
            .find(|(name, _)| name.is_empty())
            .map(|(_, tag)| tag)
            .ok_or(JsonError::InvalidValue)
    }

    fn read_string(&mut self, room: StringRoom) -> Result<Cow<'a, str>, JsonError> {
        let numeric_prefix = matches!(room, StringRoom::Decimal);
        let limit = match room {
            StringRoom::Bytes(bytes) => Some(bytes),
            StringRoom::Decimal => None,
        };
        self.opening(b'"')?;
        let mut result = String::new();
        loop {
            let start = self.offset;
            let room = limit.map(|limit| limit - result.len());
            while self
                .raw()
                .is_some_and(|b| b >= 0x20 && !matches!(b, b'"' | b'\\'))
            {
                if room == Some(self.offset - start) {
                    return Err(JsonError::ResourceLimit);
                }
                self.offset += 1;
                if numeric_prefix
                    && result.len() + self.offset - start > literal::MAX_DECIMAL_INPUT_BYTES
                    && self.data.is_char_boundary(self.offset)
                {
                    result.push_str(&self.data[start..self.offset]);
                    return Ok(Cow::Owned(result));
                }
            }
            if result.is_empty() && self.raw() == Some(b'"') {
                self.offset += 1;
                return Ok(Cow::Borrowed(&self.data[start..self.offset - 1]));
            }
            result.push_str(&self.data[start..self.offset]);
            let Some(ch) = self.string_char()? else {
                return Ok(Cow::Owned(result));
            };
            if limit.is_some_and(|limit| !fits_output(result.len(), ch.len_utf8(), limit)) {
                return Err(JsonError::ResourceLimit);
            }
            result.push(ch);
            if numeric_prefix && result.len() > literal::MAX_DECIMAL_INPUT_BYTES {
                return Ok(Cow::Owned(result));
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    // RFC 8259 §3. Tagged JSON v1 also restricts node tags to known values.
    #[test]
    fn json_rejects_unknown_value_tokens_and_tag_names() {
        assert_eq!(
            Value::from_json(br#"[null,?]"#).err(),
            Some(JsonError::Malformed)
        );
        assert_eq!(
            Value::from_tagged_json(br#"["feelite/v1",["unknown"]]"#).err(),
            Some(JsonError::InvalidValue)
        );
    }

    // RFC 8259 §2–§7. The tagged form takes only some JSON values.
    #[test]
    fn text_that_is_not_json_differs_from_json_of_another_form() {
        for text in [
            "",
            " ",
            "x",
            "]",
            "[",
            "[1",
            "[1 2]",
            "[1,]",
            "[,1]",
            "[1}",
            "[}",
            "{",
            "{1:2}",
            "{x:2}",
            "{,}",
            r#"{"a""#,
            r#"{"a" 1}"#,
            r#"{"a":}"#,
            r#"{"a":1"#,
            r#"{"a":1 "b":2}"#,
            r#"{"a":1,}"#,
            r#"{"a":1]"#,
            r#"{"\q":0}"#,
            r#"{"\u00zz":0}"#,
            r#"{"a"#,
            r#""\u00zz""#,
            r#""\u12""#,
            "\"\t\"",
            "[01]",
            "-",
            "1.",
            "nul",
            "tru",
        ] {
            assert_eq!(
                decode(text.as_bytes()).err(),
                Some(JsonError::Malformed),
                "{text}"
            );
        }
        for (text, expected) in [
            ("", JsonError::Malformed),
            ("[", JsonError::Malformed),
            ("[x", JsonError::Malformed),
            (r#"["feelite/v1""#, JsonError::Malformed),
            (r#"["feelite/v1" ["null"]]"#, JsonError::Malformed),
            (r#"["feelite/v1",]"#, JsonError::Malformed),
            (r#"["feelite/v1",["null"]"#, JsonError::Malformed),
            (r#"["feelite/v1",["null"}]"#, JsonError::Malformed),
            (r#"["feelite/v1",["boolean",x]]"#, JsonError::Malformed),
            (r#"["feelite/v1",["boolean",]]"#, JsonError::Malformed),
            (r#"["feelite/v1",["number",x]]"#, JsonError::Malformed),
            (
                r#"["feelite/v1",["list",[["null"] ["null"]]]]"#,
                JsonError::Malformed,
            ),
            (
                r#"["feelite/v1",["list",[["null"],]]]"#,
                JsonError::Malformed,
            ),
            (
                r#"["feelite/v1",["context",[["a",["null"]] ["b",["null"]]]]]"#,
                JsonError::Malformed,
            ),
            (
                r#"["feelite/v1",["context",[["a" ["null"]]]]]"#,
                JsonError::Malformed,
            ),
            ("null", JsonError::InvalidValue),
            ("{}", JsonError::InvalidValue),
            ("[]", JsonError::InvalidValue),
            ("[1]", JsonError::InvalidValue),
            (r#"["feelite/v2",["null"]]"#, JsonError::InvalidValue),
            (r#"["feelite/v1"]"#, JsonError::InvalidValue),
            (r#"["feelite/v1",null]"#, JsonError::InvalidValue),
            (r#"["feelite/v1",[]]"#, JsonError::InvalidValue),
            (r#"["feelite/v1",[ ]]"#, JsonError::InvalidValue),
            (r#"["feelite/v1",["null"],1]"#, JsonError::InvalidValue),
            (r#"["feelite/v1",["null",1]]"#, JsonError::InvalidValue),
            (r#"["feelite/v1",["boolean"]]"#, JsonError::InvalidValue),
            (r#"["feelite/v1",["boolean",1]]"#, JsonError::InvalidValue),
            (r#"["feelite/v1",["number",1]]"#, JsonError::InvalidValue),
            (r#"["feelite/v1",["string",null]]"#, JsonError::InvalidValue),
            (r#"["feelite/v1",["list",{}]]"#, JsonError::InvalidValue),
            (r#"["feelite/v1",["list",[1]]]"#, JsonError::InvalidValue),
            (r#"["feelite/v1",["list",[[]]]]"#, JsonError::InvalidValue),
            (r#"["feelite/v1",["context",{}]]"#, JsonError::InvalidValue),
            (
                r#"["feelite/v1",["context",[[]]]]"#,
                JsonError::InvalidValue,
            ),
            (
                r#"["feelite/v1",["context",[["a"]]]]"#,
                JsonError::InvalidValue,
            ),
            (
                r#"["feelite/v1",["context",[[1,["null"]]]]]"#,
                JsonError::InvalidValue,
            ),
        ] {
            assert_eq!(
                decode_tagged(text.as_bytes()).err(),
                Some(expected),
                "{text}"
            );
        }
    }

    #[test]
    fn invalid_key_stops_at_impossible_character() {
        for (format, node) in [
            (Format::Standard, br#"{"!unused":null}"#.as_slice()),
            (Format::Standard, br#"{"a\u00b5unused":null}"#),
            (Format::Standard, br#"{"\u212bunused":null}"#),
            (Format::Standard, br#"{"e\u0301unused":null}"#),
            (Format::Standard, br#"{"\uac00\u11a8unused":null}"#),
            (
                Format::Standard,
                br#"{"a\ud81b\udd63\ud81b\udd68unused":null}"#,
            ),
            (Format::Standard, br#"{"\u00e9\u0334\u0323unused":null}"#),
            (Format::Standard, br#"{"q\u0315\u0300unused":null}"#),
            (Format::Standard, br#"{"\u00e4\u0323unused":null}"#),
            (Format::Standard, br#"{"\u00e9\u031b\u0323unused":null}"#),
            (
                Format::Tagged,
                br#"["context",[["\u1100\u1161unused",["null"]]]]"#,
            ),
            (
                Format::Tagged,
                br#"["context",[["\u0031unused",["null"]]]]"#,
            ),
            (Format::Tagged, br#"["context",[["a!unused",["null"]]]]"#),
        ] {
            let mut cursor = decoder(node).unwrap();
            assert!(matches!(
                cursor.value(format),
                Err(JsonError::InvalidContextKey)
            ));
            assert!(cursor.data[cursor.offset..].starts_with("unused"));
        }
    }

    #[test]
    fn context_keys_keep_blocked_combinations() {
        for key in [
            "a\u{09c7}\u{0334}\u{09be}",
            "a\u{16d63}\u{0334}\u{16d68}",
            "\u{00e1}\u{0301}",
            "\u{00e9}\u{0334}\u{0316}\u{0315}",
            "\u{00e9}\u{0334}q\u{0323}",
            "e\u{0305}\u{0301}",
            "q\u{0323}\u{0301}",
            "\u{00e9}\u{031b}\u{0324}\u{0323}",
        ] {
            let plain = format!(r#"{{"{key}":null}}"#);
            let tagged = format!(r#"["feelite/v1",["context",[["{key}",["null"]]]]]"#);
            for value in [
                Value::from_json(plain.as_bytes()).unwrap(),
                Value::from_tagged_json(tagged.as_bytes()).unwrap(),
            ] {
                assert!(matches!(value.get(key), Some(Value::Null)));
            }
        }
    }

    #[test]
    fn invalid_tag_stops_at_impossible_prefix() {
        for node in [br#"["nux-unused"]"#.as_slice(), br#"["\u006ex-unused"]"#] {
            let mut cursor = decoder(node).unwrap();
            assert!(matches!(
                cursor.value(Format::Tagged),
                Err(JsonError::InvalidValue)
            ));
            assert!(cursor.data[cursor.offset..].contains("unused"));
        }
        assert!(matches!(
            Value::from_tagged_json(br#"["\u0066eelite\/v1",["\u006eull"]]"#),
            Ok(Value::Null)
        ));
    }

    #[test]
    fn json_rejects_excess_decoded_items() {
        let standard = format!("[{}null]", "null,".repeat(120_000));
        let tagged = format!(
            r#"["feelite/v1",["list",[{}["null"]]]]"#,
            r#"["null"],"#.repeat(120_000)
        );
        assert_eq!(
            Value::from_json(standard.as_bytes()).err(),
            Some(JsonError::ResourceLimit)
        );
        assert_eq!(
            Value::from_tagged_json(tagged.as_bytes()).err(),
            Some(JsonError::ResourceLimit)
        );
    }

    #[test]
    fn json_rejects_excess_decoded_depth() {
        let standard = format!("{}null{}", "[".repeat(600), "]".repeat(600));
        let tagged = format!(
            r#"["feelite/v1",{}["null"]{}]"#,
            r#"["context",[["x","#.repeat(600),
            "]]]".repeat(600)
        );
        assert_eq!(
            Value::from_json(standard.as_bytes()).err(),
            Some(JsonError::ResourceLimit)
        );
        assert_eq!(
            Value::from_tagged_json(tagged.as_bytes()).err(),
            Some(JsonError::ResourceLimit)
        );
    }

    #[test]
    fn json_rejects_overlong_decoded_strings_and_keys() {
        let text = r"\u00e9".repeat(40_000);
        let key = "a".repeat(80_000);
        for standard in [format!(r#""{text}""#), format!(r#"{{"{key}":null}}"#)] {
            assert_eq!(
                Value::from_json(standard.as_bytes()).err(),
                Some(JsonError::ResourceLimit)
            );
        }
        for tagged in [
            format!(r#"["feelite/v1",["string","{text}"]]"#),
            format!(r#"["feelite/v1",["context",[["{key}",["null"]]]]]"#),
        ] {
            assert_eq!(
                Value::from_tagged_json(tagged.as_bytes()).err(),
                Some(JsonError::ResourceLimit)
            );
        }
    }

    #[test]
    fn json_decodes_utf8_and_escapes() {
        for (data, expected) in [
            (r#""é😀""#, "é😀"),
            (r#""é\uD83D\uDE00""#, "é😀"),
            (r#""\u00e9😀""#, "é😀"),
            (r#""x\ny""#, "x\ny"),
            (r#""""#, ""),
        ] {
            assert_eq!(decode(data.as_bytes()).unwrap().as_str(), Some(expected));
        }
        assert_eq!(decode(br#""ab"#).err(), Some(JsonError::Malformed));
    }

    #[test]
    fn json_rejects_excess_input_text() {
        let mut input = vec![b' '; 17 << 20];
        for (decode, suffix) in [
            (Value::from_json as fn(&[u8]) -> _, b"null".as_slice()),
            (Value::from_tagged_json, br#"["feelite/v1",["null"]]"#),
        ] {
            input.extend_from_slice(suffix);
            assert_eq!(decode(&input).err(), Some(JsonError::ResourceLimit));
            input.truncate(17 << 20);
        }
    }

    #[test]
    fn tagged_wrappers_do_not_add_items_or_depth() {
        let list = Value::new_list(vec![Value::Null; 60_000]).unwrap();
        let tagged = list.to_tagged_json().unwrap();
        assert_eq!(
            Value::from_tagged_json(&tagged)
                .unwrap()
                .as_list()
                .unwrap()
                .len(),
            60_000
        );

        let mut inner = Value::Null;
        for _ in 0..480 {
            inner = Value::new_context(vec![Entry {
                name: "x".into(),
                value: inner,
            }])
            .unwrap();
        }
        let tagged = inner.to_tagged_json().unwrap();
        let decoded = Value::from_tagged_json(&tagged).unwrap();
        assert_eq!(decoded.to_json().unwrap(), inner.to_json().unwrap());
    }

    // Reject decoded duplicate keys and exponent-form numbers.
    #[test]
    fn returns_first_wire_error() {
        assert_eq!(
            decode(br#"{"a":0,"a":0,"z":"\uD800"}"#).err(),
            Some(JsonError::DuplicateJsonKey)
        );
        assert_eq!(
            decode(br#"{"a":1e0,"\u0061":???}"#).err(),
            Some(JsonError::InvalidValue)
        );
        assert_eq!(decode(b"1e0 true").err(), Some(JsonError::InvalidValue));
    }

    #[test]
    fn both_json_formats_decode_pairs_and_reject_invalid_unicode() {
        for (payload, expected) in [
            (r"\uD800\uDC00\u0061", Ok("\u{10000}a")),
            (r"\uDBFF\uDFFF\\", Ok("\u{10ffff}\\")),
            (r"\uFFFF", Ok("\u{ffff}")),
            (r"\uDC00", Err(JsonError::InvalidValue)),
            (r"\uDBFF", Err(JsonError::InvalidValue)),
            (r"\uD83D\u0041", Err(JsonError::InvalidValue)),
            (r"\uD83D\uD800", Err(JsonError::InvalidValue)),
            (r"\uD83D\uDExx", Err(JsonError::Malformed)),
            (r"\uD83D\uDE", Err(JsonError::Malformed)),
            (r"\uD83D\n", Err(JsonError::InvalidValue)),
            (r"\uD83Dx", Err(JsonError::InvalidValue)),
            (r"\uD83D\q", Err(JsonError::Malformed)),
            ("\\uD83D\u{1f}", Err(JsonError::Malformed)),
            (r"\q", Err(JsonError::Malformed)),
        ] {
            let standard = format!("\"{payload}\"");
            let tagged = format!(r#"["feelite/v1",["string","{payload}"]]"#);
            for value in [
                Value::from_json(standard.as_bytes()),
                Value::from_tagged_json(tagged.as_bytes()),
            ] {
                assert_eq!(
                    value.map(|value| value.as_str().unwrap().to_owned()),
                    expected.clone().map(str::to_owned),
                    "{payload}"
                );
            }
        }
    }

    #[test]
    fn a_text_cut_off_anywhere_is_malformed() {
        let text =
            r#" {"a" : [-10.25, true, false, null, "x\n\uD83D\uDE00\u0041é", []], "b": {}} "#;
        let value = decode(text.as_bytes()).unwrap();
        let tagged = String::from_utf8(value.to_tagged_json().unwrap())
            .unwrap()
            .replace('\u{1F600}', r"\uD83D\uDE00");
        assert_eq!(
            decode_tagged(tagged.as_bytes()).unwrap().to_tagged_json(),
            value.to_tagged_json()
        );
        for (text, parse) in [
            (text, decode as fn(&[u8]) -> Result<Value, JsonError>),
            (&tagged, decode_tagged),
        ] {
            let complete = text.trim_end().len();
            for (end, _) in text.char_indices().take_while(|&(end, _)| end < complete) {
                let cut = &text[..end];
                assert_eq!(
                    parse(cut.as_bytes()).err(),
                    Some(JsonError::Malformed),
                    "{cut}"
                );
            }
        }
    }

    // Reject a duplicate decoded key as soon as it is encountered.
    #[test]
    fn duplicate_decoded_key_precedes_a_bad_member_value() {
        use std::fmt::Write;

        let mut source = String::from("{");
        for i in 0..67 {
            write!(source, "\"key{i}\":null,").unwrap();
        }
        source.push_str(r#""key\u0030" INVALID"#);
        assert_eq!(
            decode(source.as_bytes()).err(),
            Some(JsonError::DuplicateJsonKey)
        );
    }

    #[test]
    fn keeps_numeric_values_and_object_key_order() {
        let value = decode(br#"{"z":2.00,"a":-0}"#).unwrap();
        let entries = value.as_entries().unwrap();
        assert_eq!(entries.len(), 2);
        assert_eq!(&*entries[0].name, "z");
        assert_eq!(
            entries[0]
                .value
                .as_number()
                .unwrap()
                .to_decimal_text()
                .unwrap(),
            "2"
        );
        assert_eq!(&*entries[1].name, "a");
        assert_eq!(
            entries[1]
                .value
                .as_number()
                .unwrap()
                .to_decimal_text()
                .unwrap(),
            "0"
        );
    }

    // RFC 8259 §2 permits only SP, HTAB, CR and LF as JSON whitespace.
    #[test]
    fn does_not_confuse_nonbreaking_space_with_json_space() {
        assert_eq!(
            decode("\u{a0}true".as_bytes()).err(),
            Some(JsonError::Malformed)
        );
    }
}
pub(crate) struct Writer {
    output: Vec<u8>,
}

impl Writer {
    pub(crate) fn new() -> Self {
        Self { output: Vec::new() }
    }

    pub(crate) fn finish(self) -> Vec<u8> {
        self.output
    }

    pub(crate) fn put(&mut self, text: &[u8]) {
        self.output.extend_from_slice(text);
    }

    pub(crate) fn quoted_decimal(&mut self, decimal: &crate::number::decimal_text::PlainDecimal) {
        self.put(b"\"");
        self.put(decimal.as_bytes());
        self.put(b"\"");
    }

    pub(crate) fn quoted(&mut self, text: &str) {
        self.put(b"\"");
        let mut start = 0;
        for (i, c) in text.char_indices() {
            let escaped: &[u8] = match c {
                '"' => b"\\\"",
                '\\' => b"\\\\",
                '\u{0008}' => b"\\b",
                '\u{000c}' => b"\\f",
                '\n' => b"\\n",
                '\r' => b"\\r",
                '\t' => b"\\t",
                '<' => b"\\u003c",
                '>' => b"\\u003e",
                '&' => b"\\u0026",
                '\u{2028}' => b"\\u2028",
                '\u{2029}' => b"\\u2029",
                c if c <= '\u{001f}' => {
                    const HEX: &[u8; 16] = b"0123456789abcdef";
                    let escape = [
                        b'\\',
                        b'u',
                        b'0',
                        b'0',
                        HEX[(c as usize) >> 4],
                        HEX[(c as usize) & 15],
                    ];
                    self.put(&text.as_bytes()[start..i]);
                    self.put(&escape);
                    start = i + c.len_utf8();
                    continue;
                }
                _ => continue,
            };
            self.put(&text.as_bytes()[start..i]);
            self.put(escaped);
            start = i + c.len_utf8();
        }
        self.put(&text.as_bytes()[start..]);
        self.put(b"\"");
    }
}

#[cfg(test)]
#[test]
fn quoted_wire_escapes_preserve_multibyte_boundaries() {
    let prefix = "a".repeat(4092);
    let suffix = "😀".repeat(4097);
    let input = format!("{prefix}😀<∫&{suffix}");
    let encoded = format!(r#""{prefix}😀\u003c∫\u0026{suffix}""#);
    let mut writer = Writer::new();
    writer.quoted(&input);
    assert_eq!(writer.finish(), encoded.as_bytes());
    assert_eq!(
        decode(encoded.as_bytes()).unwrap().as_str(),
        Some(input.as_str())
    );
}
