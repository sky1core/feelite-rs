// SPDX-License-Identifier: Apache-2.0

use crate::{
    Entry, JsonError, Value,
    number::{LOGICAL_NUMBER_BYTES, literal},
    value::{Collection, LayoutUse, MAX_DEPTH, ValueLayout, ValueLimits},
};
use std::{collections::BTreeSet, sync::Arc};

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
    cursor.tagged_delimiter(b'[')?;
    if cursor.read_string(StringRoom::Tag)? != VERSION {
        return Err(JsonError::InvalidValue);
    }
    cursor.tagged_delimiter(b',')?;
    let result = cursor.value(Format::Tagged)?;
    cursor.tagged_delimiter(b']')?;
    cursor.ensure_end()?;
    Ok(result)
}

fn hex4(data: &[u8], start: usize) -> Result<u16, WireError> {
    data.get(start..start + 4)
        .ok_or(WireError::InvalidUnicode)?
        .iter()
        .try_fold(0u16, |acc, &b| {
            (b as char)
                .to_digit(16)
                .map(|digit| (acc << 4) | digit as u16)
                .ok_or(WireError::InvalidUnicode)
        })
}

fn escaped_char(data: &[u8], start: usize) -> Result<(char, usize), WireError> {
    let first = hex4(data, start)?;
    let mut end = start + 4;
    let decoded = if (0xd800..=0xdbff).contains(&first) {
        if data.get(end..end + 2) != Some(b"\\u") {
            return Err(WireError::InvalidUnicode);
        }
        let low = hex4(data, end + 2)?;
        end += 6;
        char::decode_utf16([first, low]).next().and_then(Result::ok)
    } else {
        char::from_u32(u32::from(first))
    };
    Ok((decoded.ok_or(WireError::InvalidUnicode)?, end))
}

enum StringRoom {
    Bytes(usize),
    Decimal,
    Tag,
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
            cursor.tagged_delimiter(b'[')?;
        }
        let name = cursor.string().map_err(|error| match error {
            JsonError::Malformed if !tagged => JsonError::InvalidValue,
            error => error,
        })?;
        if !crate::syntax::ascii_identifier(&name) {
            return Err(JsonError::InvalidContextKey);
        }
        let name: Arc<str> = name.into();
        if !self.keys.insert(Arc::clone(&name)) {
            return Err(if tagged {
                JsonError::DuplicateContextKey
            } else {
                JsonError::DuplicateJsonKey
            });
        }
        if tagged {
            cursor.tagged_delimiter(b',')?;
        } else if !cursor.eat(b':') {
            return Err(JsonError::Malformed);
        }
        Ok(name)
    }

    fn push(&mut self, name: Arc<str>, value: Value) {
        self.layout.push(
            value.layout(),
            value.kind(),
            Some(crate::value::LayoutKey::Classified {
                name: &name,
                identifiers_valid: true,
            }),
        );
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
        if depth > MAX_DEPTH || self.items > ValueLimits::HARD.items {
            return Err(WireError::Limit);
        }
        Ok(())
    }

    fn decoded_bytes(&mut self, bytes: usize) -> Result<(), WireError> {
        self.bytes += bytes;
        if self.bytes > ValueLimits::HARD.bytes {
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
                self.tagged_delimiter(b'[')?;
                let tag = match self.read_string(StringRoom::Tag)?.as_str() {
                    "null" => Tag::Null,
                    "boolean" => Tag::Boolean,
                    "number" => Tag::Number,
                    "string" => Tag::String,
                    "list" => Tag::List,
                    "context" => Tag::Context,
                    "function" => return Err(JsonError::UnsupportedType),
                    _ => return Err(JsonError::InvalidValue),
                };
                if !matches!(tag, Tag::Null) {
                    self.tagged_delimiter(b',')?;
                }
                tag
            } else {
                match self.peek() {
                    Some(b'n') => Tag::Null,
                    Some(b't' | b'f') => Tag::Boolean,
                    Some(b'-' | b'0'..=b'9') => Tag::Number,
                    Some(b'"') => Tag::String,
                    Some(b'[') => Tag::List,
                    Some(b'{') => Tag::Context,
                    _ => return Err(JsonError::Malformed),
                }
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
                        _ => return Err(JsonError::InvalidValue),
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
                Tag::String => Value::String(self.string()?.into()),
                Tag::List => {
                    self.tagged_delimiter(b'[')?;
                    let layout = ValueLayout::empty();
                    if self.eat(b']') {
                        Value::List(Collection::with_layout(Vec::new(), layout))
                    } else {
                        if !tagged && self.peek() == Some(b'}') {
                            return Err(JsonError::InvalidValue);
                        }
                        pending.push(Pending::List {
                            rows: Vec::new(),
                            layout,
                        });
                        continue;
                    }
                }
                Tag::Context => {
                    self.tagged_delimiter(if tagged { b'[' } else { b'{' })?;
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
                    self.tagged_delimiter(b']')?;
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
                            if tagged {
                                self.tagged_delimiter(b',')?;
                            } else if self.peek() == Some(b'}') {
                                return Err(JsonError::InvalidValue);
                            } else if !self.eat(b',') {
                                return Err(JsonError::Malformed);
                            }
                            pending.push(Pending::List { rows, layout });
                            continue 'next_value;
                        }
                    }
                    Some(Pending::Context { mut fields, key }) => {
                        if tagged {
                            self.tagged_delimiter(b']')?;
                        }
                        fields.push(key, value);
                        if self.eat(if tagged { b']' } else { b'}' }) {
                            value = fields.finish();
                        } else {
                            if tagged {
                                self.tagged_delimiter(b',')?;
                            } else if !self.eat(b',') {
                                return Err(JsonError::InvalidValue);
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

    fn tagged_delimiter(&mut self, expected: u8) -> Result<(), JsonError> {
        if self.eat(expected) {
            Ok(())
        } else {
            Err(JsonError::InvalidValue)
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

    fn string(&mut self) -> Result<String, JsonError> {
        let room = ValueLimits::HARD.string_room(self.bytes);
        let text = self.read_string(StringRoom::Bytes(room))?;
        self.bytes += text.len();
        Ok(text)
    }

    fn read_string(&mut self, room: StringRoom) -> Result<String, JsonError> {
        let numeric_prefix = matches!(room, StringRoom::Decimal);
        let limit = match room {
            StringRoom::Bytes(bytes) => Some(bytes),
            StringRoom::Decimal | StringRoom::Tag => None,
        };
        if !self.eat(b'"') {
            return Err(JsonError::InvalidValue);
        }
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
                    return Ok(result);
                }
            }
            result.push_str(&self.data[start..self.offset]);
            match self.raw() {
                Some(b'"') => {
                    self.offset += 1;
                    return Ok(result);
                }
                Some(b'\\') => self.offset += 1,
                _ => return Err(JsonError::Malformed),
            }
            let escape = self.raw().ok_or(JsonError::Malformed)?;
            self.offset += 1;
            let ch = match escape {
                b'"' => '"',
                b'\\' => '\\',
                b'/' => '/',
                b'b' => '\u{0008}',
                b'f' => '\u{000c}',
                b'n' => '\n',
                b'r' => '\r',
                b't' => '\t',
                b'u' => {
                    let (ch, end) = escaped_char(self.data.as_bytes(), self.offset)?;
                    self.offset = end;
                    ch
                }
                _ => return Err(JsonError::Malformed),
            };
            if limit.is_some_and(|limit| ch.len_utf8() > limit - result.len()) {
                return Err(JsonError::ResourceLimit);
            }
            result.push(ch);
            if numeric_prefix && result.len() > literal::MAX_DECIMAL_INPUT_BYTES {
                return Ok(result);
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
            (r"\uD83D\uDExx", Err(JsonError::InvalidValue)),
            (r"\uD83D\uDE", Err(JsonError::InvalidValue)),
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
                .to_decimal_text(41)
                .unwrap(),
            "2"
        );
        assert_eq!(&*entries[1].name, "a");
        assert_eq!(
            entries[1]
                .value
                .as_number()
                .unwrap()
                .to_decimal_text(41)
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
