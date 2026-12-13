// SPDX-License-Identifier: Apache-2.0
// Direct AST parser for XML Schema 1.0 Appendix F, with XPath F&O 2.0 §7.6.1
// anchors, reluctant quantifiers, backreferences and flags.
use super::unicode_tables::{fold_range, property, shorthand};

type Range = (u32, u32);
const MAX_SOURCE: usize = 16_384;
const MAX_DEPTH: usize = 64;
const MAX_GROUPS: usize = 128;
const MAX_REPEAT: usize = 1 << 20;
const MAX_INTERVALS: usize = 32_768;
const MAX_CP: u32 = 0x10_FFFF;

#[derive(Debug, PartialEq, Eq)]
pub(super) enum RegexError {
    InvalidFlag(&'static str),
    InvalidPattern(&'static str),
    EmptyMatch(&'static str),
    InvalidReplacement(&'static str),
    SubsetRestriction(&'static str),
    StackLimit,
    OutputLimit,
}

#[derive(Debug, PartialEq, Eq)]
pub(super) struct Pattern {
    pub(super) root: Expr,
    pub(super) groups: usize,
    pub(super) default_dot: bool,
}

#[derive(Debug, PartialEq, Eq)]
pub(super) enum Expr {
    Empty,
    Seq(Vec<Expr>),
    Alt(Vec<Expr>),
    Class(Vec<Range>),
    Dot {
        all: bool,
    },
    Anchor {
        start: bool,
        multiline: bool,
    },
    Capture {
        group: usize,
        inner: Box<Expr>,
    },
    Backref {
        group: usize,
        insensitive: bool,
    },
    Repeat {
        inner: Box<Expr>,
        min: usize,
        max: Option<usize>,
        greedy: bool,
    },
}

#[derive(Default)]
pub(super) struct Flags {
    insensitive: bool,
    multiline: bool,
    dotall: bool,
    extended: bool,
}

fn syntax(message: &'static str) -> RegexError {
    RegexError::InvalidPattern(message)
}

impl Flags {
    pub(super) fn from_bytes(text: &[u8]) -> Result<Self, RegexError> {
        let mut flags = Self::default();
        for flag in text {
            match flag {
                b'i' => flags.insensitive = true,
                b'm' => flags.multiline = true,
                b's' => flags.dotall = true,
                b'x' => flags.extended = true,
                _ => return Err(RegexError::InvalidFlag("unknown regular expression flag")),
            }
        }
        Ok(flags)
    }
}

pub(super) struct SourceText<'a>(&'a str);

impl<'a> SourceText<'a> {
    pub(super) fn new(text: &'a str) -> Result<Self, RegexError> {
        if text.len() > MAX_SOURCE {
            return Err(RegexError::SubsetRestriction(
                "regular expression pattern source exceeds the supported size",
            ));
        }
        Ok(Self(text))
    }
}

pub(super) fn parse(source: SourceText<'_>, flags: Flags) -> Result<Pattern, RegexError> {
    let SourceText(source) = source;
    let mut chars = Vec::with_capacity(source.len());
    let mut class_depth = 0usize;
    let mut escaped = false;
    for ch in source.chars() {
        if flags.extended && class_depth == 0 && matches!(ch, '\t' | '\n' | '\r' | ' ') {
            continue;
        }
        chars.push(ch);
        if escaped {
            escaped = false;
        } else {
            match ch {
                '[' => class_depth += 1,
                ']' => class_depth = class_depth.saturating_sub(1),
                '\\' => escaped = true,
                _ => (),
            }
        }
    }
    let mut parser = Parser {
        chars,
        cursor: 0,
        flags,
        groups: 0,
        closed_groups: [false; MAX_GROUPS + 1],
        default_dot: false,
    };
    let root = parser.alternation(1)?;
    if parser.current().is_some() {
        return Err(syntax("unbalanced closing parenthesis"));
    }
    Ok(Pattern {
        root,
        groups: parser.groups,
        default_dot: parser.default_dot,
    })
}

struct Parser {
    chars: Vec<char>,
    cursor: usize,
    flags: Flags,
    groups: usize,
    closed_groups: [bool; MAX_GROUPS + 1],
    default_dot: bool,
}

enum ClassItem {
    Scalar(char, bool),
    Set(Vec<Range>),
}

impl Parser {
    fn current(&self) -> Option<char> {
        self.chars.get(self.cursor).copied()
    }

    fn next_is(&self, ch: char) -> bool {
        self.chars.get(self.cursor + 1) == Some(&ch)
    }

    fn accept(&mut self, ch: char) -> bool {
        if self.current() == Some(ch) {
            self.cursor += 1;
            true
        } else {
            false
        }
    }

    fn advance(&mut self) -> Result<char, RegexError> {
        let ch = self
            .current()
            .ok_or_else(|| syntax("unexpected end of pattern"))?;
        self.cursor += 1;
        Ok(ch)
    }

    fn alternation(&mut self, depth: usize) -> Result<Expr, RegexError> {
        if depth > MAX_DEPTH {
            return Err(RegexError::SubsetRestriction(
                "regular expression nesting exceeds the supported depth",
            ));
        }
        let first = self.sequence(depth)?;
        if !self.accept('|') {
            return Ok(first);
        }
        let mut branches = Vec::new();
        branches.push(first);
        loop {
            let branch = self.sequence(depth)?;
            branches.push(branch);
            if !self.accept('|') {
                break;
            }
        }
        Ok(Expr::Alt(branches))
    }

    fn sequence(&mut self, depth: usize) -> Result<Expr, RegexError> {
        let starts_piece = |ch| !matches!(ch, ')' | '|');
        if !self.current().is_some_and(starts_piece) {
            return Ok(Expr::Empty);
        }
        let atom = self.atom(depth)?;
        let first = self.quantified(atom)?;
        if !self.current().is_some_and(starts_piece) {
            return Ok(first);
        }

        let mut nodes = Vec::new();
        nodes.push(first);
        loop {
            let atom = self.atom(depth)?;
            let piece = self.quantified(atom)?;
            nodes.push(piece);
            if !self.current().is_some_and(starts_piece) {
                return Ok(Expr::Seq(nodes));
            }
        }
    }

    fn atom(&mut self, depth: usize) -> Result<Expr, RegexError> {
        let ch = self.advance()?;
        let atom = match ch {
            '(' => {
                if self.current() == Some('?') {
                    return Err(syntax("XPath 2.0 has no group extensions"));
                }
                if self.groups == MAX_GROUPS {
                    return Err(RegexError::SubsetRestriction(
                        "regular expression capture count exceeds the supported maximum",
                    ));
                }
                self.groups += 1;
                let group = self.groups;
                let inner = self.alternation(depth + 1)?;
                if !self.accept(')') {
                    return Err(syntax("unclosed group"));
                }
                self.closed_groups[group] = true;

                Ok(Expr::Capture {
                    group,
                    inner: Box::new(inner),
                })
            }
            '[' => {
                let ranges = self.character_class(depth + 1)?;
                Ok(Expr::Class(ranges))
            }
            '\\' if self.current().is_some_and(|ch| matches!(ch, '1'..='9')) => {
                self.backreference()
            }
            '\\' => {
                let item = self.escape()?;
                let ranges = self.item_ranges(item);
                Ok(Expr::Class(ranges))
            }
            '.' => {
                self.default_dot |= !self.flags.dotall;
                Ok(Expr::Dot {
                    all: self.flags.dotall,
                })
            }
            '^' | '$' => Ok(Expr::Anchor {
                start: ch == '^',
                multiline: self.flags.multiline,
            }),
            '*' | '+' | '?' | '{' | '}' | ']' => Err(syntax("unexpected metacharacter")),
            _ => {
                let ranges = self.scalar_range(ch, ch);
                Ok(Expr::Class(ranges))
            }
        }?;
        Ok(atom)
    }

    fn backreference(&mut self) -> Result<Expr, RegexError> {
        let beginning = self.cursor;
        let mut number = 0usize;
        for &ch in &self.chars[beginning..] {
            if !ch.is_ascii_digit() {
                break;
            }
            let candidate = number * 10 + usize::from(ch as u8 - b'0');
            if candidate > self.groups {
                break;
            }
            number = candidate;
            self.cursor += 1;
        }
        if self.cursor == beginning {
            return Err(syntax("backreference names no preceding group"));
        }
        if !self.closed_groups[number] {
            return Err(syntax("backreference names an unclosed group"));
        }
        Ok(Expr::Backref {
            group: number,
            insensitive: self.flags.insensitive,
        })
    }

    fn quantified(&mut self, inner: Expr) -> Result<Expr, RegexError> {
        let (minimum, maximum) = match self.current() {
            Some('?') => {
                self.cursor += 1;
                (0, Some(1))
            }
            Some('*') => {
                self.cursor += 1;
                (0, None)
            }
            Some('+') => {
                self.cursor += 1;
                (1, None)
            }
            Some('{') => {
                self.cursor += 1;
                let low = self.quantity()?;
                let high = if self.accept(',') {
                    if self.current().is_some_and(|ch| ch.is_ascii_digit()) {
                        Some(self.quantity()?)
                    } else {
                        None
                    }
                } else {
                    Some(low)
                };
                if !self.accept('}') || high.is_some_and(|high| high < low) {
                    return Err(syntax("invalid repetition bounds"));
                }
                (low, high)
            }
            _ => return Ok(inner),
        };
        let greedy = !self.accept('?');

        Ok(Expr::Repeat {
            inner: Box::new(inner),
            min: minimum,
            max: maximum,
            greedy,
        })
    }

    fn quantity(&mut self) -> Result<usize, RegexError> {
        let start = self.cursor;
        let mut number = 0usize;
        while let Some(ch) = self.current().filter(char::is_ascii_digit) {
            number = number * 10 + usize::from(ch as u8 - b'0');
            if number > MAX_REPEAT {
                return Err(RegexError::SubsetRestriction(
                    "regular expression repetition exceeds the supported maximum",
                ));
            }
            self.cursor += 1;
        }
        if self.cursor == start {
            Err(syntax("missing repetition count"))
        } else {
            Ok(number)
        }
    }

    fn character_class(&mut self, depth: usize) -> Result<Vec<Range>, RegexError> {
        if depth > MAX_DEPTH {
            return Err(RegexError::SubsetRestriction(
                "regular expression nesting exceeds the supported depth",
            ));
        }
        let negated = self.accept('^');
        let mut members = Vec::new();
        let mut count = 0usize;
        loop {
            match self.current() {
                None => return Err(syntax("empty or unclosed character class")),
                Some(']') => {
                    if count == 0 {
                        return Err(syntax("empty or unclosed character class"));
                    }
                    self.cursor += 1;
                    return finish_class(members, negated);
                }
                Some('-') if self.next_is('[') => {
                    if count == 0 {
                        return Err(syntax("subtraction has no base class"));
                    }
                    self.cursor += 2;
                    let excluded = self.character_class(depth + 1)?;
                    if !self.accept(']') {
                        return Err(syntax("subtraction must end the character class"));
                    }
                    let included = finish_class(members, negated)?;
                    return difference(&included, &excluded);
                }
                _ => {}
            }

            let item = self.class_item(count == 0)?;
            count += 1;
            let after_dash = self.chars.get(self.cursor + 1).copied();
            let begins_subtraction_after_dash =
                after_dash == Some('-') && self.chars.get(self.cursor + 2) == Some(&'[');
            let ranges = if self.current() == Some('-')
                && after_dash.is_some_and(|ch| ch != ']' && ch != '[')
                && !begins_subtraction_after_dash
            {
                let ClassItem::Scalar(low, false) = item else {
                    return Err(syntax("range endpoint must be one character"));
                };
                self.cursor += 1;
                if self.current() == Some('-') {
                    return Err(syntax("unescaped dash is not a range endpoint"));
                }
                let ClassItem::Scalar(high, _) = self.class_item(false)? else {
                    return Err(syntax("invalid character range"));
                };
                if high < low {
                    return Err(syntax("invalid character range"));
                }
                self.scalar_range(low, high)
            } else {
                self.item_ranges(item)
            };
            if ranges.len() > MAX_INTERVALS - members.len() {
                return Err(RegexError::SubsetRestriction(
                    "regular expression class exceeds the supported interval count",
                ));
            }

            members.extend(ranges);
        }
    }

    fn class_item(&mut self, first: bool) -> Result<ClassItem, RegexError> {
        let ch = self.advance()?;
        if ch == '\\' {
            return self.escape();
        }
        if matches!(ch, '[' | ']') {
            return Err(syntax("invalid character class member"));
        }
        let unescaped_dash = ch == '-';
        if unescaped_dash
            && !first
            && self.current() != Some(']')
            && !(self.current() == Some('-') && self.next_is('['))
        {
            return Err(syntax("invalid character class member"));
        }
        Ok(ClassItem::Scalar(ch, unescaped_dash))
    }

    fn escape(&mut self) -> Result<ClassItem, RegexError> {
        let ch = self.current().ok_or_else(|| syntax("trailing backslash"))?;
        self.cursor += 1;
        let set = if matches!(ch, 'p' | 'P') {
            if !self.accept('{') {
                return Err(syntax("malformed Unicode property"));
            }
            let start = self.cursor;
            while self.current().is_some_and(|ch| ch != '}') {
                self.cursor += 1;
            }
            if !self.accept('}') {
                return Err(syntax("malformed Unicode property"));
            }
            let chars = &self.chars[start..self.cursor - 1];

            Some((
                property(chars).ok_or_else(|| syntax("unknown Unicode category or block"))?,
                ch == 'P',
            ))
        } else {
            shorthand(ch).map(|values| (values, ch.is_ascii_uppercase()))
        };
        if let Some((values, negated)) = set {
            return Ok(ClassItem::Set(if negated {
                difference(&[(0, MAX_CP)], values)?
            } else {
                values.to_vec()
            }));
        }

        let scalar = match ch {
            'n' => '\n',
            'r' => '\r',
            't' => '\t',
            '\\' | '|' | '.' | '?' | '*' | '+' | '(' | ')' | '{' | '}' | '$' | '-' | '[' | ']'
            | '^' => ch,
            _ => return Err(syntax("invalid XPath escape")),
        };
        Ok(ClassItem::Scalar(scalar, false))
    }

    fn item_ranges(&mut self, item: ClassItem) -> Vec<Range> {
        match item {
            ClassItem::Scalar(ch, _) => self.scalar_range(ch, ch),
            ClassItem::Set(ranges) => ranges,
        }
    }

    fn scalar_range(&mut self, low: char, high: char) -> Vec<Range> {
        let range = (u32::from(low), u32::from(high));
        if self.flags.insensitive {
            normalize(fold_range(range))
        } else {
            vec![range]
        }
    }
}

fn normalize(mut values: Vec<Range>) -> Vec<Range> {
    values.sort_unstable();
    values.dedup_by(|next, kept| {
        let joins = next.0 <= kept.1 + 1;
        if joins {
            kept.1 = kept.1.max(next.1);
        }
        joins
    });
    values
}

fn finish_class(ranges: Vec<Range>, negative: bool) -> Result<Vec<Range>, RegexError> {
    let ranges = normalize(ranges);
    if negative {
        difference(&[(0, MAX_CP)], &ranges)
    } else {
        Ok(ranges)
    }
}

fn difference(included: &[Range], excluded: &[Range]) -> Result<Vec<Range>, RegexError> {
    let mut result = Vec::new();
    let mut from = 0;
    for &(first, last) in included {
        let mut next = Some(first);
        while let (Some(cursor), Some(&(start, end))) = (next, excluded.get(from)) {
            if start > last {
                break;
            }
            if end < cursor {
                from += 1;
                continue;
            }
            if cursor < start {
                push_interval(&mut result, (cursor, start - 1))?;
            }
            if end >= last {
                next = None;
                break;
            }
            next = Some(end + 1);
            from += 1;
        }
        if let Some(cursor) = next {
            push_interval(&mut result, (cursor, last))?;
        }
    }
    Ok(result)
}

fn push_interval(result: &mut Vec<Range>, interval: Range) -> Result<(), RegexError> {
    if result.len() == MAX_INTERVALS {
        return Err(RegexError::SubsetRestriction(
            "regular expression class exceeds the supported interval count",
        ));
    }
    result.push(interval);
    Ok(())
}

#[cfg(test)]
#[path = "front_spec_tests.rs"]
mod tests;
