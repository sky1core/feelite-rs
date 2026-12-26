// SPDX-License-Identifier: Apache-2.0

use super::front::{Expr, Pattern, RegexError};
use super::unicode_tables::case_equivalent;

const STACK_WORDS: usize = 65_536;
const BATCH_STEPS: usize = 256;

pub(super) struct Match {
    pub(super) overall: (usize, usize),
    captures: Vec<Capture>,
}

impl Match {
    pub(super) fn group(&self, index: usize) -> Option<(usize, usize)> {
        if index == 0 {
            Some(self.overall)
        } else {
            self.captures
                .get(index)
                .and_then(|slot| slot.at(self.overall.0).span)
        }
    }
}

#[derive(Clone, Copy)]
enum Atom<'a> {
    Class(&'a [(u32, u32)]),
    Dot(bool),
}

impl Atom<'_> {
    fn accepts(self, c: char) -> bool {
        match self {
            Self::Class(ranges) => super::super::in_char_ranges(ranges, c),
            Self::Dot(all) => all || !matches!(c, '\n' | '\r'),
        }
    }
}

enum Op<'a> {
    Atom(Atom<'a>),
    Anchor(bool, bool),
    Open(usize),
    Close(usize),
    Ref(usize, bool),
    Jump(usize),
    Fork(usize),
    AtomRepeat(Atom<'a>, usize, Option<usize>, bool),
    Repeat,
    Head(usize, Option<usize>, bool, usize),
    Next(usize),
    Leave,
    Accept,
}

struct Emitter<'a> {
    code: Vec<Op<'a>>,
}

impl<'a> Emitter<'a> {
    fn push(&mut self, op: Op<'a>) -> usize {
        let at = self.code.len();
        self.code.push(op);
        at
    }

    // The front end bounds nested groups/classes before constructing this AST.
    fn emit(&mut self, expr: &'a Expr) {
        match expr {
            Expr::Empty => {}
            Expr::Seq(exprs) => {
                for expr in exprs {
                    self.emit(expr);
                }
            }
            Expr::Alt(exprs) => {
                let mut exits = Vec::new();
                let mut alternatives = exprs.iter().peekable();
                while let Some(expr) = alternatives.next() {
                    if alternatives.peek().is_some() {
                        let fork = self.push(Op::Fork(0));
                        self.emit(expr);
                        exits.push(self.push(Op::Jump(0)));
                        self.code[fork] = Op::Fork(self.code.len());
                    } else {
                        self.emit(expr);
                    }
                }
                for exit in exits {
                    self.code[exit] = Op::Jump(self.code.len());
                }
            }
            Expr::Class(ranges) => {
                self.push(Op::Atom(Atom::Class(ranges)));
            }
            Expr::Dot { all } => {
                self.push(Op::Atom(Atom::Dot(*all)));
            }
            Expr::Anchor { start, multiline } => {
                self.push(Op::Anchor(*start, *multiline));
            }
            Expr::Capture { group, inner } => {
                self.push(Op::Open(*group));
                self.emit(inner);
                self.push(Op::Close(*group));
            }
            Expr::Backref { group, insensitive } => {
                self.push(Op::Ref(*group, *insensitive));
            }
            Expr::Repeat {
                inner,
                min,
                max,
                greedy,
            } => {
                let atom = match inner.as_ref() {
                    Expr::Class(ranges) => Some(Atom::Class(ranges)),
                    Expr::Dot { all } => Some(Atom::Dot(*all)),
                    _ => None,
                };
                if let Some(atom) = atom {
                    self.push(Op::AtomRepeat(atom, *min, *max, *greedy));
                } else {
                    self.push(Op::Repeat);
                    let head = self.push(Op::Head(*min, *max, *greedy, 0));
                    self.emit(inner);
                    self.push(Op::Next(head));
                    let leave = self.push(Op::Leave);
                    self.code[head] = Op::Head(*min, *max, *greedy, leave);
                }
            }
        }
    }
}

pub(super) struct Vm<'a> {
    code: Vec<Op<'a>>,
    /// Whether a backreference reads the group. Index 0 is the whole match.
    referenced: Vec<bool>,
}

#[derive(Clone, Copy, Default)]
struct Capture {
    origin: usize,
    start: usize,
    span: Option<(usize, usize)>,
}

impl Capture {
    fn at(self, origin: usize) -> Self {
        if self.origin == origin {
            self
        } else {
            Self {
                origin,
                start: 0,
                span: None,
            }
        }
    }
}

#[derive(Clone, Copy)]
struct Loop {
    count: usize,
    start: Reached,
    stalled: bool,
}

/// What a later step of the match can observe of an iteration. An empty
/// iteration can set a group that held text to the empty string.
#[derive(Clone, Copy, PartialEq, Eq)]
struct Reached {
    pos: usize,
    emptied: usize,
}

enum Undo {
    Capture(usize, Capture),
    LoopChanged(Loop),
    LoopPushed,
    LoopPopped(Loop),
}

#[derive(Clone, Copy)]
enum Resume<'a> {
    At,
    Shrink(usize),
    Grow(Atom<'a>, usize),
}

struct Choice<'a> {
    pc: usize,
    pos: usize,
    emptied: usize,
    undo: usize,
    resume: Resume<'a>,
}

struct State<'a> {
    pc: usize,
    pos: usize,
    /// How often a referenced group changed from text to the empty string.
    emptied: usize,
    captures: Vec<Capture>,
    loops: Vec<Loop>,
    choices: Vec<Choice<'a>>,
    undo: Vec<Undo>,
}

impl<'a> State<'a> {
    fn choose(&mut self, pc: usize, pos: usize, resume: Resume<'a>) -> Result<(), RegexError> {
        if self.choices.len() >= STACK_WORDS / 3 {
            return Err(RegexError::StackLimit);
        }
        self.choices.push(Choice {
            pc,
            pos,
            emptied: self.emptied,
            undo: self.undo.len(),
            resume,
        });
        Ok(())
    }

    fn reached(&self) -> Reached {
        Reached {
            pos: self.pos,
            emptied: self.emptied,
        }
    }

    fn remember(&mut self, item: Undo) -> Result<(), RegexError> {
        if !self.choices.is_empty() {
            if self.undo.len() >= STACK_WORDS {
                return Err(RegexError::StackLimit);
            }
            self.undo.push(item);
        }
        Ok(())
    }
}

// Search/rollback/repeat/backreference are resumable; no transition scans an
// input-dependent number of characters. The caller owns batching and policy.
enum Phase<'a> {
    Origin,
    Instruction,
    Backtrack,
    Rollback(Choice<'a>),
    Backreference {
        left: usize,
        right: usize,
        remaining: usize,
        insensitive: bool,
    },
    RepeatAtom {
        atom: Atom<'a>,
        floor: usize,
        ceiling: usize,
        target: usize,
        greedy: bool,
    },
}

pub(super) enum Progress {
    Pending,
    Complete(Option<(usize, usize)>),
}

pub(super) struct Search<'vm, 'pattern, 'input> {
    vm: &'vm Vm<'pattern>,
    input: &'input [char],
    origin: usize,
    last_origin: usize,
    state: State<'pattern>,
    phase: Phase<'pattern>,
}

impl<'a> Vm<'a> {
    pub(super) fn new(pattern: &'a Pattern) -> Self {
        let mut emitter = Emitter { code: Vec::new() };
        emitter.emit(&pattern.root);
        emitter.push(Op::Accept);
        let mut referenced = vec![false; pattern.groups + 1];
        for op in &emitter.code {
            if let Op::Ref(group, _) = op {
                referenced[*group] = true;
            }
        }
        Self {
            code: emitter.code,
            referenced,
        }
    }

    pub(super) fn search<'vm, 'input>(
        &'vm self,
        input: &'input [char],
        origin: usize,
    ) -> Search<'vm, 'a, 'input> {
        let last_origin = if matches!(self.code[0], Op::Anchor(true, false)) {
            0
        } else {
            input.len()
        };
        Search {
            vm: self,
            input,
            origin,
            last_origin,
            state: State {
                pc: 0,
                pos: 0,
                emptied: 0,
                choices: Vec::new(),
                loops: Vec::new(),
                undo: Vec::new(),
                captures: vec![Capture::default(); self.referenced.len()],
            },
            phase: Phase::Origin,
        }
    }
}

impl Search<'_, '_, '_> {
    // Check caller stops between batches, not inside this VM transition.
    pub(super) fn advance(&mut self) -> Result<Progress, RegexError> {
        for _ in 0..BATCH_STEPS {
            if let complete @ Progress::Complete(_) = self.step()? {
                return Ok(complete);
            }
        }
        Ok(Progress::Pending)
    }

    pub(super) fn matched(self, overall: (usize, usize)) -> Match {
        Match {
            overall,
            captures: self.state.captures,
        }
    }

    fn step(&mut self) -> Result<Progress, RegexError> {
        let input = self.input;
        let state = &mut self.state;
        let code = &self.vm.code;
        self.phase = match std::mem::replace(&mut self.phase, Phase::Instruction) {
            Phase::Origin => {
                if self.origin > self.last_origin {
                    return Ok(Progress::Complete(None));
                }
                let begins = match code[0] {
                    Op::Atom(atom) | Op::AtomRepeat(atom, 1.., _, _) => {
                        input.get(self.origin).is_some_and(|&c| atom.accepts(c))
                    }
                    _ => true,
                };
                if begins {
                    state.pc = 0;
                    state.pos = self.origin;
                    state.loops.clear();
                    state.undo.clear();
                    Phase::Instruction
                } else {
                    self.origin += 1;
                    Phase::Origin
                }
            }
            Phase::Backtrack => match state.choices.pop() {
                Some(choice) => Phase::Rollback(choice),
                None => {
                    self.origin += 1;
                    Phase::Origin
                }
            },
            Phase::Rollback(choice) => {
                if state.undo.len() > choice.undo {
                    match state.undo.pop().expect("checkpoint is in undo log") {
                        Undo::Capture(group, old) => state.captures[group] = old,
                        Undo::LoopChanged(old) => {
                            *state.loops.last_mut().expect("active loop") = old
                        }
                        Undo::LoopPushed => {
                            state.loops.pop();
                        }
                        Undo::LoopPopped(old) => state.loops.push(old),
                    }
                    Phase::Rollback(choice)
                } else {
                    state.pc = choice.pc;
                    state.pos = choice.pos;
                    state.emptied = choice.emptied;
                    match choice.resume {
                        Resume::At => Phase::Instruction,
                        Resume::Shrink(floor) => {
                            if state.pos > floor {
                                state.choose(state.pc, state.pos - 1, Resume::Shrink(floor))?;
                            }
                            Phase::Instruction
                        }
                        Resume::Grow(atom, ceiling) => {
                            if atom.accepts(input[state.pos]) {
                                state.pos += 1;
                                if state.pos < ceiling {
                                    state.choose(
                                        state.pc,
                                        state.pos,
                                        Resume::Grow(atom, ceiling),
                                    )?;
                                }
                                Phase::Instruction
                            } else {
                                Phase::Backtrack
                            }
                        }
                    }
                }
            }
            Phase::Backreference {
                left,
                right,
                remaining,
                insensitive,
            } => {
                if remaining == 0 {
                    state.pos = right;
                    Phase::Instruction
                } else {
                    let i = remaining - 1;
                    let a = input[left + i];
                    let b = input[state.pos + i];
                    if a == b || insensitive && case_equivalent(a, b) {
                        Phase::Backreference {
                            left,
                            right,
                            remaining: i,
                            insensitive,
                        }
                    } else {
                        Phase::Backtrack
                    }
                }
            }
            Phase::RepeatAtom {
                atom,
                floor,
                ceiling,
                target,
                greedy,
            } => {
                if state.pos < target && atom.accepts(input[state.pos]) {
                    state.pos += 1;
                    Phase::RepeatAtom {
                        atom,
                        floor,
                        ceiling,
                        target,
                        greedy,
                    }
                } else if state.pos < floor {
                    Phase::Backtrack
                } else {
                    if greedy && state.pos > floor {
                        state.choose(state.pc, state.pos - 1, Resume::Shrink(floor))?;
                    } else if !greedy && state.pos < ceiling {
                        state.choose(state.pc, state.pos, Resume::Grow(atom, ceiling))?;
                    }
                    Phase::Instruction
                }
            }
            Phase::Instruction => {
                if state.choices.is_empty() {
                    state.undo.clear();
                }
                let pc = state.pc;
                state.pc += 1;
                match code[pc] {
                    Op::Accept => {
                        return Ok(Progress::Complete(Some((self.origin, state.pos))));
                    }
                    Op::Atom(atom) => {
                        if input.get(state.pos).is_some_and(|&c| atom.accepts(c)) {
                            state.pos += 1;
                        } else {
                            self.phase = Phase::Backtrack;
                            return Ok(Progress::Pending);
                        }
                    }
                    Op::Anchor(start, multiline) => {
                        let prev_lf = state.pos > 0 && input[state.pos - 1] == '\n';
                        let matched = if start {
                            state.pos == 0 || multiline && prev_lf && state.pos < input.len()
                        } else if state.pos == input.len() {
                            !multiline || !prev_lf
                        } else {
                            multiline && input[state.pos] == '\n'
                        };
                        if !matched {
                            self.phase = Phase::Backtrack;
                            return Ok(Progress::Pending);
                        }
                    }
                    Op::Open(group) | Op::Close(group) => {
                        let old = state.captures[group];
                        state.remember(Undo::Capture(group, old))?;
                        let mut active = old.at(self.origin);
                        if matches!(code[pc], Op::Open(_)) {
                            active.start = state.pos;
                        } else {
                            if self.vm.referenced[group]
                                && active.start == state.pos
                                && active.span.is_some_and(|(start, end)| start < end)
                            {
                                state.emptied += 1;
                            }
                            active.span = Some((active.start, state.pos));
                        }
                        state.captures[group] = active;
                    }
                    Op::Ref(group, insensitive) => {
                        if let Some((a, b)) = state.captures[group].at(self.origin).span {
                            let end = state.pos + b - a;
                            self.phase = if end <= input.len() {
                                Phase::Backreference {
                                    left: a,
                                    right: end,
                                    remaining: b - a,
                                    insensitive,
                                }
                            } else {
                                Phase::Backtrack
                            };
                            return Ok(Progress::Pending);
                        }
                    }
                    Op::Jump(to) => state.pc = to,
                    Op::Fork(to) => state.choose(to, state.pos, Resume::At)?,
                    Op::AtomRepeat(atom, min, max, greedy) => {
                        let ceiling =
                            state.pos + max.unwrap_or(usize::MAX).min(input.len() - state.pos);
                        let floor = state.pos.saturating_add(min);
                        self.phase = if floor <= ceiling {
                            Phase::RepeatAtom {
                                atom,
                                floor,
                                ceiling,
                                target: if greedy { ceiling } else { floor },
                                greedy,
                            }
                        } else {
                            Phase::Backtrack
                        };
                        return Ok(Progress::Pending);
                    }
                    Op::Repeat => {
                        state.remember(Undo::LoopPushed)?;
                        state.loops.push(Loop {
                            count: 0,
                            start: state.reached(),
                            stalled: false,
                        });
                    }
                    Op::Head(min, max, greedy, leave) => {
                        let frame = *state.loops.last().expect("active loop");
                        if frame.count >= min {
                            if frame.stalled || max.is_some_and(|n| frame.count >= n) {
                                state.pc = leave;
                            } else if greedy {
                                state.choose(leave, state.pos, Resume::At)?;
                            } else {
                                state.choose(state.pc, state.pos, Resume::At)?;
                                state.pc = leave;
                            }
                        }
                    }
                    Op::Next(head) => {
                        let old = *state.loops.last().expect("active loop");
                        state.remember(Undo::LoopChanged(old))?;
                        *state.loops.last_mut().expect("active loop") = Loop {
                            count: old.count + 1,
                            start: state.reached(),
                            stalled: old.start == state.reached(),
                        };
                        state.pc = head;
                    }
                    Op::Leave => {
                        let old = state.loops.pop().expect("active loop");
                        state.remember(Undo::LoopPopped(old))?;
                    }
                }
                Phase::Instruction
            }
        };
        Ok(Progress::Pending)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::eval::regex::front::{Flags, parse};

    #[test]
    fn large_sequences_alternatives_and_repetitions_match() {
        let long = "a".repeat(16_384);
        let digits = "a0".repeat(256);
        for (source, input, expected) in [
            (String::new(), "", 0),
            (long.clone(), long.as_str(), 16_384),
            ("a||".repeat(4_096), "a", 1),
            ("a||".repeat(4_096), "b", 0),
            (format!("{}b", "a|".repeat(4_096)), "b", 1),
            ("((a|b)*)?".repeat(64), "ab", 2),
            ("[a-z]{1,99}[0-9]*".repeat(256), digits.as_str(), 512),
        ] {
            let pattern = parse(&source, Flags::default()).unwrap();
            let vm = Vm::new(&pattern);
            let input: Vec<char> = input.chars().collect();
            let mut search = vm.search(&input, 0);
            loop {
                if let Progress::Complete(matched) = search.advance().unwrap() {
                    assert_eq!(matched, Some((0, expected)), "{source:?}");
                    break;
                }
            }
        }
    }

    #[test]
    fn bounded_match_batches_preserve_capture_spans_after_rollback() {
        let input: Vec<_> = "b"
            .repeat(32)
            .chars()
            .chain("a".repeat(700).chars())
            .chain(['Z'])
            .collect();
        let source = "^(b?){32}(a{400}|a{700})Z$";
        let pattern = parse(source, Flags::default()).unwrap();
        let vm = Vm::new(&pattern);
        let mut search = vm.search(&input, 0);
        let mut suspended = false;
        let overall = loop {
            match search.advance().unwrap() {
                Progress::Complete(hit) => break hit.unwrap(),
                Progress::Pending => suspended = true,
            }
        };
        assert!(suspended);
        let hit = search.matched(overall);
        assert_eq!(hit.overall, (0, 733));
        assert_eq!(hit.group(2), Some((32, 732)));
    }
}
