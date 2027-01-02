// SPDX-License-Identifier: Apache-2.0
use super::*;
use crate::syntax::{
    Arguments, Bracket, CalleeKind, Expr, ExprKind, FilterMode, NameFallback, NamedArguments,
    ParsedTree, RowName,
};
use std::ops::Range;

pub(super) type Reg = u32;
pub(super) type Pc = u32;

#[derive(Clone, Copy)]
pub(super) enum Operand {
    Constant(u32),
    Local(Reg),
    Root(Reg),
    Temp(Reg),
}

#[derive(Clone, Copy)]
pub(super) enum Instr {
    Copy(Reg, Operand),
    Input(Reg, u32, u32),
    ReadRowName(Reg, u32),
    Binary(Op, Reg, Operand, Operand),
    Membership(Reg, Operand, Operand),
    Member(Reg, Operand, u32),
    Negate(Reg, Operand),
    Instance(SourceType, Reg, Operand),
    BranchUnlessTrue(Operand, Pc),
    Jump(Pc),
    ShortCircuit(LogicalOp, Reg, Operand, Pc),
    Logical(LogicalOp, Reg, Operand, Operand),
    Call(Reg, Reg, u32),
    Return(Reg, u32),
    Finish(Reg),
    BeginCollection,
    CheckEntry(Reg, u32),
    CheckItem(Reg),
    Context(Reg, Reg, u32),
    List(Reg, Reg, u32),
    Outlined(Outlined),
    FilterNext(Reg, Operand, u32),
}

#[derive(Clone, Copy)]
pub(super) enum Outlined {
    DuplicateKey(u32),
    BeginIndex(Reg, Operand, u32),
    Index(Reg, Operand, u32),
    BeginFilter(Reg, Operand, u32),
    BeginIteration(Reg, Operand, u32),
    IterationNext(Reg, Operand, u32),
}

#[derive(Clone, Copy)]
pub(super) enum Operation {
    Static(&'static str),
    Name(u32),
}

impl Operation {
    pub(super) fn text(self, program: &LinearProgram) -> &str {
        match self {
            Self::Static(text) => text,
            Self::Name(index) => &program.names[index as usize],
        }
    }
}

pub(super) struct Site {
    pub(super) span: Span,
    pub(super) operation: Operation,
}

pub(super) struct Key {
    pub(super) name: Arc<str>,
    pub(super) span: Span,
}

#[derive(Clone, Copy)]
pub(super) enum Target {
    Builtin(Builtin),
    Conversion(Conversion),
    Host(u32),
    Function(u32),
}

pub(super) struct CallSite {
    pub(super) target: Target,
    pub(super) count: u32,
    pub(super) named: Option<NamedArguments>,
}

pub(super) struct Function {
    pub(super) entry: Pc,
    pub(super) formals: u32,
    pub(super) registers: u32,
}

pub(super) struct SelectionSite {
    pub(super) receiver: Span,
    pub(super) selector: Span,
    pub(super) done: Pc,
}

pub(super) enum RowMiss {
    Local(Operand),
    Input(usize),
    Function,
    Missing,
}

pub(super) struct RowNameSite {
    pub(super) name: Arc<str>,
    pub(super) first: Reg,
    pub(super) enclosing: Box<[Reg]>,
    pub(super) miss: RowMiss,
}

pub(super) struct FilterSite {
    pub(super) selection: SelectionSite,
    pub(super) item: Option<(Reg, Span)>,
    pub(super) row: Option<Reg>,
    pub(super) body: Pc,
}

pub(super) struct IterationSite {
    pub(super) kind: IterationKind,
    pub(super) source: Span,
    pub(super) end: Option<(Span, Operand)>,
    pub(super) binding: Reg,
    pub(super) body: Pc,
    pub(super) done: Pc,
}

pub(crate) struct LinearProgram {
    pub(super) code: Vec<Instr>,
    pub(super) sites: Vec<Site>,
    pub(super) constants: Vec<Value>,
    pub(super) names: Vec<Arc<str>>,
    pub(super) keys: Vec<Key>,
    pub(super) contexts: Vec<Range<u32>>,
    pub(super) calls: Vec<CallSite>,
    pub(super) functions: Vec<Function>,
    pub(super) indexes: Vec<SelectionSite>,
    pub(super) row_names: Vec<RowNameSite>,
    pub(super) filters: Vec<FilterSite>,
    pub(super) iterations: Vec<IterationSite>,
    pub(super) registers: u32,
    pub(super) origin: Site,
}

#[derive(Clone, Copy)]
enum Window {
    Root,
    Local,
}

#[derive(Clone, Copy)]
struct Scope {
    first: Reg,
    window: Window,
}

impl Scope {
    fn operand(self, index: Reg) -> Operand {
        let reg = self.first + index;
        match self.window {
            Window::Root => Operand::Root(reg),
            Window::Local => Operand::Local(reg),
        }
    }
}

struct Lower<'a> {
    program: LinearProgram,
    brackets: &'a [Bracket],
    scopes: Vec<Scope>,
    bodies: Vec<(&'a Expr, u32, Reg)>,
    next: Reg,
    registers: u32,
}

fn append<T>(table: &mut Vec<T>, value: T) -> u32 {
    let index = u32::try_from(table.len()).expect("source is bounded");
    table.push(value);
    index
}

impl LinearProgram {
    pub(crate) fn lower(tree: &ParsedTree) -> Self {
        let root = &tree.root;
        let mut lower = Lower {
            program: Self {
                code: Vec::new(),
                sites: Vec::new(),
                constants: Vec::new(),
                names: Vec::new(),
                keys: Vec::new(),
                contexts: Vec::new(),
                calls: Vec::new(),
                functions: Vec::new(),
                indexes: Vec::new(),
                row_names: Vec::new(),
                filters: Vec::new(),
                iterations: Vec::new(),
                registers: 0,
                origin: Site {
                    span: root.span,
                    operation: Operation::Static(""),
                },
            },
            brackets: &tree.brackets,
            scopes: Vec::new(),
            bodies: Vec::new(),
            next: 0,
            registers: 0,
        };
        lower.program.origin.operation = lower.operation(root);
        let result = lower.allocate(1);
        lower.lower_into(root, result);
        lower.emit(root, Instr::Finish(result));
        lower.program.registers = lower.registers;
        for (body, formals, root_first) in std::mem::take(&mut lower.bodies) {
            lower.next = formals;
            lower.registers = formals;
            lower.scopes.push(Scope {
                first: root_first,
                window: Window::Root,
            });
            lower.scopes.push(Scope {
                first: 0,
                window: Window::Local,
            });
            let entry = lower.pc();
            let result = lower.allocate(1);
            lower.lower_into(body, result);
            lower.emit(body, Instr::Return(result, formals));
            lower.scopes.clear();
            lower.program.functions.push(Function {
                entry,
                formals,
                registers: lower.registers,
            });
        }
        lower.program
    }
}

impl<'a> Lower<'a> {
    fn allocate(&mut self, count: u32) -> Reg {
        let first = self.next;
        self.next += count;
        self.registers = self.registers.max(self.next);
        first
    }

    fn pc(&self) -> Pc {
        u32::try_from(self.program.code.len()).expect("source is bounded")
    }

    fn operation(&mut self, expr: &Expr) -> Operation {
        use ExprKind::*;
        Operation::Static(match &expr.kind {
            Call(_, _, name) => {
                return Operation::Name(append(&mut self.program.names, Arc::clone(name)));
            }
            Builtin(builtin, _) => builtin.text(),
            Conversion(conversion, _) => conversion.text(),
            Iteration(kind, ..) => iteration_operation(*kind),
            Function(..) => "function",
            If(..) => "if",
            Negate(_) => "-",
            Binary(op, ..) => op.text(),
            Logical(LogicalOp::And, ..) => "and",
            Logical(LogicalOp::Or, ..) => "or",
            Membership(..) => "in",
            Instance(..) => "instance of",
            List(_) | Filter(..) => "[",
            Context(..) => "{",
            Member(..) => ".",
            Number(_) | Null | Text(_) | Boolean(_) | Local(..) | Host(..) | RowName(_) => {
                "evaluate"
            }
        })
    }

    fn emit(&mut self, expr: &Expr, instr: Instr) -> Pc {
        let operation = self.operation(expr);
        self.emit_at(
            Site {
                span: expr.span,
                operation,
            },
            instr,
        )
    }

    fn emit_at(&mut self, site: Site, instr: Instr) -> Pc {
        self.program.sites.push(site);
        append(&mut self.program.code, instr)
    }

    fn patch(&mut self, pc: Pc, instr: Instr) {
        self.program.code[pc as usize] = instr;
    }

    fn scope(&self, up: usize) -> Scope {
        self.scopes[self.scopes.len() - 1 - up]
    }

    fn constant(&mut self, value: Value) -> Operand {
        Operand::Constant(append(&mut self.program.constants, value))
    }

    fn operand(&mut self, expr: &'a Expr) -> Operand {
        self.lower_expr(expr, &expr.kind, None)
    }

    fn lower_into(&mut self, expr: &'a Expr, dest: Reg) {
        self.lower_expr(expr, &expr.kind, Some(dest));
    }

    fn place_leaf(&mut self, expr: &Expr, destination: Option<Reg>, value: Operand) -> Operand {
        if let Some(dest) = destination {
            self.emit(expr, Instr::Copy(dest, value));
        }
        value
    }

    fn place_constant(
        &mut self,
        expr: &Expr,
        destination: Option<Reg>,
        mark: Reg,
        value: Value,
    ) -> Operand {
        self.next = mark;
        let value = self.constant(value);
        self.place_leaf(expr, destination, value)
    }

    fn lower_expr(
        &mut self,
        expr: &'a Expr,
        kind: &'a ExprKind,
        destination: Option<Reg>,
    ) -> Operand {
        use ExprKind::*;
        let mark = self.next;
        let dest = destination.unwrap_or(mark);
        self.next = self.next.max(dest + 1);
        self.registers = self.registers.max(self.next);

        let instruction = match kind {
            Number(n) => {
                return self.place_constant(expr, destination, mark, Value::Number(n.clone()));
            }
            Null => return self.place_constant(expr, destination, mark, Value::Null),
            Text(text) => {
                return self.place_constant(
                    expr,
                    destination,
                    mark,
                    Value::String(Arc::clone(text)),
                );
            }
            Boolean(value) => {
                return self.place_constant(expr, destination, mark, Value::Boolean(*value));
            }
            Function(..) => {
                return self.place_constant(expr, destination, mark, Value::source_function());
            }
            Local(up, index) => {
                self.next = mark;
                let operand = self.scope(*up).operand(*index as u32);
                return self.place_leaf(expr, destination, operand);
            }
            Host(slot, name) => {
                let name = append(&mut self.program.names, Arc::clone(name));
                Instr::Input(dest, *slot as u32, name)
            }
            RowName(name) => {
                let Some((first, enclosing)) = self.row_registers(name) else {
                    self.next = mark;
                    let definition = name
                        .definition()
                        .expect("an index name has a value definition");
                    return self.lower_expr(expr, &definition.kind, destination);
                };
                let miss = match &name.fallback {
                    NameFallback::Definition(definition) => {
                        if let Host(slot, _) = definition.kind {
                            RowMiss::Input(slot)
                        } else {
                            RowMiss::Local(self.operand(definition))
                        }
                    }
                    NameFallback::Function => RowMiss::Function,
                    NameFallback::Missing => RowMiss::Missing,
                };
                let id = append(
                    &mut self.program.row_names,
                    RowNameSite {
                        name: Arc::clone(&name.name),
                        first,
                        enclosing: enclosing.into_boxed_slice(),
                        miss,
                    },
                );
                Instr::ReadRowName(dest, id)
            }
            Binary(op, left, right) => {
                let left = self.operand(left);
                let right = self.operand(right);
                Instr::Binary(*op, dest, left, right)
            }
            Membership(left, right) => {
                let left = self.operand(left);
                let right = self.operand(right);
                Instr::Membership(dest, left, right)
            }
            Member(base, key) => {
                let base = self.operand(base);
                let key = append(&mut self.program.names, Arc::clone(key));
                Instr::Member(dest, base, key)
            }
            Negate(value) => Instr::Negate(dest, self.operand(value)),
            Instance(value, ty) => Instr::Instance(*ty, dest, self.operand(value)),
            If(condition, yes, no) => {
                let branch_mark = self.next;
                let condition = self.operand(condition);
                let branch = self.emit(expr, Instr::BranchUnlessTrue(condition, 0));
                self.next = branch_mark;
                self.lower_into(yes, dest);
                let jump = self.emit(expr, Instr::Jump(0));
                self.patch(branch, Instr::BranchUnlessTrue(condition, self.pc()));
                self.lower_into(no, dest);
                self.patch(jump, Instr::Jump(self.pc()));
                return self.finish_expr(mark, dest);
            }
            Logical(op, left, right) => {
                let left = self.operand(left);
                let branch = self.emit(expr, Instr::ShortCircuit(*op, dest, left, 0));
                let right = self.operand(right);
                self.emit(expr, Instr::Logical(*op, dest, left, right));
                self.patch(branch, Instr::ShortCircuit(*op, dest, left, self.pc()));
                return self.finish_expr(mark, dest);
            }
            List(children) => {
                let first = self.allocate(children.len() as u32);
                self.emit(expr, Instr::BeginCollection);
                for (index, child) in children.iter().enumerate() {
                    let reg = first + index as u32;
                    self.lower_into(child, reg);
                    self.emit(expr, Instr::CheckItem(reg));
                }
                Instr::List(dest, first, children.len() as u32)
            }
            Context(entries) => {
                let first = self.allocate(entries.len() as u32);
                let start = self.program.keys.len() as u32;
                for entry in entries {
                    self.program.keys.push(Key {
                        name: Arc::clone(&entry.key),
                        span: entry.span,
                    });
                }
                let id = append(
                    &mut self.program.contexts,
                    start..self.program.keys.len() as u32,
                );
                self.emit(expr, Instr::BeginCollection);
                self.scopes.push(Scope {
                    first,
                    window: Window::Local,
                });
                for (index, entry) in entries.iter().enumerate() {
                    let key = start + index as u32;
                    if entry.duplicate {
                        self.emit(expr, Instr::Outlined(Outlined::DuplicateKey(key)));
                    }
                    let reg = first + index as u32;
                    if let Function(formals, body) = &entry.value.kind {
                        self.bodies.push((body, *formals as u32, first));
                    }
                    self.lower_into(&entry.value, reg);
                    self.emit(expr, Instr::CheckEntry(reg, key));
                }
                self.scopes.pop();
                Instr::Context(dest, first, id)
            }
            Builtin(builtin, args) => {
                self.call(expr, dest, Target::Builtin(*builtin), args);
                return self.finish_expr(mark, dest);
            }
            Conversion(conversion, args) => {
                self.call(expr, dest, Target::Conversion(*conversion), args);
                return self.finish_expr(mark, dest);
            }
            Call(callee, args, _) => {
                let target = match callee {
                    CalleeKind::Host(slot) => Target::Host(*slot as u32),
                    CalleeKind::Function(function) => Target::Function(*function as u32),
                };
                self.call(expr, dest, target, args);
                return self.finish_expr(mark, dest);
            }
            Filter(receiver, selector, bracket) => {
                self.lower_selection(expr, receiver, selector, &self.brackets[*bracket], dest);
                return self.finish_expr(mark, dest);
            }
            Iteration(kind, binding, body) => {
                let source = self.operand(&binding.source);
                let end = match &binding.end {
                    Some(end) => {
                        let operand = self.operand(end);
                        Some((end.span, operand))
                    }
                    None => None,
                };
                let reg = self.allocate(1);
                let id = append(
                    &mut self.program.iterations,
                    IterationSite {
                        kind: *kind,
                        source: binding.source.span,
                        end,
                        binding: reg,
                        body: 0,
                        done: 0,
                    },
                );
                self.emit(
                    expr,
                    Instr::Outlined(Outlined::BeginIteration(dest, source, id)),
                );
                self.program.iterations[id as usize].body = self.pc();
                let body = self.lower_in_scope(body, reg);
                self.emit(
                    expr,
                    Instr::Outlined(Outlined::IterationNext(dest, body, id)),
                );
                self.program.iterations[id as usize].done = self.pc();
                return self.finish_expr(mark, dest);
            }
        };
        self.emit(expr, instruction);
        self.finish_expr(mark, dest)
    }

    fn finish_expr(&mut self, mark: Reg, dest: Reg) -> Operand {
        self.next = mark.max(dest + 1);
        Operand::Temp(dest)
    }

    fn row_registers(&self, name: &RowName) -> Option<(Reg, Vec<Reg>)> {
        let bracket = name.next_row(self.brackets, Some(name.bracket))?;
        let first = self.row_register(bracket);
        let mut enclosing = Vec::new();
        let mut parent = bracket.parent;
        while let Some(bracket) = name.next_row(self.brackets, parent) {
            enclosing.push(self.row_register(bracket));
            parent = bracket.parent;
        }
        Some((first, enclosing))
    }

    fn row_register(&self, bracket: &Bracket) -> Reg {
        self.scopes[bracket.depth - 1].first + u32::from(bracket.item.is_some())
    }

    fn lower_selection(
        &mut self,
        expr: &'a Expr,
        receiver: &'a Expr,
        selector: &'a Expr,
        bracket: &Bracket,
        dest: Reg,
    ) {
        let input = self.operand(receiver);
        let selection = SelectionSite {
            receiver: receiver.span,
            selector: selector.span,
            done: 0,
        };
        match bracket.mode {
            FilterMode::Index => {
                let id = append(&mut self.program.indexes, selection);
                self.emit(expr, Instr::Outlined(Outlined::BeginIndex(dest, input, id)));
                let selected = self.lower_in_scope(selector, self.next);
                self.emit(expr, Instr::Outlined(Outlined::Index(dest, selected, id)));
                self.program.indexes[id as usize].done = self.pc();
            }
            FilterMode::Predicate => {
                let first = self.next;
                let mut item = None;
                if let Some(span) = bracket.item {
                    item = Some((self.allocate(1), span));
                }
                let row = if bracket.reads_row {
                    Some(self.allocate(1))
                } else {
                    None
                };
                let id = append(
                    &mut self.program.filters,
                    FilterSite {
                        selection,
                        item,
                        row,
                        body: 0,
                    },
                );
                self.emit(
                    expr,
                    Instr::Outlined(Outlined::BeginFilter(dest, input, id)),
                );
                self.program.filters[id as usize].body = self.pc();
                let selected = self.lower_in_scope(selector, first);
                self.emit(expr, Instr::FilterNext(dest, selected, id));
                self.program.filters[id as usize].selection.done = self.pc();
            }
        }
    }

    fn lower_in_scope(&mut self, expr: &'a Expr, first: Reg) -> Operand {
        self.scopes.push(Scope {
            first,
            window: Window::Local,
        });
        let operand = self.operand(expr);
        self.scopes.pop();
        operand
    }

    fn call(&mut self, expr: &'a Expr, dest: Reg, target: Target, args: &'a Arguments) {
        let count = args.exprs.len() as u32;
        let first = self.allocate(count);
        let id = append(
            &mut self.program.calls,
            CallSite {
                target,
                count,
                named: args.named.as_deref().cloned(),
            },
        );
        for (index, argument) in args.exprs.iter().enumerate() {
            self.lower_into(argument, first + index as u32);
        }
        self.emit(expr, Instr::Call(dest, first, id));
    }
}
