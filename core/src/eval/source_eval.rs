// SPDX-License-Identifier: Apache-2.0
use super::builtin_collection::ListBuilder;
use super::linear::{
    CallSite, FilterSite, Instr, IterationSite, Key, LinearProgram, Operand, Outlined, Pc, Reg,
    RowMiss, RowNameSite, Site, Target,
};
use super::state::{StepBudget, StepRefusal};
use super::*;
use crate::syntax::NamedArguments;
use std::mem::{replace, take};
use std::ops::Range;
use std::panic::{AssertUnwindSafe, catch_unwind};

struct ReturnAddress {
    pc: Pc,
    base: usize,
    destination: Reg,
}

struct Machine {
    registers: Vec<Value>,
    base: usize,
    pc: Pc,
    returns: Vec<ReturnAddress>,
    iterations: Vec<Iteration>,
    filters: Vec<FilterRows>,
    index_receivers: Vec<Collection<Value>>,
    collections: Vec<iteration_output::Size>,
}

impl Machine {
    fn new(program: &LinearProgram, mut registers: Vec<Value>) -> Self {
        registers.resize(program.registers as usize, Value::Null);
        Self {
            registers,
            base: 0,
            pc: 0,
            returns: Vec::new(),
            iterations: Vec::new(),
            filters: Vec::new(),
            index_receivers: Vec::new(),
            collections: Vec::new(),
        }
    }

    fn extend_registers(&mut self, end: usize) {
        if self.registers.len() < end {
            self.registers.resize(end, Value::Null);
        }
    }

    fn place_named(&mut self, first: usize, named: &NamedArguments) {
        let written: Vec<Value> = self.registers[first..first + named.positions.len()]
            .iter_mut()
            .map(|value| replace(value, Value::Null))
            .collect();
        let parameters = first..first + named.parameters;
        self.extend_registers(parameters.end);
        self.registers[parameters].fill(Value::Null);
        for (value, &position) in written.into_iter().zip(&named.positions) {
            self.registers[first + position] = value;
        }
    }

    #[inline(always)]
    fn write(&mut self, reg: Reg, stored: Value) {
        self.registers[self.base + reg as usize] = stored;
    }

    #[inline]
    fn read(&mut self, program: &LinearProgram, operand: Operand) -> Value {
        match operand {
            Operand::Constant(index) => program.constants[index as usize].clone(),
            Operand::Root(reg) => self.registers[reg as usize].clone(),
            Operand::Local(reg) => self.registers[self.base + reg as usize].clone(),
            Operand::Temp(reg) => self.take_temp(reg),
        }
    }

    #[inline]
    fn borrow_operand<'a>(&'a self, program: &'a LinearProgram, operand: Operand) -> &'a Value {
        match operand {
            Operand::Constant(index) => &program.constants[index as usize],
            Operand::Root(reg) => &self.registers[reg as usize],
            Operand::Local(reg) | Operand::Temp(reg) => &self.registers[self.base + reg as usize],
        }
    }

    #[inline]
    fn clear_temp(&mut self, operand: Operand) {
        if let Operand::Temp(reg) = operand {
            self.registers[self.base + reg as usize] = Value::Null;
        }
    }

    #[inline]
    fn read_truth(&mut self, program: &LinearProgram, operand: Operand) -> Truth {
        match operand {
            Operand::Temp(reg) => {
                let slot = &mut self.registers[self.base + reg as usize];
                let answer = truth(slot);
                *slot = Value::Null;
                answer
            }
            _ => truth(self.borrow_operand(program, operand)),
        }
    }

    #[inline]
    fn take_temp(&mut self, reg: Reg) -> Value {
        replace(&mut self.registers[self.base + reg as usize], Value::Null)
    }

    #[inline]
    fn take_context(
        &mut self,
        state: &mut Evaluation<'_>,
        span: Span,
        keys: &[Key],
        first: Reg,
        range: Range<u32>,
    ) -> EvaluationResult<Value> {
        let mut values = Vec::with_capacity(range.len());
        for (offset, key) in range.enumerate() {
            values.push(Entry {
                name: Arc::clone(&keys[key as usize].name),
                value: self.take_temp(first + offset as u32),
            });
        }
        let layout = self
            .collections
            .pop()
            .expect("open context")
            .collection_layout();
        state.context_value(span, "{", values, layout)
    }

    #[inline]
    fn take_list(
        &mut self,
        state: &mut Evaluation<'_>,
        span: Span,
        first: Reg,
        count: Reg,
    ) -> EvaluationResult<Value> {
        let mut values = Vec::with_capacity(count as usize);
        for reg in first..first + count {
            values.push(self.take_temp(reg));
        }
        let layout = self
            .collections
            .pop()
            .expect("open list")
            .collection_layout();
        state.list_from(span, "[", values.len(), || (values, layout))
    }
}

enum Progress {
    Continue,
    Finish(Reg),
}

/// `registers` is empty before and after the call and keeps its capacity.
pub(super) fn evaluate(
    state: &mut Evaluation<'_>,
    program: &LinearProgram,
    registers: &mut Vec<Value>,
    steps: usize,
) -> EvaluationResult<Value> {
    let mut machine = Machine::new(program, take(registers));
    let result = run(state, program, &mut machine, StepBudget::new(steps));
    machine.registers.clear();
    *registers = machine.registers;
    result
}

#[inline(always)]
fn run(
    state: &mut Evaluation<'_>,
    program: &LinearProgram,
    machine: &mut Machine,
    mut budget: StepBudget,
) -> EvaluationResult<Value> {
    loop {
        if let Progress::Finish(result) = step(state, program, machine, &mut budget)? {
            return Ok(machine.take_temp(result));
        }
    }
}

#[inline(always)]
fn step(
    state: &mut Evaluation<'_>,
    program: &LinearProgram,
    machine: &mut Machine,
    budget: &mut StepBudget,
) -> EvaluationResult<Progress> {
    let index = machine.pc as usize;
    let instruction = program.code[index];
    let site = &program.sites[index];
    match instruction {
        Instr::Jump(_) | Instr::Outlined(Outlined::DuplicateKey(_)) | Instr::Finish(_) => {}
        _ => {
            if let Err(refusal) = budget.spend_step(state.context) {
                return Err(step_refusal(refusal, site, program));
            }
        }
    }
    machine.pc += 1;
    match instruction {
        Instr::Copy(dest, operand) => {
            let value = machine.read(program, operand);
            machine.write(dest, value);
        }
        Instr::Input(dest, slot, name) => {
            let value = eval_host(
                state,
                site.span,
                slot as usize,
                &program.names[name as usize],
            )?;
            machine.write(dest, value);
        }
        Instr::ReadRowName(dest, id) => {
            let value = read_row_name(
                state,
                program,
                machine,
                site.span,
                &program.row_names[id as usize],
            )?;
            machine.write(dest, value);
        }
        Instr::Binary(op, dest, left, right) => {
            let left = machine.read(program, left);
            let right = machine.read(program, right);
            let value = operate_binary(state, site.span, op, left, right)?;
            machine.write(dest, value);
        }
        Instr::Membership(dest, left, right) => {
            let left = machine.read(program, left);
            let right = machine.read(program, right);
            let value = finish_membership(state, site.span, left, right)?;
            machine.write(dest, value);
        }
        Instr::Member(dest, receiver, key) => {
            let value = project_member(
                state,
                site.span,
                machine.borrow_operand(program, receiver),
                &program.names[key as usize],
            );
            machine.clear_temp(receiver);
            machine.write(dest, value?);
        }
        Instr::Negate(dest, operand) => {
            let operand = machine.read(program, operand);
            machine.write(
                dest,
                finish_negate(&mut state.wide_slots, site.span, operand)?,
            );
        }
        Instr::Instance(ty, dest, operand) => {
            let operand = machine.read(program, operand);
            machine.write(dest, finish_instance(operand, ty));
        }
        Instr::BranchUnlessTrue(operand, target) => {
            if machine.read_truth(program, operand) != Truth::True {
                machine.pc = target;
            }
        }
        Instr::Jump(target) => machine.pc = target,
        Instr::ShortCircuit(op, dest, left, target) => {
            let value = truth(machine.borrow_operand(program, left));
            if let Some(value) = op.short_circuit(value) {
                machine.clear_temp(left);
                machine.write(dest, truth_value(value));
                machine.pc = target;
            }
        }
        Instr::Logical(op, dest, left, right) => {
            let left = machine.read_truth(program, left);
            let right = machine.read_truth(program, right);
            machine.write(dest, truth_value(op.combine(left, right)));
        }
        Instr::Call(dest, first, id) => {
            call(
                state,
                program,
                machine,
                site,
                dest,
                first,
                &program.calls[id as usize],
            )?;
        }
        Instr::Return(result, formals) => {
            let result = machine.read(program, Operand::Temp(result));
            machine.registers[machine.base..machine.base + formals as usize].fill(Value::Null);
            let address = machine.returns.pop().expect("function return has a caller");
            machine.pc = address.pc;
            machine.base = address.base;
            machine.write(address.destination, result);
        }
        Instr::Finish(result) => return Ok(Progress::Finish(result)),
        Instr::BeginCollection => machine.collections.push(iteration_output::Size::new()),
        Instr::CheckEntry(reg, key) => {
            let entry = &machine.registers[machine.base + reg as usize];
            let Some(size) = machine.collections.last_mut() else {
                panic!("open context");
            };
            if size
                .push_entry(&program.keys[key as usize].name, entry)
                .is_err()
            {
                return Err(collection_depth_limit(site.span, "{"));
            }
        }
        Instr::CheckItem(reg) => {
            let item = &machine.registers[machine.base + reg as usize];
            let Some(size) = machine.collections.last_mut() else {
                panic!("open list");
            };
            if size.check_value(item).is_err() {
                return Err(collection_depth_limit(site.span, "["));
            }
        }
        Instr::Context(dest, first, id) => {
            let value = machine.take_context(
                state,
                site.span,
                &program.keys,
                first,
                program.contexts[id as usize].clone(),
            )?;
            machine.write(dest, value);
        }
        Instr::List(dest, first, count) => {
            let value = machine.take_list(state, site.span, first, count)?;
            machine.write(dest, value);
        }
        Instr::FilterNext(dest, operand, id) => {
            let filter = &program.filters[id as usize];
            let operation = site.operation.text(program);
            let kept = filter_item_kept(
                machine.borrow_operand(program, operand),
                filter.selection.selector,
                operation,
            )?;
            machine.clear_temp(operand);
            filter_next(state, machine, filter, operation, dest, kept)?;
        }
        Instr::Outlined(instruction) => {
            step_outlined(state, program, machine, site, instruction)?;
        }
    }
    Ok(Progress::Continue)
}

#[cold]
#[inline(never)]
fn step_refusal(refusal: StepRefusal, site: &Site, program: &LinearProgram) -> EvaluationFailure {
    match refusal {
        StepRefusal::Cancelled => RuntimeFailure::Cancelled.into(),
        StepRefusal::Limit => Diagnostic::new(
            site.span,
            "RESOURCE_LIMIT",
            "evaluated expression limit exceeded",
        )
        .at_operation(site.operation.text(program))
        .into(),
    }
}

#[inline(never)]
fn step_outlined(
    state: &mut Evaluation<'_>,
    program: &LinearProgram,
    machine: &mut Machine,
    site: &Site,
    instruction: Outlined,
) -> EvaluationResult<()> {
    match instruction {
        Outlined::DuplicateKey(key) => {
            let key = &program.keys[key as usize];
            return Err(semantic_stop(
                Diagnostic::new(
                    key.span,
                    "DUPLICATE_KEY",
                    "a context key was defined more than once",
                )
                .at_operation(&key.name),
            ));
        }
        Outlined::BeginIndex(dest, receiver, id) => {
            let index = &program.indexes[id as usize];
            let receiver = machine.read(program, receiver);
            if let Some(items) =
                filter_receiver(index.receiver, site.operation.text(program), receiver)?
            {
                machine.index_receivers.push(items);
            } else {
                machine.write(dest, Value::Null);
                machine.pc = index.done;
            }
        }
        Outlined::Index(dest, operand, id) => {
            let index = &program.indexes[id as usize];
            let items = machine.index_receivers.pop().expect("open list index");
            let operand = machine.read(program, operand);
            let value = finish_filter_index(
                index.selector,
                site.operation.text(program),
                &items,
                operand,
            )?;
            machine.write(dest, value);
        }
        Outlined::BeginFilter(dest, receiver, id) => {
            let receiver = machine.read(program, receiver);
            begin_filter(
                state,
                machine,
                &program.filters[id as usize],
                site.operation.text(program),
                dest,
                receiver,
            )?;
        }
        Outlined::BeginIteration(dest, operand, id) => {
            let operation = site.operation.text(program);
            let span = site.span;
            let site = &program.iterations[id as usize];
            let source = machine.read(program, operand);
            let iteration = match site.end {
                Some((span, end)) => {
                    let end = machine.read(program, end);
                    open_iteration(site, operation, source, Some((span, end)))?
                }
                None => open_iteration(site, operation, source, None)?,
            };
            let Some(mut iteration) = iteration else {
                machine.write(dest, Value::Null);
                machine.pc = site.done;
                return Ok(());
            };
            if let Some(item) = iteration.next() {
                machine.write(site.binding, item);
                machine.iterations.push(iteration);
            } else {
                machine.write(dest, iteration.finish(state, span)?);
                machine.pc = site.done;
            }
        }
        Outlined::IterationNext(dest, operand, id) => {
            let body_result = machine.read(program, operand);
            let span = site.span;
            let site = &program.iterations[id as usize];
            let Some(iteration) = machine.iterations.last_mut() else {
                panic!("open iteration");
            };
            if !iteration.record(state, span, body_result)?
                && let Some(item) = iteration.next()
            {
                machine.write(site.binding, item);
                machine.pc = site.body;
            } else {
                let iteration = machine.iterations.pop().expect("open iteration");
                machine.write(site.binding, Value::Null);
                machine.write(dest, iteration.finish(state, span)?);
            }
        }
    }
    Ok(())
}

fn call(
    state: &mut Evaluation<'_>,
    program: &LinearProgram,
    machine: &mut Machine,
    site: &Site,
    dest: Reg,
    first: Reg,
    call: &CallSite,
) -> EvaluationResult<()> {
    let span = site.span;
    let operation = site.operation.text(program);
    let first = machine.base + first as usize;
    let count = match &call.named {
        Some(named) => {
            account_data(state, span, operation, data_units(named.parameters, 0))?;
            machine.place_named(first, named);
            named.parameters
        }
        None => call.count as usize,
    };
    let args = first..first + count;
    let values = &machine.registers[args.clone()];
    let value = match call.target {
        Target::Builtin(builtin) => {
            let kinds = argument_kinds(values);
            eval_builtin_values(
                state,
                span,
                builtin,
                operation,
                BuiltinArguments {
                    values,
                    kinds,
                    form: call.named.as_ref().map(|named| named.form),
                },
            )?
        }
        Target::Conversion(conversion) => finish_conversion(state, conversion, values, span)?,
        Target::Host(slot) => invoke_host(state, slot as usize, values, span, operation)?,
        Target::Function(function) => {
            let function = &program.functions[function as usize];
            check_arity(span, operation, function.formals as usize, values.len())?;
            machine.returns.push(ReturnAddress {
                pc: machine.pc,
                base: machine.base,
                destination: dest,
            });
            machine.extend_registers(first + function.registers as usize);
            machine.base = first;
            machine.pc = function.entry;
            return Ok(());
        }
    };
    machine.registers[args].fill(Value::Null);
    machine.write(dest, value);
    Ok(())
}

fn argument_kinds(values: &[Value]) -> crate::value::Kinds {
    let mut kinds = crate::value::Kinds::EMPTY;
    for argument in values {
        kinds = kinds.union(crate::value::Kinds::of(argument.kind()));
    }
    kinds
}

fn check_arity(span: Span, name: &str, expected: usize, actual: usize) -> EvaluationResult<()> {
    if expected != actual {
        return Err(arity_error(span, name));
    }
    Ok(())
}

/// Dropping a payload runs host code, which can panic again.
fn discard_panic(payload: Box<dyn std::any::Any + Send>) {
    if let Err(next) = catch_unwind(AssertUnwindSafe(|| drop(payload))) {
        std::mem::forget(next);
    }
}

fn invoke_host(
    state: &mut Evaluation<'_>,
    slot: usize,
    args: &[Value],
    span: Span,
    operation: &str,
) -> EvaluationResult<Value> {
    check_arity(
        span,
        operation,
        state.callbacks[slot].parameters.len(),
        args.len(),
    )?;
    if state.context.is_cancelled() {
        return Err(RuntimeFailure::Cancelled.into());
    }
    for value in args {
        publication::validate(value, span, operation)?;
    }
    let callback = &state.callbacks[slot].callback;
    let report = catch_unwind(AssertUnwindSafe(|| callback(state.context, args)))
        .map_err(|payload| {
            discard_panic(payload);
            EvaluationFailure::Runtime(RuntimeFailure::HostPanic)
        })?
        .map_err(|e| EvaluationFailure::Runtime(RuntimeFailure::HostError(e)))?;

    if state.context.is_cancelled() {
        return Err(RuntimeFailure::Cancelled.into());
    }
    let (warnings, result) = match report {
        HostCallReport::Success { value, warnings } => {
            let layout = value.layout();
            if layout.contains_function {
                return Err(EvaluationFailure::Runtime(
                    RuntimeFailure::HostInvalidValue(crate::BindingError::InvalidValue),
                ));
            }
            (warnings, Ok(value))
        }
        HostCallReport::Failure { warnings, error } => (warnings, Err(error)),
    };
    let diagnostic = |HostIssue {
                          code,
                          message,
                          cause,
                      }| {
        if code.is_empty() {
            return Err(EvaluationFailure::Runtime(
                RuntimeFailure::InvalidHostReport("invalid diagnostic"),
            ));
        }
        Ok(Diagnostic {
            span,
            code: code.into(),
            operation: operation.into(),
            message: message.into_boxed_str(),
            source_id: None,
            cause: cause.into(),
        })
    };
    let mut reads = RowReads::default();
    for warning in warnings {
        let bytes = operation
            .len()
            .saturating_add(warning.code.len())
            .saturating_add(warning.message.len())
            .saturating_add(warning.cause.len());
        reads.visit(state, span, operation, 1, bytes as u128)?;
        let warning = diagnostic(warning)?;
        state.spend_memory(
            span,
            operation,
            size_of::<Diagnostic>().saturating_add(bytes),
        )?;
        state.warnings.push(warning);
    }
    match result {
        Ok(value) => Ok(value),
        Err(error) => Err(semantic_stop(diagnostic(error)?)),
    }
}

fn filter_receiver(
    span: Span,
    operation: &str,
    value: Value,
) -> EvaluationResult<Option<Collection<Value>>> {
    match value {
        Value::List(items) => Ok(Some(items)),
        Value::Null => Ok(None),
        _ => Err(subset_stop(
            span,
            operation,
            "filtering requires a list receiver",
        )),
    }
}

struct FilterRows {
    source: Collection<Value>,
    index: usize,
    kept: Vec<Value>,
    layout: crate::value::ValueLayout,
}

impl FilterRows {
    fn new(source: Collection<Value>) -> Self {
        Self {
            source,
            index: 0,
            kept: Vec::new(),
            layout: crate::value::ValueLayout::empty(),
        }
    }

    fn get(&self, index: usize) -> Option<&Value> {
        self.source.as_slice().get(index)
    }

    fn retain(&mut self, index: usize) {
        let item = &self.source.as_slice()[index];
        self.layout.push(item.layout(), item.kind(), None);
        self.kept.push(item.clone());
    }

    fn finish(self, state: &mut Evaluation<'_>, span: Span, name: &str) -> EvaluationResult<Value> {
        state.list_from(span, name, self.kept.len(), || (self.kept, self.layout))
    }
}

#[inline]
fn read_row_name(
    state: &mut Evaluation<'_>,
    program: &LinearProgram,
    machine: &mut Machine,
    span: Span,
    site: &RowNameSite,
) -> EvaluationResult<Value> {
    let name = &site.name;
    let mut nullable = false;
    let mut reg = site.first;
    let mut enclosing = site.enclosing.as_ref();
    loop {
        match &machine.registers[machine.base + reg as usize] {
            Value::Context(context) => {
                if let Some(value) =
                    lookup_context(state, span, "evaluate", context.as_slice(), name)?
                {
                    return Ok(value.clone());
                }
                nullable = true;
            }
            Value::Null => nullable = true,
            _ => {}
        }
        let Some((&next, rest)) = enclosing.split_first() else {
            break;
        };
        reg = next;
        enclosing = rest;
    }
    match site.miss {
        RowMiss::Local(operand) => Ok(machine.read(program, operand)),
        RowMiss::Input(slot) => eval_host(state, span, slot, name),
        RowMiss::Function => Err(subset_stop(
            span,
            name,
            "a function name cannot be used as a value, and no row has a field with this name",
        )),
        RowMiss::Missing if nullable => Ok(Value::Null),
        RowMiss::Missing => Err(type_error(
            span,
            name,
            "a row name requires a context or null row",
        )),
    }
}

#[inline]
fn bind_filter_row(
    state: &mut Evaluation<'_>,
    registers: &mut [Value],
    site: &FilterSite,
    row: &Value,
) -> EvaluationResult<()> {
    if let Some((reg, span)) = site.item {
        let item = match row {
            Value::Context(context) => {
                lookup_context(state, span, "evaluate", context.as_slice(), "item")?.unwrap_or(row)
            }
            _ => row,
        };
        registers[reg as usize] = item.clone();
    }
    if let Some(reg) = site.row {
        registers[reg as usize] = row.clone();
    }
    Ok(())
}

fn begin_filter(
    state: &mut Evaluation<'_>,
    machine: &mut Machine,
    site: &FilterSite,
    operation: &str,
    dest: Reg,
    receiver: Value,
) -> EvaluationResult<()> {
    let Some(items) = filter_receiver(site.selection.receiver, operation, receiver)? else {
        machine.write(dest, Value::Null);
        machine.pc = site.selection.done;
        return Ok(());
    };
    let rows = FilterRows::new(items);
    if let Some(row) = rows.get(0) {
        bind_filter_row(state, &mut machine.registers[machine.base..], site, row)?;
        machine.filters.push(rows);
    } else {
        machine.write(
            dest,
            rows.finish(state, site.selection.receiver, operation)?,
        );
        machine.pc = site.selection.done;
    }
    Ok(())
}

fn filter_next(
    state: &mut Evaluation<'_>,
    machine: &mut Machine,
    site: &FilterSite,
    operation: &str,
    dest: Reg,
    kept: bool,
) -> EvaluationResult<()> {
    let Some(rows) = machine.filters.last_mut() else {
        panic!("open predicate filter");
    };
    if kept {
        rows.retain(rows.index);
    }
    rows.index += 1;
    if let Some(row) = rows.get(rows.index) {
        bind_filter_row(state, &mut machine.registers[machine.base..], site, row)?;
        machine.pc = site.body;
    } else {
        let rows = machine.filters.pop().expect("open predicate filter");
        if let Some((reg, _)) = site.item {
            machine.write(reg, Value::Null);
        }
        if let Some(reg) = site.row {
            machine.write(reg, Value::Null);
        }
        machine.write(
            dest,
            rows.finish(state, site.selection.receiver, operation)?,
        );
    }
    Ok(())
}

pub(super) fn filter_item_kept(
    value: &Value,
    span: Span,
    operation: &str,
) -> EvaluationResult<bool> {
    match value {
        Value::Boolean(keep) => Ok(*keep),
        Value::Null => Ok(false),
        _ => Err(subset_stop(
            span,
            operation,
            "a condition accepts only boolean and null values",
        )),
    }
}

pub(super) fn finish_filter_index(
    span: Span,
    operation: &str,
    items: &Collection<Value>,
    value: Value,
) -> EvaluationResult<Value> {
    let reject = || subset_stop(span, operation, "a list index needs an exact integer");
    let Value::Number(index) = value else {
        return Err(reject());
    };
    use feelite_decnum::fixed_index::{FixedI64, fixed_i64};
    let offset = match fixed_i64(index.exact_operand_ref()) {
        FixedI64::Integer(i) if i > 0 => usize::try_from(i - 1).ok(),
        FixedI64::Integer(i) if i < 0 => usize::try_from(i.unsigned_abs())
            .ok()
            .and_then(|distance| items.as_slice().len().checked_sub(distance)),
        FixedI64::Integer(_) | FixedI64::Range => None,
        FixedI64::Fractional => return Err(reject()),
    };
    Ok(offset
        .and_then(|i| items.as_slice().get(i))
        .map_or(Value::Null, Clone::clone))
}

struct Iteration {
    cursor: Cursor,
    result: IterationResult,
}

enum IterationResult {
    List(ListBuilder),
    Predicate((Quantifier, Truth)),
}

fn endpoint_number(span: Span, operation: &str, value: Value) -> EvaluationResult<Option<Number>> {
    match value {
        Value::Number(number) => Ok(Some(number)),
        Value::Null => Ok(None),
        _ => Err(type_error(
            span,
            operation,
            "an iteration endpoint must be a number",
        )),
    }
}

fn open_iteration(
    site: &IterationSite,
    operation: &str,
    source: Value,
    end: Option<(Span, Value)>,
) -> EvaluationResult<Option<Iteration>> {
    let cursor = match end {
        Some((end_span, end)) => {
            let source = endpoint_number(site.source, operation, source)?;
            let end = endpoint_number(end_span, operation, end)?;
            let source = source
                .map(|number| iteration_endpoint(site.source, operation, number))
                .transpose()?;
            let end = end
                .map(|number| iteration_endpoint(end_span, operation, number))
                .transpose()?;
            let (Some(source), Some(end)) = (source, end) else {
                return Ok(None);
            };
            if source > end {
                return Err(subset_stop(
                    end_span,
                    operation,
                    "an iteration interval must be ascending",
                ));
            }
            Cursor::inclusive(source, end)
        }
        None => match source {
            Value::List(items) => Cursor::list(items),
            Value::Null => return Ok(None),
            _ => {
                return Err(subset_stop(
                    site.source,
                    operation,
                    "iteration source must be a list",
                ));
            }
        },
    };
    let result = match site.kind {
        IterationKind::Some => {
            IterationResult::Predicate((Quantifier::Some, Quantifier::Some.identity()))
        }
        IterationKind::Every => {
            IterationResult::Predicate((Quantifier::Every, Quantifier::Every.identity()))
        }
        IterationKind::For => IterationResult::List(ListBuilder::new()),
    };
    Ok(Some(Iteration { cursor, result }))
}

fn record_predicate((quantifier, previous): &mut (Quantifier, Truth), value: &Value) -> bool {
    let (combined, done) = quantifier.combine(*previous, truth(value));
    *previous = combined;
    done
}

impl Iteration {
    fn next(&mut self) -> Option<Value> {
        match &mut self.cursor {
            Cursor::List(cursor) => cursor.next().cloned(),
            Cursor::Inclusive { next, upper } if *next <= *upper => {
                let current = *next;
                *next += 1;
                Some(Value::Number(Number::from_i64(current)))
            }
            Cursor::Inclusive { .. } => None,
        }
    }

    fn record(
        &mut self,
        state: &mut Evaluation<'_>,
        span: Span,
        value: Value,
    ) -> EvaluationResult<bool> {
        match &mut self.result {
            IterationResult::Predicate(predicate) => Ok(record_predicate(predicate, &value)),
            IterationResult::List(output) => {
                output.push(state, span, "for", value)?;
                Ok(false)
            }
        }
    }

    fn finish(self, state: &mut Evaluation<'_>, span: Span) -> EvaluationResult<Value> {
        match self.result {
            IterationResult::List(output) => output.finish(state, span, "for"),
            IterationResult::Predicate((_, result)) => Ok(truth_value(result)),
        }
    }
}

#[cfg(test)]
mod filter_rows_tests {
    use crate::{EvaluationOutcome, Value, compile};

    #[test]
    fn retained_and_temporary_lists_follow_the_same_iteration_rules() {
        for (temporary, retained, expected) in [
            (
                "[0,4,0,2][item > 0]",
                "{xs:[0,4,0,2],r:xs[item > 0]}.r",
                b"[4,2]".as_slice(),
            ),
            (
                "for x in [0,4,0,2] return x+1",
                "{xs:[0,4,0,2],r:for x in xs return x+1}.r",
                b"[1,5,1,3]",
            ),
            (
                "some x in [0,4,0,2] satisfies x > 3",
                "{xs:[0,4,0,2],r:some x in xs satisfies x > 3}.r",
                b"true",
            ),
        ] {
            for source in [temporary, retained] {
                let value = compile(source).unwrap().evaluate_value().unwrap();
                assert_eq!(value.to_json(usize::MAX).unwrap(), expected);
            }
        }
    }

    #[test]
    fn inclusive_ranges_preserve_values_with_padded_endpoints() {
        let env = crate::Environment::new(["lo", "hi"]).unwrap();
        let program = env.compile("for x in lo..hi return x").unwrap();
        for (upper, expected) in [(1, b"[1]".as_slice()), (2, b"[1,2]")] {
            let check = |padding: &str| {
                let number = |n| Value::new_number(&format!("{n}{padding}")).unwrap();
                let input = env
                    .prepare_input([("lo", number(1)), ("hi", number(upper))])
                    .unwrap();
                let outcome = program.evaluate_prepared(&input).unwrap();
                let EvaluationOutcome::Value(out) = outcome else {
                    panic!("{outcome:?}")
                };
                assert_eq!(out.to_json(usize::MAX).unwrap(), expected);
            };
            check("");
            check(&format!(".{}", "0".repeat(37)));
        }
    }

    #[test]
    fn count_observes_the_completed_iteration() {
        let value = compile("count(for x in 1..17 return true)")
            .unwrap()
            .evaluate_value()
            .unwrap();
        assert_eq!(value.to_json(usize::MAX).unwrap(), b"17");
    }
}

#[cfg(test)]
mod scalar_list_tests {
    use crate::{EvaluationOutcome, RuntimeFailure, Value, compile};

    fn run(source: &str) -> Result<EvaluationOutcome, RuntimeFailure> {
        compile(source).unwrap().evaluate()
    }

    // evaluate and validate the list-producing argument before
    // count consumes its result.
    #[test]
    fn count_uses_the_value_of_each_list_argument() {
        for (source, expected) in [
            ("count([])", &b"0"[..]),
            ("count([1])", &b"1"[..]),
            // A negative value counts as one list member.
            ("count([-15])", &b"1"[..]),
            ("count([null,true])", &b"2"[..]),
            ("count([1,2,3,4])", &b"4"[..]),
        ] {
            let Ok(EvaluationOutcome::Value(value @ Value::Number(_))) = run(source) else {
                panic!("{source}: expected numeric result");
            };
            assert_eq!(value.to_json(usize::MAX).unwrap(), expected, "{source}");
        }
    }

    #[test]
    fn scalar_list_equality_uses_both_operand_values_and_preserves_errors() {
        for (source, expected) in [
            ("[1,2] = [1,2]", true),
            ("[1,2] != [1,3]", true),
            ("[1,2] = [2,1]", false),
            ("[1,2] = [1]", false),
            ("[null,true] = [null,true]", true),
            ("[1,2,3,4] = [1,2,3,5]", false),
        ] {
            assert!(
                matches!(run(source), Ok(EvaluationOutcome::Value(Value::Boolean(b))) if b == expected),
                "{source}"
            );
        }

        // Unequal immediate lengths do not justify skipping the right
        // operand. Its division fails before the lists can be compared.
        assert!(matches!(
            run("[1] = [2, 1 / 0]"),
            Ok(EvaluationOutcome::NullWithError(d)) if d.code == "DIVISION_BY_ZERO" && d.operation.as_ref() == "/"
        ));
    }
}

#[cfg(test)]
mod context_shape_tests {

    fn number(source: &str, expected: &[u8]) {
        let value = crate::compile(source).unwrap().evaluate_value().unwrap();
        assert_eq!(value.to_json(usize::MAX).unwrap(), expected);
    }

    #[test]
    fn context_members_preserve_nested_and_lexical_values() {
        number("{a:-18,f:function(x) x+a,r:f(2)}.r", b"-16");
        number("{a:1,b:{x:4}.x,c:a+b}.c + {d:6}.d", b"11");
    }
}

#[cfg(any(test, all(kani, extended_numeric_checks)))]
mod numeric_comparison_fixture {
    use super::*;
    use crate::eval::linear::Operation;

    pub(super) const COMPARISONS: [(&str, Op); 6] = [
        ("x < y", Op::Lt),
        ("x <= y", Op::Le),
        ("x > y", Op::Gt),
        ("x >= y", Op::Ge),
        ("x = y", Op::Eq),
        ("x != y", Op::Ne),
    ];

    pub(super) fn comparison_program(op: Op, source: &str) -> LinearProgram {
        let site = |start, end, operation| Site {
            span: Span {
                start,
                end,
                line: 1,
                column: start + 1,
            },
            operation: Operation::Static(operation),
        };
        let len = source.len();
        LinearProgram {
            code: vec![
                Instr::Input(1, 0, 0),
                Instr::Input(2, 1, 1),
                Instr::Binary(op, 0, Operand::Temp(1), Operand::Temp(2)),
                Instr::Finish(0),
            ],
            sites: vec![
                site(0, 1, "evaluate"),
                site(len - 1, len, "evaluate"),
                site(0, len, op.text()),
                site(0, len, op.text()),
            ],
            names: vec![Arc::from("x"), Arc::from("y")],
            registers: 3,
            origin: site(0, len, op.text()),
            constants: Vec::new(),
            keys: Vec::new(),
            contexts: Vec::new(),
            calls: Vec::new(),
            functions: Vec::new(),
            indexes: Vec::new(),
            row_names: Vec::new(),
            filters: Vec::new(),
            iterations: Vec::new(),
        }
    }

    #[cfg(test)]
    #[test]
    fn comparison_fixture_matches_lowering() {
        use crate::syntax::{CompileTokens, parse_declared};

        let declarations = [Arc::from("x"), Arc::from("y")];
        let shapes = [crate::Shape::any(), crate::Shape::any()];
        for (source, op) in COMPARISONS {
            let tokens = CompileTokens::scan(source).unwrap();
            let tree = parse_declared(source, tokens, &declarations, &shapes, &[]).unwrap();
            let lowered = LinearProgram::lower(&tree);
            let fixture = comparison_program(op, source);
            for program in [&lowered, &fixture] {
                assert!(matches!(
                    program.code.as_slice(),
                    [
                        Instr::Input(1, 0, 0),
                        Instr::Input(2, 1, 1),
                        Instr::Binary(actual, 0, Operand::Temp(1), Operand::Temp(2)),
                        Instr::Finish(0),
                    ] if *actual == op
                ));
            }
            assert_eq!(lowered.registers, fixture.registers);
            assert_eq!(lowered.names, fixture.names);
            assert_eq!(lowered.sites.len(), fixture.sites.len());
            for (actual, expected) in lowered
                .sites
                .iter()
                .zip(&fixture.sites)
                .chain([(&lowered.origin, &fixture.origin)])
            {
                assert_eq!(actual.span, expected.span);
                assert_eq!(
                    actual.operation.text(&lowered),
                    expected.operation.text(&fixture)
                );
            }
        }
    }
}

#[cfg(all(kani, extended_numeric_checks))]
mod numeric_comparison_step_kani {
    use super::numeric_comparison_fixture::{COMPARISONS, comparison_program};
    use super::*;
    use crate::eval::number_comparison_kani::{
        NarrowParts, Parts, comparison_word_count, operand_parts, parts, record, ref_parts, same,
        signed_zero_with_exponent, widen_parts,
    };
    use core::mem::ManuallyDrop;
    use core::sync::atomic::{AtomicBool, AtomicI8, Ordering::Relaxed};
    use feelite_decnum::{DecimalScale, fixed_exact::ExactDecimalRef};

    static ORDER: AtomicI8 = AtomicI8::new(0);
    static ORDER_CALLED: AtomicBool = AtomicBool::new(false);

    fn comparison_machine(pc: Pc, left: Value, right: Value) -> ManuallyDrop<Machine> {
        ManuallyDrop::new(Machine {
            registers: vec![Value::Null, left, right],
            base: 0,
            pc,
            returns: Vec::new(),
            iterations: Vec::new(),
            filters: Vec::new(),
            index_receivers: Vec::new(),
            collections: Vec::new(),
        })
    }

    fn call_unreachable(
        _: &mut Evaluation<'_>,
        _: &LinearProgram,
        _: &mut Machine,
        _: &Site,
        _: Reg,
        _: Reg,
        _: &CallSite,
    ) -> EvaluationResult<()> {
        panic!("a comparison instruction does not invoke a function")
    }

    fn arithmetic_unreachable(
        _: &mut WideSlots,
        _: Span,
        _: Arithmetic,
        _: &Number,
        _: &Number,
    ) -> EvaluationResult<Number> {
        panic!("a comparison does not perform numeric arithmetic")
    }

    fn power_unreachable(
        _: &mut WideSlots,
        _: Span,
        _: Option<&Number>,
        _: Option<&Number>,
        _: DecimalScale,
    ) -> EvaluationResult<numeric::PowerRequest> {
        panic!("a comparison does not perform exponentiation")
    }

    macro_rules! unreachable_operation {
        ($stub:ident($($arg:ty),* $(,)?) -> $result:ty) => {
            fn $stub($(_: $arg),*) -> EvaluationResult<$result> {
                panic!(concat!(stringify!($stub), " reached in a comparison step"))
            }
        };
    }

    unreachable_operation!(
        membership_unreachable(&mut Evaluation<'_>, Span, Value, Value) -> Value
    );
    unreachable_operation!(member_unreachable(&mut Evaluation<'_>, Span, &Value, &str) -> Value);
    unreachable_operation!(host_unreachable(&Evaluation<'_>, Span, usize, &str) -> Value);
    unreachable_operation!(index_unreachable(Span, &str, &Collection<Value>, Value) -> Value);
    unreachable_operation!(
        filter_begin_unreachable(
            &mut Evaluation<'_>,
            &mut Machine,
            &FilterSite,
            &str,
            Reg,
            Value,
        ) -> ()
    );
    unreachable_operation!(
        filter_next_unreachable(
            &mut Evaluation<'_>,
            &mut Machine,
            &FilterSite,
            &str,
            Reg,
            bool,
        ) -> ()
    );
    unreachable_operation!(
        iteration_unreachable(
            &IterationSite,
            &str,
            Value,
            Option<(Span, Value)>,
        ) -> Option<Iteration>
    );

    fn checked_order(left: Parts, right: Parts) -> i8 {
        assert!(!ORDER_CALLED.swap(true, Relaxed));
        assert!(same(0, left));
        assert!(same(1, right));
        ORDER.load(Relaxed)
    }

    fn checked_ref_order(left: ExactDecimalRef<'_>, right: ExactDecimalRef<'_>) -> i8 {
        checked_order(ref_parts(left), ref_parts(right))
    }

    fn checked_narrow_order(left: NarrowParts, right: NarrowParts) -> i8 {
        checked_order(widen_parts(left), widen_parts(right))
    }

    fn order_unreachable(_: ExactDecimalRef<'_>, _: ExactDecimalRef<'_>) -> i8 {
        panic!("an input instruction does not compare numbers")
    }

    fn narrow_order_unreachable(_: NarrowParts, _: NarrowParts) -> i8 {
        panic!("an input instruction does not compare numbers")
    }

    fn check_numeric_comparison_step(
        op: Op,
        source: &str,
        expected: impl FnOnce(i8) -> bool,
    ) -> (bool, bool) {
        let program = ManuallyDrop::new(comparison_program(op, source));
        let left = Number::arbitrary();
        let right = Number::arbitrary();
        record(0, parts(&left));
        record(1, parts(&right));
        let order: i8 = kani::any();
        ORDER.store(order, Relaxed);
        let signed_zero = signed_zero_with_exponent(&left);
        let expected = expected(order);
        let mut machine =
            comparison_machine(2, Value::Number(left.clone()), Value::Number(right.clone()));
        let context = EvaluationContext::new();
        let mut state = ManuallyDrop::new(Evaluation::with_context(
            None,
            DecimalScale::DEFAULT,
            &context,
            crate::number::WideSlots::default(),
            crate::EvaluationLimits::default(),
        ));

        let result = ManuallyDrop::new(step(
            &mut state,
            &program,
            &mut machine,
            &mut StepBudget::new(crate::EvaluationLimits::default().steps),
        ));
        assert!(matches!(&*result, Ok(Progress::Continue)));
        assert!(ORDER_CALLED.load(Relaxed));
        assert_eq!(machine.pc, 3);
        assert!(matches!(&machine.registers[0], Value::Boolean(actual) if *actual == expected));
        assert!(matches!(machine.registers[1], Value::Null));
        assert!(matches!(machine.registers[2], Value::Null));
        core::mem::forget((left, right));
        (expected, signed_zero)
    }

    kani::stub_set!(
        comparison_step_stubs,
        stub(call, call_unreachable),
        stub(arithmetic, arithmetic_unreachable),
        stub(numeric::prepare_power, power_unreachable),
        stub(finish_membership, membership_unreachable),
        stub(project_member, member_unreachable),
        stub(finish_filter_index, index_unreachable),
        stub(begin_filter, filter_begin_unreachable),
        stub(filter_next, filter_next_unreachable),
        stub(open_iteration, iteration_unreachable),
        stub(
            builtin_collection_equal::match_context_keys,
            builtin_collection_equal::number_equality_kani::context_keys_unreachable
        ),
        stub(
            builtin_collection_equal::first_child,
            builtin_collection_equal::number_equality_kani::first_child_unreachable
        ),
    );

    macro_rules! step_harness {
        ($(#[$stub:meta])* fn $name:ident() $body:block) => {
            #[kani::proof]
            #[kani::unwind(1)]
            #[kani::use_stub_set(comparison_step_stubs)]
            $(#[$stub])*
            fn $name() $body
        };
    }

    macro_rules! comparison_step_harness {
        ($name:ident, $op:ident, $source:literal, $order:ident => $expected:expr) => {
            step_harness! {
                #[kani::stub(eval_host, host_unreachable)]
                #[kani::stub(feelite_decnum::fixed_compare::exact_decimal_order, checked_ref_order)]
                #[kani::stub(feelite_decnum::fixed_compare::narrow_decimal_order, checked_narrow_order)]
                #[kani::stub(operand_parts, ExactDecimalRef::parts)]
                #[kani::stub(feelite_decnum::payload::integer_words, comparison_word_count)]
                fn $name() {
                    let (yes, signed_zero) =
                        check_numeric_comparison_step(Op::$op, $source, |$order| $expected);
                    kani::cover!(yes);
                    kani::cover!(!yes);
                    kani::cover!(signed_zero);
                }
            }
        };
    }

    comparison_step_harness!(numeric_step_lt, Lt, "x < y", order => order < 0);
    comparison_step_harness!(numeric_step_le, Le, "x <= y", order => order <= 0);
    comparison_step_harness!(numeric_step_gt, Gt, "x > y", order => order > 0);
    comparison_step_harness!(numeric_step_ge, Ge, "x >= y", order => order >= 0);
    comparison_step_harness!(numeric_step_eq, Eq, "x = y", order => order == 0);
    comparison_step_harness!(numeric_step_ne, Ne, "x != y", order => order != 0);

    mod numeric_host {
        use super::*;
        use core::sync::atomic::{AtomicUsize, Ordering::Relaxed};

        static EXPECTED: AtomicUsize = AtomicUsize::new(0);
        static OFFSET: AtomicUsize = AtomicUsize::new(0);
        static DOMAIN: AtomicUsize = AtomicUsize::new(0);

        fn domain(number: &Number) -> usize {
            use crate::number::DigitDomain::*;
            match number.public_domain() {
                Ok(()) => 0,
                Err(Overflow) => 1,
                Err(FractionalPrecision) => 2,
                Err(Precision) => 3,
            }
        }

        fn bound_number(
            _: &Evaluation<'_>,
            span: Span,
            slot: usize,
            name: &str,
        ) -> EvaluationResult<Value> {
            assert_eq!(EXPECTED.swap(2, Relaxed), slot);
            assert!(slot < 2);
            let start = OFFSET.load(Relaxed);
            assert_eq!(
                span,
                Span {
                    start,
                    end: start + 1,
                    line: 1,
                    column: start + 1
                }
            );
            assert!(matches!((slot, name.as_bytes()), (0, [b'x']) | (1, [b'y'])));
            let result = Number::arbitrary();
            record(slot, parts(&result));
            DOMAIN.store(domain(&result), Relaxed);
            Ok(Value::Number(result))
        }

        fn check_host_entry(right: bool) -> bool {
            let choice = kani::any::<u8>() as usize % COMPARISONS.len();
            let (source, op) = COMPARISONS[choice];
            let slot = usize::from(right);
            EXPECTED.store(slot, Relaxed);
            OFFSET.store(if right { source.len() - 1 } else { 0 }, Relaxed);
            let program = ManuallyDrop::new(comparison_program(op, source));
            let context = EvaluationContext::new();
            let mut state = ManuallyDrop::new(Evaluation::with_context(
                None,
                DecimalScale::DEFAULT,
                &context,
                crate::number::WideSlots::default(),
                crate::EvaluationLimits::default(),
            ));
            let held = Number::arbitrary();
            let left = if right {
                record(0, parts(&held));
                Value::Number(held.clone())
            } else {
                Value::Null
            };
            let mut machine = comparison_machine(slot as Pc, left, Value::Null);
            let result = ManuallyDrop::new(step(
                &mut state,
                &program,
                &mut machine,
                &mut StepBudget::new(crate::EvaluationLimits::default().steps),
            ));
            assert!(matches!(&*result, Ok(Progress::Continue)));
            assert_eq!(EXPECTED.load(Relaxed), 2);
            assert_eq!(machine.pc as usize, slot + 1);
            if right {
                let Value::Number(saved) = &machine.registers[1] else {
                    panic!("expected the held left operand");
                };
                assert!(same(0, parts(saved)));
                assert_eq!(domain(saved), domain(&held));
            }
            let Value::Number(value) = &machine.registers[slot + 1] else {
                panic!("expected a number from the host lookup");
            };
            assert!(same(slot, parts(value)));
            assert_eq!(domain(value), DOMAIN.load(Relaxed));
            kani::cover!(choice == 0);
            kani::cover!(choice == 1);
            kani::cover!(choice == 2);
            kani::cover!(choice == 3);
            kani::cover!(choice == 4);
            kani::cover!(choice == 5);
            core::mem::forget(held);
            signed_zero_with_exponent(value)
        }

        step_harness! {
            #[kani::stub(eval_host, bound_number)]
            #[kani::stub(feelite_decnum::fixed_compare::exact_decimal_order, order_unreachable)]
            #[kani::stub(feelite_decnum::fixed_compare::narrow_decimal_order, narrow_order_unreachable)]
            fn numeric_host_left_entry() {
                let zero = check_host_entry(false);
                kani::cover!(zero);
            }
        }

        step_harness! {
            #[kani::stub(eval_host, bound_number)]
            #[kani::stub(feelite_decnum::fixed_compare::exact_decimal_order, order_unreachable)]
            #[kani::stub(feelite_decnum::fixed_compare::narrow_decimal_order, narrow_order_unreachable)]
            fn numeric_host_right_entry() {
                let zero = check_host_entry(true);
                kani::cover!(zero);
            }
        }
    }
}
