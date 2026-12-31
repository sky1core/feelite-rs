import BuiltinCallRun
import PowerDiagnostics
import Batteries.Tactic.OpenPrivate

namespace Feelite.AggregateRun

open Aeneas Aeneas.Std
open OperandCall.value (Value)
open PowerBudgetExtract (Polls)
open PowerBudgetExtract.eval.state (Evaluation)
open LinearAggregateExtract.eval.linear (LinearProgram Site Instr)
open LinearAggregateExtract.eval.source_eval (evaluate step)
open LinearAggregateExtract.eval.state (StepBudget)
open CallExecution CallInstructions CallLowering
open private make from PowerDiagnostics

noncomputable section

private theorem budget_debit (before after : Usize)
    (remaining : before.val = after.val + 1) :
    Usize.checked_sub before 1#usize = some after := by
  have spec := Usize.checked_sub_bv_spec before 1#usize
  cases debit : Usize.checked_sub before 1#usize with
  | none =>
    rw [debit] at spec
    scalar_tac
  | some rest =>
    rw [debit] at spec
    congr
    apply UScalar.eq_of_val_eq
    scalar_tac

theorem admitted (polls : Polls) (pc : U32) (s : Evaluation) (before after : Usize)
    (remaining : before.val = after.val + 1) (reply : polls pc s.context = .ok false) :
    StepBudget.spend_step.observed (polls pc) ⟨before⟩ s.context = .ok (.Ok (), ⟨after⟩) := by
  simp only [StepBudget.spend_step.observed, reply, Std.bind_ok, Bool.false_eq_true,
    ↓reduceIte, lift, budget_debit before after remaining]

theorem stopped (polls : Polls) (pc : U32) (s : Evaluation) (budget : StepBudget)
    (reply : polls pc s.context = .ok true) :
    StepBudget.spend_step.observed (polls pc) budget s.context = .ok (.Err .Cancelled, budget) := by
  simp only [StepBudget.spend_step.observed, reply, Std.bind_ok, ↓reduceIte]

theorem exhausted (polls : Polls) (pc : U32) (s : Evaluation) (budget : StepBudget)
    (reply : polls pc s.context = .ok false)
    (empty : Usize.checked_sub budget.remaining 1#usize = none) :
    StepBudget.spend_step.observed (polls pc) budget s.context = .ok (.Err .Limit, budget) := by
  simp only [StepBudget.spend_step.observed, reply, Std.bind_ok, Bool.false_eq_true,
    ↓reduceIte, lift, empty]

abbrev Refusal := LinearAggregateExtract.eval.state.StepRefusal
abbrev Failure := feelite.eval.failure.EvaluationFailure

def RefusedAt (polls : Polls) (pc : U32) (s : Evaluation)
    (program : LinearProgram) (site : Site) (steps : Usize) (failure : Failure) : Prop :=
  ∃ refusal : Refusal,
    StepBudget.spend_step.observed (polls pc) ⟨steps⟩ s.context = .ok (.Err refusal, ⟨steps⟩) ∧
    LinearAggregateExtract.eval.source_eval.step_refusal refusal site program = .ok failure

theorem refused_at_copy {polls : Polls} {program : LinearProgram} {s : Evaluation}
    {machine : LinearAggregateExtract.eval.source_eval.Machine}
    {site : Site} {steps : Usize} {dest : U32}
    {operand : LinearAggregateExtract.eval.linear.Operand} {failure : Failure}
    (atPc : At program machine.pc (.Copy dest operand) site)
    (refused : RefusedAt polls machine.pc s program site steps failure) :
    Run polls program s machine ⟨steps⟩ (.ok (.Err failure, s)) := by
  obtain ⟨_, guard, diagnostic⟩ := refused
  apply Run.refused
  rw [step_copy s ⟨steps⟩ dest operand atPc]
  exact guarded_refused guard diagnostic

theorem refused_at_call {polls : Polls} {program : LinearProgram} {s : Evaluation}
    {machine : LinearAggregateExtract.eval.source_eval.Machine}
    {site : Site} {steps : Usize} {dest first id : U32} {failure : Failure}
    (atPc : At program machine.pc (.Call dest first id) site)
    (refused : RefusedAt polls machine.pc s program site steps failure) :
    Run polls program s machine ⟨steps⟩ (.ok (.Err failure, s)) := by
  obtain ⟨_, guard, diagnostic⟩ := refused
  apply Run.refused
  exact call_refused s ⟨steps⟩ ⟨steps⟩ atPc guard diagnostic

theorem refused_by_limit {polls : Polls} {pc : U32} {s : Evaluation}
    {program : LinearProgram} {site : Site} {steps : Usize} {failure : Failure}
    (reply : polls pc s.context = .ok false) (empty : Usize.checked_sub steps 1#usize = none)
    (diagnostic : LinearAggregateExtract.eval.source_eval.step_refusal .Limit site program = .ok failure) :
    RefusedAt polls pc s program site steps failure :=
  ⟨.Limit, exhausted polls pc s ⟨steps⟩ reply empty, diagnostic⟩

private theorem refused_by_cancel {polls : Polls} {pc : U32} {s : Evaluation}
    {program : LinearProgram} {site : Site} {steps : Usize}
    (reply : polls pc s.context = .ok true) :
    RefusedAt polls pc s program site steps (.Runtime .Cancelled) :=
  ⟨.Cancelled, stopped polls pc s ⟨steps⟩ reply, rfl⟩

private def limitDiagnostic (site : Site) (op : Str) : feelite.diagnostic.Diagnostic :=
  ⟨site.span, .Borrowed (toStr "RESOURCE_LIMIT"), op,
    toStr "evaluated expression limit exceeded", none, toStr ""⟩

private theorem limit_diagnostic (text : PowerDiagnostics.Text)
    (program : LinearProgram) (site : Site) (op : Str)
    (operation : site.operation.text program = .ok op) :
    LinearAggregateExtract.eval.source_eval.step_refusal .Limit site program =
      .ok (.Failure (limitDiagnostic site op)) := by
  have printed : Std.bind (feelite.diagnostic.Diagnostic.new
      (core.convert.IntoFrom feelite.alloc.string.String.Insts.CoreConvertFromShared0Str)
      site.span (toStr "RESOURCE_LIMIT") (toStr "evaluated expression limit exceeded"))
      (fun d => d.at_operation op) = .ok (limitDiagnostic site op) := by
    simp only [make text, feelite.diagnostic.Diagnostic.at_operation, core.convert.IntoFrom.into,
      text.2.1, Std.bind_ok, limitDiagnostic]
  simp only [LinearAggregateExtract.eval.source_eval.step_refusal, operation, Std.bind_ok]
  rw [← Std.bind_assoc, printed, Std.bind_ok]
  rfl

private theorem debit_or_limit (text : PowerDiagnostics.Text) (polls : Polls) (pc : U32)
    (s : Evaluation) (program : LinearProgram) (site : Site) (steps : Usize) (op : Str)
    (operation : site.operation.text program = .ok op) (reply : polls pc s.context = .ok false) :
    (∃ left : Usize, steps.val = left.val + 1) ∨
      ∃ d, RefusedAt polls pc s program site steps (.Failure d) := by
  cases sub : Usize.checked_sub steps 1#usize with
  | none => exact .inr ⟨_, refused_by_limit reply sub (limit_diagnostic text program site op operation)⟩
  | some left =>
    have spec := Usize.checked_sub_bv_spec steps 1#usize
    rw [sub] at spec
    exact .inl ⟨left, by scalar_tac⟩

def Cancelled (s : Evaluation) : Answer := .ok (.Err (.Runtime .Cancelled), s)

private theorem copied (lib : Library) (n : feelite.number.Number) :
    LinearAggregateExtract.value.Value.Insts.CoreCloneClone.clone (.Number n) = .ok (.Number n) := by
  simp only [LinearAggregateExtract.value.Value.Insts.CoreCloneClone.clone, copy lib, Std.bind_ok]

def RefusesOne (polls : Polls) (s : Evaluation) (steps : Usize)
    (root child : OutcomeCall.«syntax».ast.Expr) (fn : OutcomeCall.«syntax».names.Builtin)
    (n : feelite.number.Number) (failure : Failure) : Prop :=
  let program := builtinOne root child fn (.Number n)
  RefusedAt polls 0#u32 s program (site child) steps failure ∨
    ∃ after : Usize, steps.val = after.val + 1 ∧ polls 0#u32 s.context = .ok false ∧
      RefusedAt polls 1#u32 s program (builtinSite root fn) after failure

def RefusesTwo (polls : Polls) (s : Evaluation) (steps : Usize)
    (root left right : OutcomeCall.«syntax».ast.Expr) (fn : OutcomeCall.«syntax».names.Builtin)
    (a b : feelite.number.Number) (failure : Failure) : Prop :=
  let program := builtinTwo root left right fn (.Number a) (.Number b)
  RefusedAt polls 0#u32 s program (site left) steps failure ∨
    ∃ after : Usize, steps.val = after.val + 1 ∧ polls 0#u32 s.context = .ok false ∧
      (RefusedAt polls 1#u32 s program (site right) after failure ∨
        ∃ remaining : Usize, after.val = remaining.val + 1 ∧ polls 1#u32 s.context = .ok false ∧
          RefusedAt polls 2#u32 s program (builtinSite root fn) remaining failure)

def OneSteps (steps : Usize) : Prop :=
  ∃ afterLoad afterCall : Usize,
    steps.val = afterLoad.val + 1 ∧ afterLoad.val = afterCall.val + 1

def TwoSteps (steps : Usize) : Prop :=
  ∃ afterLeft afterRight afterCall : Usize,
    steps.val = afterLeft.val + 1 ∧ afterLeft.val = afterRight.val + 1 ∧
      afterRight.val = afterCall.val + 1

def EntersOne (polls : Polls) (s : Evaluation) (steps : Usize) : Prop :=
  polls 0#u32 s.context = .ok false ∧ polls 1#u32 s.context = .ok false ∧ OneSteps steps

def EntersTwo (polls : Polls) (s : Evaluation) (steps : Usize) : Prop :=
  polls 0#u32 s.context = .ok false ∧ polls 1#u32 s.context = .ok false ∧
    polls 2#u32 s.context = .ok false ∧ TwoSteps steps

theorem enters_one {polls : Polls} {s : Evaluation} {steps : Usize} {x y : Bool}
    (first : polls 0#u32 s.context = .ok x)
    (second : x = false → polls 1#u32 s.context = .ok y)
    (hx : x = false) (hy : y = false)
    (paid : OneSteps steps) :
    EntersOne polls s steps :=
  ⟨hx ▸ first, hy ▸ second hx, paid⟩

theorem enters_two {polls : Polls} {s : Evaluation} {steps : Usize} {x y z : Bool}
    (first : polls 0#u32 s.context = .ok x)
    (second : x = false → polls 1#u32 s.context = .ok y)
    (third : x = false → y = false → polls 2#u32 s.context = .ok z)
    (hx : x = false) (hy : y = false) (hz : z = false)
    (paid : TwoSteps steps) :
    EntersTwo polls s steps :=
  ⟨hx ▸ first, hy ▸ second hx, hz ▸ third hx hy, paid⟩

theorem observe_one_guards (text : PowerDiagnostics.Text) (polls : Polls) (s : Evaluation)
    (steps : Usize) (root child : OutcomeCall.«syntax».ast.Expr) (fn : OutcomeCall.«syntax».names.Builtin)
    (n : feelite.number.Number) (x y : Bool)
    (first : polls 0#u32 s.context = .ok x) (second : x = false → polls 1#u32 s.context = .ok y) :
    RefusesOne polls s steps root child fn n (.Runtime .Cancelled) ∨
    (∃ d, RefusesOne polls s steps root child fn n (.Failure d)) ∨
    (x = false ∧ y = false ∧ OneSteps steps) := by
  let program := builtinOne root child fn (.Number n)
  cases x with
  | true => exact .inl (.inl (refused_by_cancel first))
  | false =>
    rcases debit_or_limit text polls 0#u32 s program (site child) steps (toStr "evaluate") rfl first
      with ⟨afterLoad, loadPaid⟩ | ⟨d, limited⟩
    · cases y with
      | true => exact .inl (.inr ⟨afterLoad, loadPaid, first, refused_by_cancel (second rfl)⟩)
      | false =>
        rcases debit_or_limit text polls 1#u32 s program (builtinSite root fn) afterLoad
          (builtinName fn) rfl (second rfl) with ⟨afterCall, callPaid⟩ | ⟨d, limited⟩
        · exact .inr (.inr ⟨rfl, rfl, afterLoad, afterCall, loadPaid, callPaid⟩)
        · exact .inr (.inl ⟨d, .inr ⟨afterLoad, loadPaid, first, limited⟩⟩)
    · exact .inr (.inl ⟨d, .inl limited⟩)

theorem observe_two_guards (text : PowerDiagnostics.Text) (polls : Polls) (s : Evaluation)
    (steps : Usize) (root left right : OutcomeCall.«syntax».ast.Expr) (fn : OutcomeCall.«syntax».names.Builtin)
    (a b : feelite.number.Number) (x y z : Bool)
    (first : polls 0#u32 s.context = .ok x) (second : x = false → polls 1#u32 s.context = .ok y)
    (third : x = false → y = false → polls 2#u32 s.context = .ok z) :
    RefusesTwo polls s steps root left right fn a b (.Runtime .Cancelled) ∨
    (∃ d, RefusesTwo polls s steps root left right fn a b (.Failure d)) ∨
    (x = false ∧ y = false ∧ z = false ∧ TwoSteps steps) := by
  let program := builtinTwo root left right fn (.Number a) (.Number b)
  cases x with
  | true => exact .inl (.inl (refused_by_cancel first))
  | false =>
    rcases debit_or_limit text polls 0#u32 s program (site left) steps (toStr "evaluate") rfl first
      with ⟨afterLeft, leftPaid⟩ | ⟨d, limited⟩
    · cases y with
      | true => exact .inl (.inr ⟨afterLeft, leftPaid, first, .inl (refused_by_cancel (second rfl))⟩)
      | false =>
        rcases debit_or_limit text polls 1#u32 s program (site right) afterLeft (toStr "evaluate") rfl (second rfl)
          with ⟨afterRight, rightPaid⟩ | ⟨d, limited⟩
        · cases z with
          | true => exact .inl (.inr ⟨afterLeft, leftPaid, first,
              .inr ⟨afterRight, rightPaid, second rfl, refused_by_cancel (third rfl rfl)⟩⟩)
          | false =>
            rcases debit_or_limit text polls 2#u32 s program (builtinSite root fn) afterRight
              (builtinName fn) rfl (third rfl rfl) with ⟨afterCall, callPaid⟩ | ⟨d, limited⟩
            · exact .inr (.inr ⟨rfl, rfl, rfl, afterLeft, afterRight, afterCall, leftPaid, rightPaid, callPaid⟩)
            · exact .inr (.inl ⟨d, .inr ⟨afterLeft, leftPaid, first,
                .inr ⟨afterRight, rightPaid, second rfl, limited⟩⟩⟩)
        · exact .inr (.inl ⟨d, .inr ⟨afterLeft, leftPaid, first, .inl limited⟩⟩)
    · exact .inr (.inl ⟨d, .inl limited⟩)

theorem refuse_one (lib : Library) (polls : Polls) (s : Evaluation) (steps : Usize)
    (root child : OutcomeCall.«syntax».ast.Expr) (fn : OutcomeCall.«syntax».names.Builtin)
    (n : feelite.number.Number) (failure : Failure)
    (stops : RefusesOne polls s steps root child fn n failure) :
    evaluate.answer.observed polls s (builtinOne root child fn (.Number n)) steps =
      .ok (.Err failure, s) := by
  let program := builtinOne root child fn (.Number n)
  have load : At program 0#u32 (.Copy 1#u32 (.Constant 0#u32)) (site child) :=
    ⟨index_vector _ _ rfl rfl, index_vector _ _ rfl rfl⟩
  apply run (initial_two (program := program) rfl) (initial_budget steps)
  rcases stops with early | ⟨after, debit, first, late⟩
  · exact refused_at_copy load early
  · have guard := admitted polls 0#u32 s steps after debit first
    have found : Index program.constants 0#u32 = .ok (.Number n) := index_vector _ _ rfl rfl
    have copiedArg := copy_admitted (next := 1#u32) load found (copied lib n)
      (items := [.Null, .Null]) (bound := by simp; scalar_tac) (offset := 1) rfl (by scalar_tac) guard rfl
    apply Run.next (by simpa only [List.set] using copiedArg)
    have callAt : At program 1#u32 (.Call 0#u32 1#u32 0#u32) (builtinSite root fn) :=
      ⟨index_vector _ _ rfl rfl, index_vector _ _ rfl rfl⟩
    exact refused_at_call callAt late

theorem refuse_two (lib : Library) (polls : Polls) (s : Evaluation) (steps : Usize)
    (root left right : OutcomeCall.«syntax».ast.Expr) (fn : OutcomeCall.«syntax».names.Builtin)
    (a b : feelite.number.Number) (failure : Failure)
    (stops : RefusesTwo polls s steps root left right fn a b failure) :
    evaluate.answer.observed polls s (builtinTwo root left right fn (.Number a) (.Number b)) steps =
      .ok (.Err failure, s) := by
  let program := builtinTwo root left right fn (.Number a) (.Number b)
  have load : At program 0#u32 (.Copy 1#u32 (.Constant 0#u32)) (site left) :=
    ⟨index_vector _ _ rfl rfl, index_vector _ _ rfl rfl⟩
  have loadRight : At program 1#u32 (.Copy 2#u32 (.Constant 1#u32)) (site right) :=
    ⟨index_vector _ _ rfl rfl, index_vector _ _ rfl rfl⟩
  apply run (initial_three (program := program) rfl) (initial_budget steps)
  rcases stops with early | ⟨after, debit, first, more⟩
  · exact refused_at_copy load early
  · have guard := admitted polls 0#u32 s steps after debit first
    have found : Index program.constants 0#u32 = .ok (.Number a) := index_vector _ _ rfl rfl
    have copiedLeft := copy_admitted (next := 1#u32) load found (copied lib a)
      (items := [.Null, .Null, .Null]) (bound := by simp; scalar_tac) (offset := 1) rfl (by scalar_tac) guard rfl
    apply Run.next (by simpa only [List.set] using copiedLeft)
    rcases more with middle | ⟨remaining, debitNext, second, late⟩
    · exact refused_at_copy loadRight middle
    · have guard := admitted polls 1#u32 s after remaining debitNext second
      have found : Index program.constants 1#u32 = .ok (.Number b) := index_vector _ _ rfl rfl
      have copiedRight := copy_admitted (next := 2#u32) loadRight found (copied lib b)
        (items := [.Null, .Number a, .Null]) (bound := by simp; scalar_tac) (offset := 2)
        rfl (by scalar_tac) guard rfl
      apply Run.next (by simpa only [List.set] using copiedRight)
      have callAt : At program 2#u32 (.Call 0#u32 1#u32 0#u32) (builtinSite root fn) :=
        ⟨index_vector _ _ rfl rfl, index_vector _ _ rfl rfl⟩
      exact refused_at_call callAt late


theorem cancel_one (lib : Library) (polls : Polls) (s : Evaluation) (steps : Usize)
    (root child : OutcomeCall.«syntax».ast.Expr) (fn : OutcomeCall.«syntax».names.Builtin)
    (n : feelite.number.Number)
    (stops : polls 0#u32 s.context = .ok true ∨
      ∃ after : Usize, steps.val = after.val + 1 ∧
        polls 0#u32 s.context = .ok false ∧ polls 1#u32 s.context = .ok true) :
    evaluate.answer.observed polls s (builtinOne root child fn (.Number n)) steps = Cancelled s := by
  apply refuse_one lib polls s steps root child fn n
  rcases stops with early | ⟨after, debit, first, late⟩
  · exact .inl (refused_by_cancel early)
  · exact .inr ⟨after, debit, first, refused_by_cancel late⟩

theorem cancel_two (lib : Library) (polls : Polls) (s : Evaluation) (steps : Usize)
    (root left right : OutcomeCall.«syntax».ast.Expr) (fn : OutcomeCall.«syntax».names.Builtin)
    (a b : feelite.number.Number)
    (stops : polls 0#u32 s.context = .ok true ∨
      ∃ after : Usize, steps.val = after.val + 1 ∧ polls 0#u32 s.context = .ok false ∧
        (polls 1#u32 s.context = .ok true ∨
          ∃ remaining : Usize, after.val = remaining.val + 1 ∧
            polls 1#u32 s.context = .ok false ∧ polls 2#u32 s.context = .ok true)) :
    evaluate.answer.observed polls s (builtinTwo root left right fn (.Number a) (.Number b)) steps =
      Cancelled s := by
  apply refuse_two lib polls s steps root left right fn a b
  rcases stops with early | ⟨after, debit, first, more⟩
  · exact .inl (refused_by_cancel early)
  · refine .inr ⟨after, debit, first, ?_⟩
    rcases more with middle | ⟨remaining, debitNext, second, late⟩
    · exact .inl (refused_by_cancel middle)
    · exact .inr ⟨remaining, debitNext, second, refused_by_cancel late⟩

end
end Feelite.AggregateRun
