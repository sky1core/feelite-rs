import EqualityBoundary
import ProgramSource
import ExactStack
import StackDelivery

namespace Feelite.ProgramEquality

open Aeneas Aeneas.Std
open BoundarySpec (Number)
open LinearExactExtract.eval.linear (LinearProgram)
open LinearExactExtract.eval.source_eval (evaluate run_next)
open PowerBudgetExtract (Polls)
open ProgramExtract
open program (Program)
open environment (EvaluationLimits)
open evaluation_context (EvaluationContext CancellationSignal)
open OutcomeCall.«syntax».ast (Expr)
open OperandCall.value (Value)
open EqualityDispatch (Test token label)
open EqualityBoundary (Tags EmptyPending operator)
open feelite.Feelite.NumberCompareTarget (toStored)
open feelite.Feelite.ExactComparisonSpec (compareExact)
open ProgramProof RestatementView

noncomputable section

structure Contracts : Prop where
  tags : Tags
  empty : EmptyPending
  comparison : feelite.Feelite.NumberMagnitude.Contracts
  text : PowerDiagnostics.Text

def comparison (t : Test) (a b : Number) (v : Value) : Prop :=
  ∃ x y, toStored (stored a).1 x ∧ toStored (stored b).1 y ∧
    v = .Boolean (compareExact (operator t) x y)

def Full (limits : EvaluationLimits) (id : Label) (span : BoundarySpec.Span)
    (t : Test) (a b : Number) (reply : core.result.Result OutcomeCall.outcome.EvaluationOutcome feelite.outcome.RuntimeFailure) : Prop :=
  match limits.steps.checked_sub 1#usize with
  | none => reply = .Err (.Diagnostic (mark id (ExactStack.limit span (label t))))
  | some _ => ∃ v, comparison t a b v ∧ reply = .Ok (.Value v)

def Short (limits : EvaluationLimits) (id : Label) (span : BoundarySpec.Span)
    (t : Test) (a b : Number)
    (reply : core.result.Result Value ProgramExtract.outcome.ValueEvaluationError) : Prop :=
  match limits.steps.checked_sub 1#usize with
  | none => reply = .Err (.Runtime (.Diagnostic (mark id (ExactStack.limit span (label t)))))
  | some _ => ∃ v, comparison t a b v ∧ reply = .Ok v

def Checks.observed : Prop :=
  ProgramTake → Contracts → ∀ (p : Program) (i : Inputs p) (ctx : EvaluationContext)
    (t : Test) (e l r : Expr) (a b : Number) (polls : Polls) (reply : Bool),
    LinearProgram.lower ⟨e, alloc.vec.Vec.new _⟩ = .ok p.program →
    e.kind = .Binary (token t) l r → l.kind = .Number a → r.kind = .Number b →
    polls ctx = .ok reply →
    let out := Program.evaluate_with_context.observed polls p none ctx
    if reply then out = .ok (.Err .Cancelled)
    else
      ∀ (limits : EvaluationLimits), limitsOf p.environment = .ok limits →
      (IsNarrow a ∧ IsNarrow b ∨ WideCopyValue ∧ WideReads) →
      Run (ConstantReturns p 0 ∧ ConstantReturns p 1) out
        (Full limits i.source.source_id e.span t a b)

def Checks.context : Prop :=
  ProgramTake → Contracts → ∀ (p : Program) (i : Inputs p) (ctx : EvaluationContext) (reply : Bool)
    (t : Test) (e l r : Expr) (a b : Number),
    LinearProgram.lower ⟨e, alloc.vec.Vec.new _⟩ = .ok p.program →
    e.kind = .Binary (token t) l r → l.kind = .Number a → r.kind = .Number b →
    EvaluationContext.is_cancelled ctx = .ok reply →
    let out := Program.evaluate_with_context p none ctx
    if reply then out = .ok (.Err .Cancelled)
    else
      ∀ (limits : EvaluationLimits), limitsOf p.environment = .ok limits →
      (IsNarrow a ∧ IsNarrow b ∨ WideCopyValue ∧ WideReads) →
      Run (ConstantReturns p 0 ∧ ConstantReturns p 1) out
        (Full limits i.source.source_id e.span t a b)

def Checks.basic : Prop :=
  ProgramTake → Contracts → Unset → Viewed (none : Option CancellationSignal) → (∃ heap, DefaultStorage = .ok heap) →
  ∀ (p : Program) (i : Inputs p) (t : Test) (e l r : Expr) (a b : Number),
    LinearProgram.lower ⟨e, alloc.vec.Vec.new _⟩ = .ok p.program →
    e.kind = .Binary (token t) l r → l.kind = .Number a → r.kind = .Number b →
    ∀ (limits : EvaluationLimits), limitsOf p.environment = .ok limits →
    (IsNarrow a ∧ IsNarrow b ∨ WideCopyValue ∧ WideReads) →
    let returns := ConstantReturns p 0 ∧ ConstantReturns p 1
    Run returns (Program.evaluate p)
      (Full limits i.source.source_id e.span t a b) ∧
    Run returns (Program.evaluate_value p)
      (Short limits i.source.source_id e.span t a b)


open private Feelite.ExactStack.start_machine Feelite.ExactStack.start_budget
  Feelite.ExactStack.machineAt Feelite.ExactStack.cast_zero
  Feelite.ExactStack.vec_index from ExactStack
open private feelite.Feelite.NumberCompareTarget.coefficientValue_lt from CoreWorld.NumberCompareTarget
open private Feelite.EqualityBoundary.scale from EqualityBoundary

private def representation (n : Number) : feelite.Feelite.ExactComparisonSpec.Stored :=
  let d := (stored n).1
  ⟨feelite.Feelite.NumberCompareTarget.coefficientValue d.coefficient.val, d.exponent.val, d.negative,
    by
      have bounded := feelite.Feelite.NumberCompareTarget.coefficientValue_lt d.coefficient.val
      rw [d.coefficient.property] at bounded
      exact bounded,
    d.exponent.hBounds⟩

private theorem answer_comparison (t : Test) (a b : Number) :
    comparison t a b (.Boolean (EqualityDispatch.answer t (EqualityBoundary.exactEqual a b))) := by
  refine ⟨representation a, representation b, ⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩, ?_⟩
  let x := (stored a).1
  let y := (stored b).1
  let q := min x.exponent.val y.exponent.val
  have toNumerator (n : Number) :
      feelite.Feelite.ExactComparisonSpec.numeratorAt q (representation n) =
        feelite.Feelite.NumberCompareTarget.numeratorAt q (stored n).1 := rfl
  have same : RestatementView.value x = RestatementView.value y ↔
      feelite.Feelite.NumberCompareTarget.numeratorAt q x =
        feelite.Feelite.NumberCompareTarget.numeratorAt q y := by
    rw [Feelite.EqualityBoundary.scale x q (min_le_left ..), Feelite.EqualityBoundary.scale y q (min_le_right ..)]
    have positive : (10 : ℚ) ^ q ≠ 0 := zpow_ne_zero _ (by norm_num)
    simp only [mul_left_inj' positive, Int.cast_inj]
  have quantum : min (representation a).exponent (representation b).exponent = q := rfl
  change RestatementView.value (stored a).1 = RestatementView.value (stored b).1 ↔
    feelite.Feelite.NumberCompareTarget.numeratorAt q (stored a).1 =
      feelite.Feelite.NumberCompareTarget.numeratorAt q (stored b).1 at same
  cases t <;>
    simp only [EqualityDispatch.answer, EqualityBoundary.exactEqual, compareExact, operator,
      quantum, toNumerator, same]; simp

private theorem cloned_literal {a b : Number} (content : IsNarrow a ∨ WideCopyValue)
    (run : LinearExactExtract.number.Number.Insts.CoreCloneClone.clone a = .ok b) : a = b := by
  cases a with
  | Narrow a => exact Result.ok_injective ((ExactStack.copy (.Narrow a)).symm.trans run)
  | Wide ptr =>
    exact ((ExactStack.copy (.Wide ptr) (content.resolve_left (fun narrow => narrow))).1 _ run).symm

theorem observed : Checks.observed := by
  intro take c p i ctx t e l r a b polls reply compiled root lhs rhs check
  have spelling : (token t).text = .ok (label t) := by cases t <;> rfl
  have lower := compiled
  rw [ExactStack.lowering e l r (token t) (label t) a b root lhs rhs spelling] at lower
  obtain ⟨a', left, lower⟩ := NumberStorageProof.bind_returned lower
  obtain ⟨b', right, equal⟩ := NumberStorageProof.bind_returned lower
  have code := (Result.ok_injective equal).symm
  cases reply with
  | true =>
    obtain ⟨limits, configured⟩ := limits_available p.environment
    let s := start i ctx limits
    have expose := returned take polls p i ctx limits configured
    have raw : evaluate.answer.observed polls s p.program limits.steps =
        .ok (.Err (.Runtime .Cancelled), s) := by
      rw [code, evaluate.answer.observed_start, Feelite.ExactStack.start_machine, Feelite.ExactStack.start_budget]
      simp only [Std.bind_ok]
      rw [run_next.answer.observed_next]
      have stopped : polls s.context = .ok true := check
      simp only [LinearExactExtract.eval.source_eval.step.observed, ExactStack.binaryProgram,
        Feelite.ExactStack.machineAt, Feelite.ExactStack.cast_zero, Std.lift, Std.bind_ok,
        Feelite.ExactStack.vec_index, show (0#usize).val = 0 by scalar_tac, List.getElem?_cons_zero,
        LinearExactExtract.eval.state.StepBudget.spend_step.observed, stopped, ite_true,
        Std.uncurry_apply_pair, ExactStack.refusal_cancelled, core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from, bind_tc_ok]
    exact expose.2.2.2 (StackDelivery.stopped raw)
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    intro limits configured readable
    let s := start i ctx limits
    have expose := returned take polls p i ctx limits configured
    have reads : WideReads ∨ IsNarrow a ∧ IsNarrow b :=
      readable.elim .inr (fun wide => .inl wide.2)
    have copyA : IsNarrow a ∨ WideCopyValue :=
      readable.elim (fun narrow => .inl narrow.1) (fun wide => .inr wide.1)
    have copyB : IsNarrow b ∨ WideCopyValue :=
      readable.elim (fun narrow => .inl narrow.2) (fun wide => .inr wide.1)
    have sameA := cloned_literal copyA left
    have sameB := cloned_literal copyB right
    subst a'
    subst b'
    cases paid : limits.steps.checked_sub 1#usize with
    | none =>
      let d := ExactStack.limit e.span (label t)
      have raw : evaluate.answer.observed polls s p.program limits.steps = .ok (.Err (.Failure d), s) := by
        rw [code]
        exact ExactStack.binary_refused polls s limits.steps e.span (token t) (label t) a b _
          (ExactStack.initial_limited c.text polls ctx _ _ limits.steps (label t) rfl check paid) left right
      have out := expose.2.2.1 _ (StackDelivery.diagnostic raw)
      exact ⟨fun _ h => by simpa only [Full, paid] using Result.ok_injective (h.symm.trans out),
        fun _ => ⟨_, out⟩⟩
    | some next =>
      let v := Value.Boolean (EqualityDispatch.answer t (EqualityBoundary.exactEqual a b))
      have run : evaluate.answer.observed polls s p.program limits.steps = .ok (.Ok v, s) := by
        rw [code, ExactStack.compute_copied polls s limits.steps next e.span (token t) (label t) a b check paid left right]
        exact EqualityBoundary.numbers c.tags c.empty c.comparison s e.span t a b reads
      have origin : p.program.origin.operation.text p.program = .ok (label t) := by rw [code]; rfl
      have ok : PublicationExtract.eval.publication.validate v p.program.origin.span (label t) =
          .ok (.Ok ()) := by
        simp only [v, PublicationExtract.eval.publication.validate,
          PublicationExtract.value.Value.numeric_domain, Std.bind_ok]
      have published := StackDelivery.accepted origin run ok
      have clean : s.warnings.val = [] := rfl
      have answer : Program.evaluate_with_context.observed polls p none ctx = .ok (.Ok (.Value v)) :=
        expose.1 _ (by simpa only [StackDelivery.success, clean, List.length_nil, ↓reduceIte] using published.1)
      refine ⟨fun _ returned => ?_, fun _ => ⟨_, answer⟩⟩
      simp only [Full, paid]
      exact ⟨v, answer_comparison t a b, Result.ok_injective (returned.symm.trans answer)⟩

theorem context : Checks.context := by
  intro take c p i ctx reply t e l r a b compiled root lhs rhs checked
  have run := observed take c p i ctx t e l r a b Polls.fixed reply compiled root lhs rhs checked
  rw [fixed_program] at run
  exact run

theorem basic : Checks.basic := by
  intro take c unset signal heap p i t e l r a b compiled root lhs rhs limits configured readable
  obtain ⟨ctx, made, _, check⟩ := fresh unset signal heap
  have full := context take c p i ctx false t e l r a b compiled root lhs rhs check limits configured readable
  have answer : Run (ConstantReturns p 0 ∧ ConstantReturns p 1) (Program.evaluate p)
      (Full limits i.source.source_id e.span t a b) := by
    simpa only [Program.evaluate, made, Std.bind_ok] using full
  have value {raw} (ran : Program.evaluate p = .ok raw) :
      ∃ result, Program.evaluate_value p = .ok result ∧
        Short limits i.source.source_id e.span t a b result := by
    have facts := answer.1 raw ran
    cases paid : limits.steps.checked_sub 1#usize with
    | none =>
      simp only [Full, paid] at facts
      subst raw
      exact ⟨_, (value_only p).2.2 _ ran, by simp only [Short, paid]⟩
    | some _ =>
      simp only [Full, paid] at facts
      obtain ⟨v, exactValue, rfl⟩ := facts
      exact ⟨_, (value_only p).1 v ran, by simpa only [Short, paid] using Exists.intro v ⟨exactValue, rfl⟩⟩
  refine ⟨answer, ?_, ?_⟩
  · intro reply evaluated
    unfold Program.evaluate_value at evaluated
    obtain ⟨raw, ran, _⟩ := NumberStorageProof.bind_returned evaluated
    obtain ⟨result, same, resultSpec⟩ := value ran
    rw [← Result.ok_injective (same.symm.trans evaluated)]
    exact resultSpec
  · intro ready
    obtain ⟨raw, ran⟩ := answer.2 ready
    obtain ⟨result, done, _⟩ := value ran
    exact ⟨result, done⟩

end
end Feelite.ProgramEquality

#print axioms Feelite.ProgramEquality.observed
#print axioms Feelite.ProgramEquality.context
#print axioms Feelite.ProgramEquality.basic
