import CountBinding
import CountRun
import OrderingProgram
import OrderingPublication
import CountProjection

namespace Feelite.ProgramCount

open Aeneas Aeneas.Std
open ProgramExtract
open program (Program)
open environment (Environment EvaluationLimits PreparedInput PreparedInputData)
open evaluation_context (CancellationSignal EvaluationContext)
open ProgramProof
open OperandCall.value (Collection Value)
open OutcomeCall.«syntax».ast (Expr)
open PowerBudgetExtract (Polls)
open PowerBudgetExtract.eval.state (Evaluation)
open OrderingEvaluation (Key SharedCopy SlotFits matchesEnv readName fetch Reads)
open CallLowering (unaryArgs)
open LinearCountExtract.eval.linear (LinearProgram)
open CountDispatch (function correct)
open CountRun (guardLimit)

noncomputable section

structure Contracts : Prop where
  dispatch : CountDispatch.Library
  shared : SharedCopy
  text : PowerDiagnostics.Text
  projection : ExactOperators.Projection

inductive Call (p : Program) (a : PreparedInput) (xs : Collection Value) (r l : Expr) : Prop where
  | bound (env : Environment) (data : PreparedInputData)
      (slot : Usize) (hostKey : Key) (label : Str)
      (root : r.kind = .Builtin function (unaryArgs l))
      (compiled : LinearProgram.lower ⟨r, alloc.vec.Vec.new _⟩ = .ok p.program)
      (host : l.kind = .Host slot hostKey) (fits : SlotFits slot) (named : readName hostKey = .ok label)
      (declared : p.environment = some env) (loaded : read a.backing = .ok data)
      (same : matchesEnv env data = .ok true) (found : fetch data.slots slot = .ok (some (.List xs)))

def Full (xs : Collection Value) (out : OrderingPublication.Returned) : Prop :=
  ∃ n, correct xs n ∧ out = .ok (.Ok (.Value (.Number n)))

def Both (p : Program) (a : PreparedInput) (xs : Collection Value) : Prop :=
  ∃ n, correct xs n ∧ Program.evaluate_prepared p a = .ok (.Ok (.Value (.Number n))) ∧
    Program.evaluate_prepared_value p a = .ok (.Ok (.Number n))

def Checks.observed : Prop :=
  ProgramProof.SlotsTake → Contracts → ∀ (p : Program) (i : Inputs p) (a : PreparedInput) (ctx : EvaluationContext)
    (xs : Collection Value) (polls : U32 → Polls) (x y : Bool) (r l : Expr), Call p a xs r l →
    polls 0#u32 ctx = .ok x → (x = false → polls 1#u32 ctx = .ok y) →
    ∀ (limits : EvaluationLimits), limitsOf p.environment = .ok limits →
    let out := Program.evaluate_with_context.observed polls p (some a) ctx
    match guardLimit r l limits.steps x y with
    | some d => out = .ok (.Err (.Diagnostic (mark i.source.source_id d)))
    | none =>
      match x || y with
      | false => Full xs out
      | true => out = .ok (.Err .Cancelled)

def Checks.context : Prop :=
  ProgramProof.SlotsTake → Contracts → ∀ (p : Program) (i : Inputs p) (a : PreparedInput) (ctx : EvaluationContext)
    (xs : Collection Value) (reply : Bool) (r l : Expr), Call p a xs r l → EvaluationContext.is_cancelled ctx = .ok reply →
    ∀ (limits : EvaluationLimits), limitsOf p.environment = .ok limits →
    let out := Program.evaluate_with_context p (some a) ctx
    match guardLimit r l limits.steps reply reply with
    | some d => out = .ok (.Err (.Diagnostic (mark i.source.source_id d)))
    | none =>
      match reply with
      | false => Full xs out
      | true => out = .ok (.Err .Cancelled)

def Checks.prepared : Prop :=
  ProgramProof.SlotsTake → Contracts → Unset → Viewed (none : Option CancellationSignal) → (∃ a, DefaultStorage = .ok a) →
  ∀ (p : Program) (i : Inputs p) (a : PreparedInput) (xs : Collection Value) (r l : Expr),
    Call p a xs r l → ∀ limits, limitsOf p.environment = .ok limits →
    match guardLimit r l limits.steps false false with
    | some d =>
      Program.evaluate_prepared p a = .ok (.Err (.Diagnostic (mark i.source.source_id d))) ∧
      Program.evaluate_prepared_value p a = .ok (.Err (.Runtime (.Diagnostic (mark i.source.source_id d))))
    | none => Both p a xs

theorem observed (borrowed : CallLowering.BorrowedNone) (cloned : CallLowering.ClonedNone)
    (rangeClone : CallInstructions.RangeCloned) (asRef : CallInstructions.AsRefNone) : Checks.observed := by
  intro take lib p i a ctx xs polls x y root child call first second limits cost
  obtain ⟨env, data, slot, hostKey, label, shape, compiled,
    host, fits, named, declared, loaded, same, found⟩ := call
  let state := { start i ctx limits with input := some data.slots }
  have lowered := CountLowering.lower_host_call borrowed cloned lib.shared root child function (toStr "count")
    slot hostKey shape rfl host
  have stored : p.program = CountLowering.hostCall root child function (toStr "count") slot hostKey :=
    Result.ok_injective (compiled.symm.trans lowered)
  have bound : Reads state.input slot (some (.List xs)) := found
  have run := CountRun.run rangeClone asRef lib.dispatch lib.shared state polls root child
    slot hostKey label xs fits named bound lib.text limits.steps x y first second
  have link := OrderingEvaluation.prepared (polls := polls) i ctx limits take cost declared loaded same
  dsimp only at run
  rw [← stored] at run
  cases admission : guardLimit root child limits.steps x y with
  | some d =>
    apply link.2.2.1
    exact OrderingPublication.diagnostic (by simpa only [admission] using run)
  | none =>
    cases reply : x || y with
    | true =>
      simp only [admission, reply] at run
      apply link.2.2.2
      exact OrderingPublication.stopped run
    | false =>
      simp only [admission, reply, ite_eq_right Bool.false_ne_true] at run
      obtain ⟨n, count, narrow, evaluated⟩ := run
      have origin : p.program.origin.operation.text p.program = .ok (toStr "count") := by
        rw [stored]
        exact CountLowering.origin_text root child function (toStr "count") slot hostKey
      have valid : PublicationExtract.eval.publication.validate (.Number n) p.program.origin.span (toStr "count") =
          .ok (.Ok ()) := by
        have domain : feelite.number.Number.public_domain n = .ok (RestatementView.stored n).2 := by
          cases n with
          | Narrow fields =>
            rcases fields with ⟨flags, _, _⟩
            cases flags <;> rfl
          | Wide _ => contradiction
        simp only [PublicationExtract.eval.publication.validate, PublicationExtract.value.Value.numeric_domain,
          domain, count.2.1, lib.projection.1, Std.bind_ok]
      have clean : state.warnings.val = [] := rfl
      refine ⟨n, count, link.1 _ ?_⟩
      simpa only [OrderingPublication.success, clean, List.length_nil, ↓reduceIte] using
        (OrderingPublication.accepted origin evaluated valid).1

theorem context (borrowed : CallLowering.BorrowedNone) (cloned : CallLowering.ClonedNone)
    (rangeClone : CallInstructions.RangeCloned) (asRef : CallInstructions.AsRefNone) : Checks.context := by
  intro take lib p i a ctx xs reply r l call checked limits cost
  have same : (reply || reply) = reply := by cases reply <;> rfl
  have run := observed borrowed cloned rangeClone asRef take lib p i a ctx xs (fun _ => Polls.fixed) reply reply r l call checked (fun _ => checked) limits cost
  rw [same, fixed_program] at run
  exact run

theorem prepared (borrowed : CallLowering.BorrowedNone) (cloned : CallLowering.ClonedNone)
    (rangeClone : CallInstructions.RangeCloned) (asRef : CallInstructions.AsRefNone) : Checks.prepared := by
  intro take lib unset signal heap p i a xs r l call limits cost
  obtain ⟨ctx, made, _, checked⟩ := fresh unset signal heap
  have full := context borrowed cloned rangeClone asRef take lib p i a ctx xs false r l call checked limits cost
  have evaluate : Program.evaluate_prepared p a = Program.evaluate_with_context p (some a) ctx := by
    simp only [Program.evaluate_prepared, made, Std.bind_ok]
  cases admission : guardLimit r l limits.steps false false with
  | some d =>
    have refused : Program.evaluate_prepared p a = .ok (.Err (.Diagnostic (mark i.source.source_id d))) := by
      rw [evaluate]
      simpa only [admission] using full
    exact ⟨refused, ((projections p).2 a).2.2 _ refused⟩
  | none =>
    have done : Full xs (Program.evaluate_prepared p a) := by
      rw [evaluate]
      simpa only [admission] using full
    obtain ⟨n, result, run⟩ := done
    exact ⟨n, result, run, ((projections p).2 a).1 _ run⟩

end
end Feelite.ProgramCount

#print axioms Feelite.ProgramCount.observed
#print axioms Feelite.ProgramCount.context
#print axioms Feelite.ProgramCount.prepared
