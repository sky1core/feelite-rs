import CProgramEntry
import SingleAggregate
import StddevDispatch
import CallLowering

namespace Feelite.SingleStddev

open Aeneas Aeneas.Std
open BoundarySpec (Number Span)
open SingleAggregate (Output Full)
open SumCost (single OneFold builtin)
open CallLowering (unaryArgs)
open ProgramExtract
open program (Program)
open evaluation_context (EvaluationContext CancellationSignal)
open ProgramProof hiding ConstantReturns
open PowerBudgetExtract (Polls)
open LinearAggregateExtract.eval.linear (LinearProgram)
open OutcomeCall.«syntax».ast (Expr)
open ProgramProof (SlotsTake)
open CProgramEntry (ConstantReturns)
open RestatementView (IsNarrow WideReads Run stored)
open feelite.number (WideSlots)

noncomputable section

def result : Output := fun _ _ v => v = .Null

def Checks.short : Prop :=
  ∀ (slots : WideSlots) (p : Program) (op : Str) (a : Number),
    ∃ v, StddevDispatch.compute slots (single a) (scaleOf p.environment) p.program.origin.span op =
      .ok (.Ok v, slots) ∧ result p (stored a) v ∧
        OutcomeCall.eval.publication.validate v p.program.origin.span op = .ok (.Ok ())

theorem short : Checks.short := by
  intro slots p op a
  have run := StddevDispatch.short slots (single a) (scaleOf p.environment) p.program.origin.span op
    (show (single a).val.length < 2 by simp [single])
  rw [StddevDispatch.selection] at run
  refine ⟨.Null, run, rfl, ?_⟩
  simp only [OutcomeCall.eval.publication.validate, PublicationExtract.eval.publication.validate,
    PublicationExtract.value.Value.numeric_domain, Std.bind_ok]

private theorem returned {α : Type} {condition : Prop} {run : Result α} {reply : α}
    {post : α → Prop} (eq : run = .ok reply) (checked : post reply) : Run condition run post :=
  ⟨fun _ h => (Result.ok_injective (eq.symm.trans h)) ▸ checked, fun _ => ⟨reply, eq⟩⟩

def Checks.observed : Prop :=
  SlotsTake → ProgramSum.Contracts → OneFold →
  ∀ (p : Program) (_i : Inputs p) (ctx : EvaluationContext)
    (e l : Expr) (a : Number) (polls : Polls) (x y : Bool),
    LinearProgram.lower e = .ok p.program →
    e.kind = .Builtin (builtin .Stddev) (unaryArgs l) → l.kind = .Number a →
    polls 0#u32 ctx = .ok x → (x = false → polls 1#u32 ctx = .ok y) →
    let out := Program.evaluate_with_context.observed polls p none ctx
    (x = true → out = .ok (.Err .Cancelled)) ∧
    (x = false → y = true →
      Run (ConstantReturns p.program.constants.val 0) out (· = .Err .Cancelled)) ∧
    (x = false → y = false → (IsNarrow a ∨ WideReads) →
      Run (ConstantReturns p.program.constants.val 0) out (fun r => Full result p a (.ok r)))

theorem observed (borrowed : CallLowering.BorrowedNone) (cloned : CallLowering.ClonedNone)
    (rangeClone : CallInstructions.RangeCloned) (asRef : CallInstructions.AsRefNone) : Checks.observed := by
  intro take c fold p i ctx e l a polls x y compiled shape lhs first second
  dsimp only
  have cancelled (stop : (x || y) = true) :
      Program.evaluate_with_context.observed polls p none ctx = .ok (.Err .Cancelled) := by
    obtain ⟨units, cost⟩ := ProgramProof.units
    have computed := AggregatePublic.observe_one borrowed cloned rangeClone asRef c.library
      p i ctx units e l (builtin .Stddev) a compiled shape lhs polls x y first second
      (.Ok .Null) (ProgramProof.start i ctx units) (fun hx hy => by rw [hx, hy] at stop; contradiction)
    rw [ite_eq_left stop] at computed
    exact AggregatePublic.cancelled (ProgramProof.program_take_of_slots take) cost computed
  refine ⟨fun hx => cancelled (by simp [hx]), ?_, ?_⟩
  · intro hx hy
    exact returned (cancelled (by simp [hx, hy])) rfl
  · rintro rfl rfl reads
    obtain ⟨v, run, correct, valid⟩ := short emptyWideSlots p (CallLowering.builtinName (builtin .Stddev)) a
    have execution := AggregateSum.numeric_one_observed borrowed cloned rangeClone asRef c.library
      (ProgramProof.program_take_of_slots take) StddevDispatch.selected_dispatch c.dispatch fold p i ctx e l a polls false false
      v compiled shape lhs first second (fun _ _ => reads) run valid
    exact returned execution ⟨v, correct, rfl⟩

def Checks.context : Prop :=
  SlotsTake → ProgramSum.Contracts → OneFold →
  ∀ (p : Program) (_i : Inputs p) (ctx : EvaluationContext) (e l : Expr) (a : Number) (reply : Bool),
    LinearProgram.lower e = .ok p.program →
    e.kind = .Builtin (builtin .Stddev) (unaryArgs l) → l.kind = .Number a →
    EvaluationContext.is_cancelled ctx = .ok reply →
    let out := Program.evaluate_with_context p none ctx
    (reply = true → out = .ok (.Err .Cancelled)) ∧
    (reply = false → (IsNarrow a ∨ WideReads) →
      Run (ConstantReturns p.program.constants.val 0) out (fun r => Full result p a (.ok r)))

theorem context (borrowed : CallLowering.BorrowedNone) (cloned : CallLowering.ClonedNone)
    (rangeClone : CallInstructions.RangeCloned) (asRef : CallInstructions.AsRefNone) : Checks.context := by
  intro take c fold p i ctx e l a reply compiled shape lhs poll
  have run := observed borrowed cloned rangeClone asRef take c fold p i ctx e l a
    Polls.fixed reply reply compiled shape lhs poll (fun _ => poll)
  dsimp only at run
  rw [ProgramProof.fixed_program] at run
  exact ⟨run.1, fun active => run.2.2 active active⟩

def Checks.basic : Prop :=
  SlotsTake → ProgramSum.Contracts → OneFold →
  Unset → Viewed (none : Option CancellationSignal) → (∃ a, DefaultStorage = .ok a) →
  ∀ (p : Program) (_i : Inputs p) (e l : Expr) (a : Number),
    LinearProgram.lower e = .ok p.program →
    e.kind = .Builtin (builtin .Stddev) (unaryArgs l) → l.kind = .Number a →
    (IsNarrow a ∨ WideReads) →
    Run (ConstantReturns p.program.constants.val 0) (Program.evaluate p)
      (fun r => Full result p a (.ok r)) ∧
    Run (ConstantReturns p.program.constants.val 0) (Program.evaluate_value p)
      (fun r => r = .Ok .Null)

theorem basic (borrowed : CallLowering.BorrowedNone) (cloned : CallLowering.ClonedNone)
    (rangeClone : CallInstructions.RangeCloned) (asRef : CallInstructions.AsRefNone) : Checks.basic := by
  intro take c fold unset viewed heap p i e l a compiled shape lhs reads
  obtain ⟨ctx, created, _, poll⟩ := ProgramProof.fresh unset viewed heap
  have evaluated : Run (ConstantReturns p.program.constants.val 0) (Program.evaluate p)
      (fun r => Full result p a (.ok r)) := by
    simp only [Program.evaluate, created, Std.bind_ok]
    exact (context borrowed cloned rangeClone asRef take c fold p i ctx e l a false compiled shape lhs poll).2
      rfl reads
  have value_only out (run : Program.evaluate p = .ok out) :
      Program.evaluate_value p = .ok (.Ok .Null) := by
    obtain ⟨v, correct, value⟩ := evaluated.1 out run
    change v = .Null at correct
    subst v
    exact (ProgramProof.value_only p).1 _ (run.trans value)
  refine ⟨evaluated, ?_, ?_⟩
  · intro value run
    unfold Program.evaluate_value at run
    obtain ⟨out, evaluation, _⟩ := NumberStorageProof.bind_returned run
    exact Result.ok_injective (run.symm.trans (value_only out evaluation))
  · intro constants
    obtain ⟨out, run⟩ := evaluated.2 constants
    exact ⟨.Ok .Null, value_only out run⟩

end
end Feelite.SingleStddev

#print axioms Feelite.SingleStddev.short
#print axioms Feelite.SingleStddev.observed
#print axioms Feelite.SingleStddev.context
#print axioms Feelite.SingleStddev.basic
