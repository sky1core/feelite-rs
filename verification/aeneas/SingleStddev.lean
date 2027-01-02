import CProgramEntry
import SingleAggregate
import StddevDispatch
import CallLowering
import Batteries.Tactic.OpenPrivate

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
open PowerBudgetExtract.eval.state (Evaluation)
open AggregateSum (Guarded WithSteps)
open AggregateRun (RefusesOne OneSteps)
open private cancelled_one from AggregateSum

noncomputable section

def result : Output := fun _ _ v => v = .Null

def Checks.short : Prop :=
  ∀ (s : Evaluation) (p : Program) (op : Str) (a : Number),
    ∃ v, StackExtract.eval.builtin_aggregate.evaluate s (.Numeric .Stddev (single a)) p.program.origin.span op =
      .ok (.Ok v, s) ∧ result p (stored a) v ∧
        OutcomeCall.eval.publication.validate v p.program.origin.span op = .ok (.Ok ())

theorem short : Checks.short := by
  intro s p op a
  have run := StddevDispatch.short s (single a) p.program.origin.span op
    (show (single a).val.length < 2 by simp [single])
  refine ⟨.Null, run, rfl, ?_⟩
  simp only [OutcomeCall.eval.publication.validate, PublicationExtract.eval.publication.validate,
    PublicationExtract.value.Value.numeric_domain, Std.bind_ok]

private theorem returned {α : Type} {condition : Prop} {run : Result α} {reply : α}
    {post : α → Prop} (eq : run = .ok reply) (checked : post reply) : Run condition run post :=
  ⟨fun _ h => (Result.ok_injective (eq.symm.trans h)) ▸ checked, fun _ => ⟨reply, eq⟩⟩

def Checks.observed : Prop :=
  SlotsTake → ProgramSum.Contracts → OneFold →
  ∀ (p : Program) (i : Inputs p) (ctx : EvaluationContext)
    (e l : Expr) (a : Number) (polls : Polls) (x y : Bool),
    LinearProgram.lower ⟨e, alloc.vec.Vec.new _⟩ = .ok p.program →
    e.kind = .Builtin (builtin .Stddev) (unaryArgs l) → l.kind = .Number a →
    polls 0#u32 ctx = .ok x → (x = false → polls 1#u32 ctx = .ok y) →
    let out := Program.evaluate_with_context.observed polls p none ctx
    ∃ limits, limitsOf p.environment = .ok limits ∧
      Guarded (RefusesOne polls (start i ctx limits) limits.steps e l (builtin .Stddev) a)
        (AggregateRun.EntersOne polls (start i ctx limits) limits.steps)
        i.source.source_id out
        ((IsNarrow a ∨ WideReads) →
          Run (ConstantReturns p.program.constants.val 0) out (fun r => Full result p a (.ok r)))

theorem observed (borrowed : CallLowering.BorrowedNone) (cloned : CallLowering.ClonedNone)
    (rangeClone : CallInstructions.RangeCloned) (asRef : CallInstructions.AsRefNone) : Checks.observed := by
  intro take c fold p i ctx e l a polls x y compiled shape lhs first second
  obtain ⟨limits, cost⟩ := limits_available p.environment
  let s := start i ctx limits
  let fn := builtin .Stddev
  let op := CallLowering.builtinName fn
  have programTake := program_take_of_slots take
  refine ⟨limits, cost, ?_⟩
  rcases AggregateRun.observe_one_guards c.text polls s limits.steps e l fn a x y first second
    with cancelled | ⟨d, limited⟩ | ⟨hx, hy, afterLoad, afterCall, loadPaid, callPaid⟩
  · exact .inl ⟨cancelled, cancelled_one borrowed cloned c.library programTake p i ctx limits cost e l fn a
      polls compiled shape lhs cancelled⟩
  · exact .inr (.inl ⟨d, limited, AggregatePublic.refused_one borrowed cloned c.library programTake p i ctx limits
      cost e l fn a polls compiled shape lhs d limited⟩)
  · refine .inr (.inr ⟨AggregateRun.enters_one first second hx hy ⟨afterLoad, afterCall, loadPaid, callPaid⟩, ?_⟩)
    intro reads
    obtain ⟨_, origin⟩ := AggregateSum.one_origin borrowed cloned c.library p e l fn a compiled shape lhs
    obtain ⟨v, _, correct, valid⟩ := short s p op a
    change v = .Null at correct
    subst v
    have computed : StddevDispatch.compute s.wide_slots (single a) s.automatic_scale e.span op =
        .ok (.Ok .Null, s.wide_slots) := by
      simp only [StddevDispatch.compute, show (single a).val.length < 2 by simp [single], ↓reduceIte]
    have call := AggregateSum.compute_one StddevDispatch.selected_dispatch c.dispatch fold s e.span op a
      (.Ok .Null) s.wide_slots reads computed
    have same : {s with wide_slots := s.wide_slots} = s := by cases s; rfl
    have run := AggregatePublic.observe_one borrowed cloned rangeClone asRef c.library p i ctx limits
      e l fn a afterLoad afterCall loadPaid callPaid compiled shape lhs polls x y first second
      (.Ok .Null) s (fun _ _ => by
        change StackExtract.eval.eval_builtin_values s e.span fn op ⟨single a, 4#u8, none⟩ = _
        simpa only [same] using call)
    simp only [hx, hy, Bool.false_or, Bool.false_eq_true, ↓reduceIte] at run
    exact returned (AggregatePublic.accepted programTake cost run rfl origin valid) ⟨.Null, rfl, rfl⟩

def Checks.context : Prop :=
  SlotsTake → ProgramSum.Contracts → OneFold →
  ∀ (p : Program) (i : Inputs p) (ctx : EvaluationContext) (e l : Expr) (a : Number) (reply : Bool),
    LinearProgram.lower ⟨e, alloc.vec.Vec.new _⟩ = .ok p.program →
    e.kind = .Builtin (builtin .Stddev) (unaryArgs l) → l.kind = .Number a →
    EvaluationContext.is_cancelled ctx = .ok reply →
    let out := Program.evaluate_with_context p none ctx
    ∃ limits, limitsOf p.environment = .ok limits ∧
      Guarded (RefusesOne Polls.fixed (start i ctx limits) limits.steps e l (builtin .Stddev) a)
        (AggregateRun.EntersOne Polls.fixed (start i ctx limits) limits.steps)
        i.source.source_id out
        ((IsNarrow a ∨ WideReads) →
          Run (ConstantReturns p.program.constants.val 0) out (fun r => Full result p a (.ok r)))

theorem context (borrowed : CallLowering.BorrowedNone) (cloned : CallLowering.ClonedNone)
    (rangeClone : CallInstructions.RangeCloned) (asRef : CallInstructions.AsRefNone) : Checks.context := by
  intro take c fold p i ctx e l a reply compiled shape lhs poll
  obtain ⟨limits, cost, run⟩ := observed borrowed cloned rangeClone asRef take c fold p i ctx e l a
    Polls.fixed reply reply compiled shape lhs poll (fun _ => poll)
  rw [ProgramProof.fixed_program] at run
  exact ⟨limits, cost, run⟩

def Checks.basic : Prop :=
  SlotsTake → ProgramSum.Contracts → OneFold →
  Unset → Viewed (none : Option CancellationSignal) → (∃ a, DefaultStorage = .ok a) →
  ∀ (p : Program) (i : Inputs p) (e l : Expr) (a : Number),
    LinearProgram.lower ⟨e, alloc.vec.Vec.new _⟩ = .ok p.program →
    e.kind = .Builtin (builtin .Stddev) (unaryArgs l) → l.kind = .Number a →
    WithSteps p OneSteps (IsNarrow a ∨ WideReads) →
    ∃ ctx limits, EvaluationContext.new = .ok ctx ∧ limitsOf p.environment = .ok limits ∧
      Projects (Program.evaluate p) (Program.evaluate_value p) ∧
      Guarded (RefusesOne Polls.fixed (start i ctx limits) limits.steps e l (builtin .Stddev) a)
        (AggregateRun.EntersOne Polls.fixed (start i ctx limits) limits.steps)
        i.source.source_id (Program.evaluate p)
        (Run (ConstantReturns p.program.constants.val 0) (Program.evaluate p)
          (fun r => Full result p a (.ok r)) ∧
        Run (ConstantReturns p.program.constants.val 0) (Program.evaluate_value p)
          (fun r => r = .Ok .Null))

theorem basic (borrowed : CallLowering.BorrowedNone) (cloned : CallLowering.ClonedNone)
    (rangeClone : CallInstructions.RangeCloned) (asRef : CallInstructions.AsRefNone) : Checks.basic := by
  intro take c fold unset viewed heap p i e l a compiled shape lhs reads
  obtain ⟨ctx, created, _, poll⟩ := ProgramProof.fresh unset viewed heap
  obtain ⟨limits, cost, execution⟩ := context borrowed cloned rangeClone asRef take c fold p i ctx e l a
    false compiled shape lhs poll
  have eq : Program.evaluate p = Program.evaluate_with_context p none ctx := by
    simp only [Program.evaluate, created, Std.bind_ok]
  rw [← eq] at execution
  refine ⟨ctx, limits, created, cost, ProgramProof.value_only p, ?_⟩
  rcases execution with cancelled | limited | ⟨entered, full⟩
  · exact .inl cancelled
  · exact .inr (.inl limited)
  have evaluated := full (reads limits cost entered.2.2)
  refine .inr (.inr ⟨entered, ?_⟩)
  have value_only out (run : Program.evaluate p = .ok out) :
      Program.evaluate_value p = .ok (.Ok .Null) := by
    obtain ⟨v, correct, value⟩ := evaluated.1 out run
    change v = .Null at correct
    subst v
    exact (ProgramProof.value_only p).1 _ (run.trans value)
  refine ⟨evaluated, ?_, ?_⟩
  · intro value run
    have projected := run
    unfold Program.evaluate_value at projected
    obtain ⟨out, evaluation, _⟩ := NumberStorageProof.bind_returned projected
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
