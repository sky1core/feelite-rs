import RestatementView
import RankPair
import AggregateRank
import RangeDiagnostic
import AggregateSum
import AggregatePublic
import CallLowering
import ProgramSource
import Batteries.Tactic.OpenPrivate

namespace Feelite.RankEvaluation

open Aeneas Aeneas.Std RestatementView
open BoundarySpec (Span)
open feelite.number (Number)
open PowerBudgetExtract (Polls)
open PowerBudgetExtract.eval.state (Evaluation)
open OutcomeCall.«syntax».ast (Expr)
open OperandCall.value (Value)
open ProgramExtract
open program (Program)
open evaluation_context (EvaluationContext CancellationSignal)
open ProgramProof
open CallLowering (binaryArgs builtinName)
open LinearAggregateExtract.eval.linear (LinearProgram)
open OutcomeCall.«syntax».names (Aggregate)
open RankPair (Ready Answer builtin returns SortReads)
open RankPublication (Contains)
open AggregateSum (Guarded WithSteps)
open AggregateRun (TwoSteps)
open AggregateRun (RefusesTwo)
open environment (EvaluationLimits)
open private cancelled_two from AggregateSum
open feelite.diagnostic (Diagnostic)
open LinearAggregateExtract.eval.source_eval (evaluate)

noncomputable section

def Published (v : Value) (xs : List Number) (op : Str) (p : Program) (i : Inputs p)
    (accept : Value → Prop) (reject : Diagnostic → Prop) : Prop :=
  match xs.findSome? ModeLayout.error with
  | none => accept v
  | some why =>
    Explains xs why ∧ ∃ d, RangeReport d op i.source.source_id p.program.origin.span why ∧ reject d

def Full (selected : Value → List Number → Prop) (p : Program) (i : Inputs p) (op : Str) (out : Returned) : Prop :=
  ∃ v xs, selected v xs ∧ Published v xs op p i
    (fun y => out = .ok (.Ok (.Value y))) (fun d => out = .ok (.Ok (.NullWithError d)))

def Both (selected : Value → List Number → Prop) (p : Program) (i : Inputs p) (op : Str) : Prop :=
  ∃ v xs, selected v xs ∧ Published v xs op p i
    (fun y => Program.evaluate p = .ok (.Ok (.Value y)) ∧ Program.evaluate_value p = .ok (.Ok y))
    (fun d => Program.evaluate p = .ok (.Ok (.NullWithError d)) ∧
      Program.evaluate_value p = .ok (.Err (.Diagnostic d)))


def MemoryRefused (inputs : List Number) (kind : Aggregate) (memory : Usize) (id : Label)
    (span : Span) (op : Str) (out : Returned) : Prop :=
  RankPair.RefusesMode inputs kind memory ∧
    out = .ok (.Err (.Diagnostic (mark id (ModeLayout.memoryDiagnostic span op))))

def ResultOf (kind : Aggregate) (p : Program) (i : Inputs p) (memory : Usize) (span : Span) (op : Str)
    (a b : Number) (out : Returned) : Prop :=
  Full (RankPair.Selection [a, b] kind memory) p i op out ∨
    MemoryRefused [a, b] kind memory i.source.source_id span op out

def Checks.observed : Prop :=
  ProgramSum.Contracts → SumReader.Filter → ∀ (kind : Aggregate), Ready kind →
  ∀ (p : Program) (i : Inputs p) (ctx : EvaluationContext)
    (e l r : Expr) (a b : Number) (polls : Polls) (x y z : Bool),
    LinearProgram.lower ⟨e, alloc.vec.Vec.new _⟩ = .ok p.program →
    e.kind = .Builtin (builtin kind) (binaryArgs l r) →
    l.kind = .Number a → r.kind = .Number b →
    polls 0#u32 ctx = .ok x → (x = false → polls 1#u32 ctx = .ok y) →
    (x = false → y = false → polls 2#u32 ctx = .ok z) →
    (x = false → y = false → z = false → WithSteps p TwoSteps (SortReads kind ∧
      (IsNarrow a ∧ IsNarrow b ∨ WideReads ∧ WideCopyValue))) →
    let out := Program.evaluate_with_context.observed polls p none ctx
    ∃ limits, limitsOf p.environment = .ok limits ∧
      Guarded (RefusesTwo polls (start i ctx limits) limits.steps e l r (builtin kind) a b)
        (AggregateRun.EntersTwo polls (start i ctx limits) limits.steps)
        i.source.source_id out
        (Run (ConstantReturns p 0 ∧ ConstantReturns p 1 ∧ returns [a, b] kind) out
          (fun r => ResultOf kind p i limits.memory_bytes e.span (builtinName (builtin kind)) a b (.ok r)))

def Checks.context : Prop :=
  ProgramSum.Contracts → SumReader.Filter → ∀ (kind : Aggregate), Ready kind →
  ∀ (p : Program) (i : Inputs p) (ctx : EvaluationContext) (reply : Bool)
    (e l r : Expr) (a b : Number),
    LinearProgram.lower ⟨e, alloc.vec.Vec.new _⟩ = .ok p.program →
    e.kind = .Builtin (builtin kind) (binaryArgs l r) →
    l.kind = .Number a → r.kind = .Number b →
    EvaluationContext.is_cancelled ctx = .ok reply →
    (reply = false → WithSteps p TwoSteps (SortReads kind ∧ (IsNarrow a ∧ IsNarrow b ∨ WideReads ∧ WideCopyValue))) →
    let out := Program.evaluate_with_context p none ctx
    ∃ limits, limitsOf p.environment = .ok limits ∧
      Guarded (RefusesTwo Polls.fixed (start i ctx limits) limits.steps e l r (builtin kind) a b)
        (AggregateRun.EntersTwo Polls.fixed (start i ctx limits) limits.steps)
        i.source.source_id out
        (Run (ConstantReturns p 0 ∧ ConstantReturns p 1 ∧ returns [a, b] kind) out
          (fun r => ResultOf kind p i limits.memory_bytes e.span (builtinName (builtin kind)) a b (.ok r)))

def Checks.basic : Prop :=
  ProgramSum.Contracts → SumReader.Filter → ∀ (kind : Aggregate), Ready kind →
  Unset → Viewed (none : Option CancellationSignal) → (∃ a, DefaultStorage = .ok a) →
  ∀ (p : Program) (i : Inputs p) (e l r : Expr) (a b : Number),
    LinearProgram.lower ⟨e, alloc.vec.Vec.new _⟩ = .ok p.program →
    e.kind = .Builtin (builtin kind) (binaryArgs l r) →
    l.kind = .Number a → r.kind = .Number b →
    WithSteps p TwoSteps (SortReads kind ∧ (IsNarrow a ∧ IsNarrow b ∨ WideReads ∧ WideCopyValue)) →
    let op := builtinName (builtin kind)
    let canReturn := ConstantReturns p 0 ∧ ConstantReturns p 1 ∧ returns [a, b] kind
    ∃ ctx limits, EvaluationContext.new = .ok ctx ∧ limitsOf p.environment = .ok limits ∧
      Projects (Program.evaluate p) (Program.evaluate_value p) ∧
      Guarded (RefusesTwo Polls.fixed (start i ctx limits) limits.steps e l r (builtin kind) a b)
        (AggregateRun.EntersTwo Polls.fixed (start i ctx limits) limits.steps)
        i.source.source_id (Program.evaluate p)
        (Run canReturn (Program.evaluate p) (fun r => ResultOf kind p i limits.memory_bytes e.span op a b (.ok r)) ∧
          Run canReturn (Program.evaluate_value p)
            (fun r =>
              (∃ v xs, RankPair.Selection [a, b] kind limits.memory_bytes v xs ∧
                Published v xs op p i (fun y => r = .Ok y) (fun d => r = .Err (.Diagnostic d))) ∨
              (MemoryRefused [a, b] kind limits.memory_bytes i.source.source_id e.span op (Program.evaluate p) ∧
                r = .Err (.Runtime (.Diagnostic (mark i.source.source_id (ModeLayout.memoryDiagnostic e.span op)))))) ∧
          (((∃ r, Program.evaluate p = .ok r) → (∃ r, Program.evaluate_value p = .ok r) →
            Both (RankPair.Selection [a, b] kind limits.memory_bytes) p i op ∨ MemoryRefused [a, b] kind limits.memory_bytes i.source.source_id e.span op (Program.evaluate p))))

theorem delivered (take : ProgramTake) (c : ProgramSum.Contracts) (p : Program) (i : Inputs p)
    (ctx : EvaluationContext) (polls : Polls) (limits : EvaluationLimits) (cost : limitsOf p.environment = .ok limits)
    (state : Evaluation) (clean : state.warnings.val = []) (op : Str)
    (origin : p.program.origin.operation.text p.program = .ok op)
    (selected : Value → List Number → Prop)
    (v : Value) (xs : List Number) (chosen : selected v xs) (content : Contains v xs)
    (reads : ∀ k, v = .Number k → IsNarrow k ∨ WideReads)
    (run : evaluate.answer.observed polls (start i ctx limits) p.program limits.steps = .ok (.Ok v, state)) :
    Full selected p i op (Program.evaluate_with_context.observed polls p none ctx) := by
  exact ⟨v, xs, chosen, AggregateRank.delivered take c.dispatch p i ctx polls limits cost state clean
    op origin v xs content reads run⟩

theorem both {selected : Value → List Number → Prop} {p : Program} {i : Inputs p} {op : Str}
    (result : Full selected p i op (Program.evaluate p)) : Both selected p i op := by
  obtain ⟨v, xs, chosen, full⟩ := result
  refine ⟨v, xs, chosen, ?_⟩
  unfold Published at full ⊢
  cases h : xs.findSome? ModeLayout.error with
  | none => rw [h] at full; exact ⟨full, (value_only p).1 _ full⟩
  | some why =>
    rw [h] at full
    obtain ⟨truth, d, fields, out⟩ := full
    exact ⟨truth, d, fields, out, (value_only p).2.1 d out⟩

theorem observed (take : ProgramTake)
    (borrowed : CallLowering.BorrowedNone) (cloned : CallLowering.ClonedNone)
    (rangeClone : CallInstructions.RangeCloned) (asRef : CallInstructions.AsRefNone) : Checks.observed := by
  intro c filter kind ready p i ctx e l r a b polls x y z
    compiled shape lhs rhs first second third inputs
  obtain ⟨limits, cost⟩ := limits_available p.environment
  let s := start i ctx limits
  let op := builtinName (builtin kind)
  refine ⟨limits, cost, ?_⟩
  rcases AggregateRun.observe_two_guards c.text polls s limits.steps e l r (builtin kind) a b x y z
    first second third with stopped | ⟨d, limited⟩ | ⟨hx, hy, hz, afterLeft, afterRight, afterCall, payL, payR, payC⟩
  · exact .inl ⟨stopped, cancelled_two borrowed cloned c.library take p i ctx limits cost e l r
      (builtin kind) a b polls compiled shape lhs rhs stopped⟩
  · exact .inr (.inl ⟨d, limited, AggregatePublic.refused_two borrowed cloned c.library take p i ctx limits
      cost e l r (builtin kind) a b polls compiled shape lhs rhs d limited⟩)
  · refine .inr (.inr ⟨AggregateRun.enters_two first second third hx hy hz ⟨afterLeft, afterRight, afterCall, payL, payR, payC⟩, ?_⟩)
    obtain ⟨sortReads, reads⟩ := inputs hx hy hz limits cost ⟨afterLeft, afterRight, afterCall, payL, payR, payC⟩
    have ranked := RankPair.calculated c filter kind ready s e.span op a b sortReads reads
    obtain ⟨⟨out, next⟩, call⟩ := ranked.2 (fun _ _ _ n _ => by
      cases n with
      | Narrow _ => exact True.intro
      | Wide w => exact c.library.copyReturns w)
    obtain ⟨state, route⟩ := RankPair.delivery (ranked.1 _ call)
    have run := AggregatePublic.observe_two borrowed cloned rangeClone asRef c.library p i ctx limits e l r
      (builtin kind) a b afterLeft afterRight afterCall payL payR payC compiled shape lhs rhs polls x y z
      first second third out next (fun _ _ _ => call)
    simp only [hx, hy, hz, Bool.false_or, Bool.false_eq_true, ↓reduceIte] at run
    rcases route with published | rejected
    · obtain ⟨item, xs, chosen, eq⟩ := published
      change out = .Ok item at eq
      subst out
      obtain ⟨_, origin⟩ := AggregateSum.pair_origin borrowed cloned c.library p e l r
        (builtin kind) a b compiled shape lhs rhs
      have itemReads : ∀ k, item = .Number k → IsNarrow k ∨ WideReads := by
        intro k eq
        cases chosen.1 with
        | extrema best =>
          obtain ⟨before, after, split, _, _⟩ := best
          have mem : k ∈ [a, b] := by
            cases eq
            rw [split]
            simp
          rcases reads with narrow | wide
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
            rcases mem with rfl | rfl
            · exact Or.inl narrow.1
            · exact Or.inl narrow.2
          · exact Or.inr wide.1
        | mode _ _ => cases eq
      have clean : next.warnings.val = [] := by
        rw [congrArg (fun s : Evaluation => s.warnings) state]
        rfl
      have full := delivered take c p i ctx polls limits cost next clean op origin _ item xs chosen
        (RankPair.contains chosen.1) itemReads run
      constructor
      · intro result returned
        rw [returned] at full
        exact .inl full
      · intro _
        obtain ⟨v, xs, _, result⟩ := full
        unfold Published at result
        split at result
        · exact ⟨_, result⟩
        · obtain ⟨_, d, _, returned⟩ := result
          exact ⟨_, returned⟩
    · obtain ⟨mode, eq⟩ := rejected
      change out = .Err (.Failure (ModeLayout.memoryDiagnostic e.span op)) at eq
      rw [eq] at run
      have output := AggregatePublic.diagnostic take cost run
      exact ⟨fun r returned => .inr ⟨mode, returned.symm.trans output⟩, fun _ => ⟨_, output⟩⟩

private theorem context_of_observed (checked : Checks.observed) : Checks.context := by
  intro c filter kind ready p i ctx reply e l r a b compiled root lhs rhs polled reads
  obtain ⟨limits, cost, run⟩ := checked c filter kind ready p i ctx e l r a b Polls.fixed reply reply reply
    compiled root lhs rhs polled (fun _ => polled) (fun _ _ => polled) (fun h _ _ => reads h)
  rw [fixed_program] at run
  exact ⟨limits, cost, run⟩

private theorem basic_of_context (checked : Checks.context) : Checks.basic := by
  intro c filter kind ready unset viewed heap p i e l r a b
    compiled root lhs rhs inputs
  obtain ⟨ctx, made, _, polled⟩ := fresh unset viewed heap
  obtain ⟨limits, cost, result⟩ := checked c filter kind ready p i ctx false e l r a b compiled root lhs rhs polled
    (fun _ => inputs)
  have evaluated : Program.evaluate p = Program.evaluate_with_context p none ctx := by
    simp only [Program.evaluate, made, Std.bind_ok]
  rw [← evaluated] at result
  refine ⟨ctx, limits, made, cost, value_only p, ?_⟩
  rcases result with cancelled | limited | ⟨entered, run⟩
  · exact .inl cancelled
  · exact .inr (.inl limited)
  refine .inr (.inr ⟨entered, run, ⟨?_, ?_⟩, ?_⟩)
  · intro r returned
    have projection := returned
    unfold Program.evaluate_value at projection
    obtain ⟨x, actual, _⟩ := NumberStorageProof.bind_returned projection
    have full : ResultOf kind p i limits.memory_bytes e.span (builtinName (builtin kind)) a b (.ok x) := run.1 x actual
    rw [← actual] at full
    rcases full with full | refused
    · obtain ⟨v, xs, chosen, report⟩ := both full
      refine .inl ⟨v, xs, chosen, ?_⟩
      unfold Published at report ⊢
      cases domain : xs.findSome? ModeLayout.error with
      | none =>
        rw [domain] at report
        exact Result.ok_injective (returned.symm.trans report.2)
      | some why =>
        rw [domain] at report
        obtain ⟨truth, d, fields, _, no⟩ := report
        exact ⟨truth, d, fields, Result.ok_injective (returned.symm.trans no)⟩
    · have projected := (value_only p).2.2 _ refused.2
      exact .inr ⟨refused, Result.ok_injective (returned.symm.trans projected)⟩
  · intro ready
    obtain ⟨r, actual⟩ := run.2 ready
    have full : ResultOf kind p i limits.memory_bytes e.span (builtinName (builtin kind)) a b (.ok r) := run.1 r actual
    rw [← actual] at full
    rcases full with full | refused
    · obtain ⟨_, xs, _, report⟩ := both full
      unfold Published at report
      split at report
      · exact ⟨_, report.2⟩
      · obtain ⟨_, _, _, _, no⟩ := report
        exact ⟨_, no⟩
    · exact ⟨_, (value_only p).2.2 _ refused.2⟩
  · rintro ⟨r, returned⟩ _
    have full : ResultOf kind p i limits.memory_bytes e.span (builtinName (builtin kind)) a b (.ok r) := run.1 r returned
    rw [← returned] at full
    exact full.imp_left both

theorem context (take : ProgramTake)
    (borrowed : CallLowering.BorrowedNone) (cloned : CallLowering.ClonedNone)
    (rangeClone : CallInstructions.RangeCloned) (asRef : CallInstructions.AsRefNone) : Checks.context :=
  context_of_observed (observed take borrowed cloned rangeClone asRef)

theorem basic (take : ProgramTake)
    (borrowed : CallLowering.BorrowedNone) (cloned : CallLowering.ClonedNone)
    (rangeClone : CallInstructions.RangeCloned) (asRef : CallInstructions.AsRefNone) : Checks.basic :=
  basic_of_context (context take borrowed cloned rangeClone asRef)

end
end Feelite.RankEvaluation
