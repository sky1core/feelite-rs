import RestatementView
import RankPair
import AggregateRank
import RangeDiagnostic
import AggregateSum
import AggregatePublic
import CallLowering
import ProgramSource

namespace Feelite.RankEvaluation

open Aeneas Aeneas.Std RestatementView
open BoundarySpec (Span)
open feelite.number (Number)
open PowerBudgetExtract (Polls)
open PowerBudgetExtract.eval.state (Evaluation MAX_OPERATION_UNITS)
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


def Checks.observed : Prop :=
  ProgramSum.Contracts → SumReader.Filter → ∀ (kind : Aggregate), Ready kind →
  ∀ (p : Program) (i : Inputs p) (ctx : EvaluationContext)
    (e l r : Expr) (a b : Number) (polls : Polls) (x y z : Bool),
    LinearProgram.lower e = .ok p.program →
    e.kind = .Builtin (builtin kind) (binaryArgs l r) →
    l.kind = .Number a → r.kind = .Number b →
    polls 0#u32 ctx = .ok x → (x = false → polls 1#u32 ctx = .ok y) →
    (x = false → y = false → polls 2#u32 ctx = .ok z) →
    let out := Program.evaluate_with_context.observed polls p none ctx
    if x then out = .ok (.Err .Cancelled)
    else if y then Run (ConstantReturns p 0) out (· = .Err .Cancelled)
    else if z then Run (ConstantReturns p 0 ∧ ConstantReturns p 1) out (· = .Err .Cancelled)
    else SortReads kind → (IsNarrow a ∧ IsNarrow b ∨ WideReads ∧ WideCopyValue) →
      Run (ConstantReturns p 0 ∧ ConstantReturns p 1 ∧ returns [a, b] kind) out
        (fun r => Full (Answer [a, b] kind) p i (builtinName (builtin kind)) (.ok r))

def Checks.context : Prop :=
  ProgramSum.Contracts → SumReader.Filter → ∀ (kind : Aggregate), Ready kind →
  ∀ (p : Program) (i : Inputs p) (ctx : EvaluationContext) (reply : Bool)
    (e l r : Expr) (a b : Number),
    LinearProgram.lower e = .ok p.program →
    e.kind = .Builtin (builtin kind) (binaryArgs l r) →
    l.kind = .Number a → r.kind = .Number b →
    EvaluationContext.is_cancelled ctx = .ok reply →
    let out := Program.evaluate_with_context p none ctx
    if reply then out = .ok (.Err .Cancelled)
    else SortReads kind → (IsNarrow a ∧ IsNarrow b ∨ WideReads ∧ WideCopyValue) →
      Run (ConstantReturns p 0 ∧ ConstantReturns p 1 ∧ returns [a, b] kind) out
        (fun r => Full (Answer [a, b] kind) p i (builtinName (builtin kind)) (.ok r))

def Checks.basic : Prop :=
  ProgramSum.Contracts → SumReader.Filter → ∀ (kind : Aggregate), Ready kind →
  Unset → Viewed (none : Option CancellationSignal) → (∃ a, DefaultStorage = .ok a) →
  ∀ (p : Program) (i : Inputs p) (e l r : Expr) (a b : Number),
    LinearProgram.lower e = .ok p.program →
    e.kind = .Builtin (builtin kind) (binaryArgs l r) →
    l.kind = .Number a → r.kind = .Number b →
    SortReads kind → (IsNarrow a ∧ IsNarrow b ∨ WideReads ∧ WideCopyValue) →
    let op := builtinName (builtin kind)
    let canReturn := ConstantReturns p 0 ∧ ConstantReturns p 1 ∧ returns [a, b] kind
    Run canReturn (Program.evaluate p)
      (fun r => Full (Answer [a, b] kind) p i op (.ok r)) ∧
    Run canReturn (Program.evaluate_value p)
      (fun r => ∃ v xs, Answer [a, b] kind v xs ∧
        Published v xs op p i (fun y => r = .Ok y) (fun d => r = .Err (.Diagnostic d))) ∧
    ((∃ r, Program.evaluate p = .ok r) → (∃ r, Program.evaluate_value p = .ok r) →
      Both (Answer [a, b] kind) p i op)

theorem delivered (take : ProgramTake) (c : ProgramSum.Contracts) (p : Program) (i : Inputs p)
    (ctx : EvaluationContext) (polls : Polls) (n : Usize) (cost : MAX_OPERATION_UNITS = .ok n)
    (state : Evaluation) (clean : state.warnings.val = []) (op : Str)
    (origin : p.program.origin.operation.text p.program = .ok op)
    (selected : Value → List Number → Prop)
    (v : Value) (xs : List Number) (chosen : selected v xs) (content : Contains v xs)
    (reads : ∀ k, v = .Number k → IsNarrow k ∨ WideReads)
    (run : evaluate.answer.observed polls (start i ctx n) p.program = .ok (.Ok v, state)) :
    Full selected p i op (Program.evaluate_with_context.observed polls p none ctx) := by
  exact ⟨v, xs, chosen, AggregateRank.delivered take c.dispatch p i ctx polls n cost state clean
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

private theorem runEqual {α : Type} {ret : Prop} {out : Result α} {expected : α}
    (eq : out = .ok expected) : Run ret out (· = expected) :=
  ⟨fun _ returned => Result.ok_injective (returned.symm.trans eq), fun _ => ⟨expected, eq⟩⟩

theorem observed (take : ProgramTake)
    (borrowed : CallLowering.BorrowedNone) (cloned : CallLowering.ClonedNone)
    (rangeClone : CallInstructions.RangeCloned) (asRef : CallInstructions.AsRefNone) : Checks.observed := by
  intro c filter kind ready p i ctx e l r a b polls x y z
    compiled shape lhs rhs first second third
  dsimp only
  obtain ⟨n, cost⟩ := units
  let s := start i ctx n
  let op := builtinName (builtin kind)
  have stopped (cancelled : (x || y || z) = true) :
      Program.evaluate_with_context.observed polls p none ctx = .ok (.Err .Cancelled) := by
    have run := AggregatePublic.observe_two borrowed cloned rangeClone asRef c.library p i ctx n e l r
      (builtin kind) a b compiled shape lhs rhs polls x y z first second third (.Ok .Null) s
      (fun hx hy hz => by simp [hx, hy, hz] at cancelled)
    rw [ite_eq_left cancelled] at run
    exact AggregatePublic.cancelled take cost run
  cases x
  case true => exact stopped rfl
  case false =>
    cases y
    case true => exact runEqual (stopped rfl)
    case false =>
      cases z
      case true => exact runEqual (stopped rfl)
      case false =>
        intro sortReads reads
        have ranked := RankPair.calculated c filter kind ready s e.span op a b sortReads reads
        obtain ⟨out, call⟩ := ranked.2 (fun _ _ _ n _ => by
          cases n with
          | Narrow _ => exact True.intro
          | Wide w => exact c.library.copyReturns w)
        obtain ⟨item, xs, chosen, rfl⟩ := ranked.1 out call
        have run := AggregatePublic.observe_two borrowed cloned rangeClone asRef c.library p i ctx n e l r
          (builtin kind) a b compiled shape lhs rhs polls false false false first second third
          (.Ok item) s (fun _ _ _ => call)
        obtain ⟨span, origin⟩ := AggregateSum.pair_origin borrowed cloned c.library p e l r
          (builtin kind) a b compiled shape lhs rhs
        have itemReads : ∀ k, item = .Number k → IsNarrow k ∨ WideReads := by
          intro k eq
          cases chosen with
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
        have full := delivered take c p i ctx polls n cost s rfl op origin _ item xs chosen
          (RankPair.contains chosen) itemReads run
        constructor
        · intro result returned
          rw [returned] at full
          exact full
        · intro _
          obtain ⟨v, xs, _, result⟩ := full
          unfold Published at result
          split at result
          · exact ⟨_, result⟩
          · obtain ⟨_, d, _, returned⟩ := result
            exact ⟨_, returned⟩

private theorem context_of_observed (checked : Checks.observed) : Checks.context := by
  intro c filter kind ready p i ctx reply e l r a b
    compiled root lhs rhs polled
  have run := checked c filter kind ready p i ctx e l r
    a b Polls.fixed reply reply reply compiled root lhs rhs polled
      (fun _ => polled) (fun _ _ => polled)
  rw [fixed_program] at run
  cases reply <;> exact run

private theorem basic_of_context (checked : Checks.context) : Checks.basic := by
  intro c filter kind ready unset viewed heap p i e l r a b
    compiled root lhs rhs sortReads reads
  let op := builtinName (builtin kind)
  let canReturn := ConstantReturns p 0 ∧ ConstantReturns p 1 ∧ returns [a, b] kind
  obtain ⟨ctx, made, _, polled⟩ := fresh unset viewed heap
  have evaluated : Run canReturn (Program.evaluate p)
      (fun r => Full (Answer [a, b] kind) p i op (.ok r)) := by
    simp only [Program.evaluate, made, Std.bind_ok]
    exact checked c filter kind ready p i ctx false e l r a b
      compiled root lhs rhs polled sortReads reads
  have project (r) (run : Program.evaluate p = .ok r) :
      Both (Answer [a, b] kind) p i op := by
    obtain ⟨v, xs, chosen, result⟩ := evaluated.1 r run
    refine ⟨v, xs, chosen, ?_⟩
    unfold Published at result ⊢
    cases domain : xs.findSome? ModeLayout.error with
    | none =>
      rw [domain] at result
      have ok := run.trans result
      exact ⟨ok, (value_only p).1 _ ok⟩
    | some why =>
      rw [domain] at result
      obtain ⟨truth, d, fields, out⟩ := result
      have ok := run.trans out
      exact ⟨truth, d, fields, ok, (value_only p).2.1 d ok⟩
  have short {r} (returned : Program.evaluate_value p = .ok r) :
      ∃ x, Program.evaluate p = .ok x := by
    unfold Program.evaluate_value at returned
    cases run : Program.evaluate p using Result.cases with
    | ret result => exact ⟨result, rfl⟩
    | vis _ _ => simp only [run, Std.bind_vis] at returned; exact (vis_not_ok returned).elim
    | div => simp only [run, Std.bind_div] at returned; exact (div_not_ok returned).elim
  refine ⟨evaluated, ⟨?_, ?_⟩, ?_⟩
  · intro r returned
    obtain ⟨x, run⟩ := short returned
    obtain ⟨v, xs, chosen, report⟩ := project x run
    refine ⟨v, xs, chosen, ?_⟩
    unfold Published at report ⊢
    cases domain : xs.findSome? ModeLayout.error with
    | none =>
      rw [domain] at report
      exact Result.ok_injective (returned.symm.trans report.2)
    | some why =>
      rw [domain] at report
      obtain ⟨truth, d, fields, _, out⟩ := report
      exact ⟨truth, d, fields, Result.ok_injective (returned.symm.trans out)⟩
  · intro returnsAt
    obtain ⟨r, returned⟩ := evaluated.2 returnsAt
    obtain ⟨v, xs, _, report⟩ := project r returned
    unfold Published at report
    cases domain : xs.findSome? ModeLayout.error with
    | none => rw [domain] at report; exact ⟨_, report.2⟩
    | some why =>
      rw [domain] at report
      obtain ⟨_, _, _, _, out⟩ := report
      exact ⟨_, out⟩
  · rintro ⟨r, run⟩ _
    exact project r run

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
