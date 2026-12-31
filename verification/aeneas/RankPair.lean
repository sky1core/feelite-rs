import RankPublication
import ProgramSum
import ExactStack
import ExtremaBoundary
import ModeBoundary

namespace Feelite.RankPair

open Aeneas Aeneas.Std
open BoundarySpec (Span Outcome)
open feelite.number (Number)
open RestatementView
open AggregateRestatement (toRational)
open ModeLayout (error)
open ModeRuns (Modes)
open RankPublication (Contains)
open OperandCall.value (Value)
open OutcomeCall.«syntax».names (Aggregate Builtin Extremum)
open PowerBudgetExtract.eval.state (Evaluation)
open StackExtract.eval (eval_builtin_values)
open SumCost (pair)

noncomputable section

inductive Ready : Aggregate → Prop where
  | extrema (d : Extremum) (eq : ExtremaBoundary.OrderingEq) (cmp : NumberMagnitude.Contracts)
      (split : ExtremaArguments.Split) : Ready (.Extremum d)
  | mode (lib : ModeBoundary.Library) (ext : MedianReader.Extend) (sort : MedianReader.Sorts) :
      Ready (.Numeric .Mode)

inductive Answer (input : List Number) : Aggregate → Value → List Number → Prop where
  | extrema {d : Extremum} {x : Number} (best : ExtremumChoice.First d (toRational ∘ stored) input x) :
      Answer input (.Extremum d) (.Number x) [x]
  | mode {out : List Number} {c : OperandCall.value.Collection Value}
      (modes : Modes input out) (rows : Contains (.List c) out) :
      Answer input (.Numeric .Mode) (.List c) out

theorem contains {input : List Number} {kind : Aggregate} {v : Value} {xs : List Number}
    (answer : Answer input kind v xs) : Contains v xs := by
  cases answer with
  | extrema => rfl
  | mode _ rows => exact rows

abbrev builtin (kind : Aggregate) : Builtin := .Regular (.Aggregate kind)

def returns (inputs : List Number) (kind : Aggregate) : Prop :=
  ∀ v xs, Answer inputs kind v xs → ∀ n ∈ xs, RestatementView.NumberCloneReturns n

def SortReads (kind : Aggregate) : Prop :=
  kind = .Numeric .Mode → WideReads

inductive Delivered (input : List Number) (s : Evaluation) (span : Span) (op : Str) :
    Aggregate → (Outcome Value × Evaluation) → Prop where
  | extrema {d : Extremum} {x : Number} (answer : Answer input (.Extremum d) (.Number x) [x]) :
      Delivered input s span op (.Extremum d) (.Ok (.Number x), s)
  | mode {out : List Number} {r : Outcome Value × Evaluation}
      (modes : Modes input out) (result : ModeBoundary.ResultOf out span op s r) :
      Delivered input s span op (.Numeric .Mode) r

def Selection (input : List Number) (kind : Aggregate) (memory : Usize)
    (v : Value) (xs : List Number) : Prop :=
  Answer input kind v xs ∧ (kind = .Numeric .Mode → ModeBoundary.HasListMemory memory xs.length true)

def RefusesMode (input : List Number) (kind : Aggregate) (memory : Usize) : Prop :=
  kind = .Numeric .Mode ∧ ∃ xs, Modes input xs ∧ ModeBoundary.HasListMemory memory xs.length false

theorem delivery {input kind s span op r} (h : Delivered input s span op kind r) :
    r.2 = {s with memory_remaining := r.2.memory_remaining} ∧
      ((∃ v xs, Selection input kind s.memory_remaining v xs ∧ r.1 = .Ok v) ∨
       (RefusesMode input kind s.memory_remaining ∧
         r.1 = .Err (.Failure (ModeLayout.memoryDiagnostic span op)))) := by
  cases h with
  | extrema answer =>
    exact ⟨rfl, .inl ⟨_, _, ⟨answer, by intro h; cases h⟩, rfl⟩⟩
  | @mode out r modes result =>
    obtain ⟨header, element, sizes, memory⟩ := result
    cases h : s.memory_remaining.checked_sub header with
    | none =>
      rw [h] at memory
      cases memory
      have refused : ModeBoundary.HasListMemory s.memory_remaining out.length false :=
        ⟨header, element, sizes, by rw [h]⟩
      exact ⟨rfl, .inr ⟨⟨rfl, out, modes, refused⟩, rfl⟩⟩
    | some left =>
      by_cases paid : min (out.length * element.val) Usize.max ≤ left.val
      · simp only [h, paid, ↓reduceIte] at memory
        obtain ⟨c, eq, rows, layout, state, _⟩ := memory
        have fits : ModeBoundary.HasListMemory s.memory_remaining out.length true :=
          ⟨header, element, sizes, by simp [h, paid]⟩
        exact ⟨state, .inl ⟨_, _, ⟨.mode modes ⟨rows, layout⟩, fun _ => fits⟩, eq⟩⟩
      · simp only [h, paid, ↓reduceIte] at memory
        cases memory
        have refused : ModeBoundary.HasListMemory s.memory_remaining out.length false :=
          ⟨header, element, sizes, by simp [h, paid]⟩
        exact ⟨rfl, .inr ⟨⟨rfl, out, modes, refused⟩, rfl⟩⟩

theorem select (c : ProgramSum.Contracts) (filter : SumReader.Filter)
    (kind : Aggregate) (ready : Ready kind) (s : Evaluation)
    (span : Span) (op : Str) (a : Number) (ns : List Number) (values : Slice Value)
    (nums : SumReader.Numbers values (a :: ns))
    (bound : SumArguments.request span op ⟨values, 4#u8, none⟩ = .Ok (some values))
    (cost : SumDispatch.cost values = .ok 0#usize)
    (sortReads : SortReads kind)
    (reads : (∀ n ∈ a :: ns, IsNarrow n) ∨ WideReads ∧ WideCopyValue) :
    Run (returns (a :: ns) kind)
      (eval_builtin_values s span (builtin kind) op ⟨values, 4#u8, none⟩)
      (Delivered (a :: ns) s span op kind) := by
  let args : StackExtract.eval.BuiltinArguments := ⟨values, 4#u8, none⟩
  have content : values.val = Value.Number a :: ns.map Value.Number := nums
  cases ready with
  | extrema d eq cmp split =>
    let tail := ExtremaArguments.rest values
    have row : tail.val = ns.map Value.Number := by simp [tail, ExtremaArguments.rest, content]
    have request : ExtremaArguments.request d span op args = .Ok (some (.NumberExtremum d a tail)) := by
      cases ns <;>
        simp only [ExtremaArguments.request, SumArguments.elements, args, content, List.map_nil, List.map_cons,
          SumArguments.ordinary, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, List.head?_cons] <;> rfl
    obtain ⟨x, _, best, returned⟩ := ExtremaBoundary.numbers eq cmp filter d a tail ns
      span op row (reads.elim Or.inr (fun h => Or.inl h.1))
    have mem : x ∈ a :: ns := by
      obtain ⟨before, after, order, _, _⟩ := best
      rw [order]
      simp
    have answer : Answer (a :: ns) (.Extremum d) (.Number x) [x] := by
      apply Answer.extrema
      have same : (BoundarySpec.value ∘ stored) = (toRational ∘ stored) := by
        funext n
        exact (BoundaryFinalStatementTypes.storage_value_eq _).symm
      rwa [← same]
    have copy : IsNarrow x ∨ WideCopyValue :=
      reads.elim (fun all => Or.inl (all x mem)) (fun h => Or.inr h.2)
    have execution := returned s copy
    rw [builtin, RankDispatch.extrema c.text c.backing c.transpose split d s span op args, request]
    simp only [args, SumDispatch.account, cost, PowerAccountSpend.zero, Std.bind_ok, Std.uncurry_apply_pair]
    change Run _ (StackExtract.eval.builtin_aggregate.evaluate s (.NumberExtremum d a tail) span op) _
    exact ⟨fun r run => (execution.1 r run).symm ▸ .extrema answer,
      fun clones => execution.2 (clones _ _ answer x (by simp))⟩
  | mode lib ext sort =>
    obtain ⟨out, modes, checked⟩ := ModeBoundary.delivered lib filter ext sort
      values (a :: ns) span op nums (fun _ => sortReads rfl)
    have sub := (RankPublication.selected _ _ modes).1
    have copy : (∀ n ∈ out, IsNarrow n) ∨ WideCopyValue :=
      reads.elim (fun all => Or.inl (fun n mem => all n (sub.subset mem))) (fun h => Or.inr h.2)
    have execution := (checked copy).2 s s args 0#usize c.backing c.transpose bound cost
      (PowerAccountSpend.zero s span op)
    constructor
    · intro r run
      exact .mode modes (execution.1 r run)
    · intro clones
      have fits : out.length ≤ Usize.max := by
        have inputSize := values.property
        rw [nums, List.length_map] at inputSize
        exact sub.length_le.trans inputSize
      let rows := alloc.vec.Vec.from (out.map Value.Number) (by simpa using fits)
      let layout : OperandCall.value.ValueLayout :=
        ⟨⟨Usize.ofNatCore (min (out.length + 1) Usize.max) (by scalar_tac),
          Usize.ofNatCore (min (41 * out.length) Usize.max) (by scalar_tac)⟩,
          ModeLayout.height out.length, ModeLayout.kinds out.length, ModeLayout.kinds out.length,
          false, out.findSome? ModeLayout.error⟩
      have layoutMatches : ModeLayout.Matches out layout := by
        exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      have logical : Answer (a :: ns) (.Numeric .Mode) (.List ⟨⟨⟨rows, layout⟩⟩⟩) out :=
        .mode modes ⟨by simp [rows, alloc.vec.Vec.from_val], layoutMatches⟩
      apply execution.2
      intro n mem
      exact clones _ _ logical n mem

def Checks.calculated : Prop :=
  ProgramSum.Contracts → SumReader.Filter → ∀ (kind : Aggregate), Ready kind →
  ∀ (s : Evaluation) (span : Span) (op : Str) (a b : Number),
    SortReads kind → (IsNarrow a ∧ IsNarrow b ∨ WideReads ∧ WideCopyValue) →
    Run (returns [a, b] kind)
      (eval_builtin_values s span (builtin kind) op ⟨pair a b, 4#u8, none⟩)
      (Delivered [a, b] s span op kind)

theorem calculated : Checks.calculated := by
  intro c filter kind ready s span op a b sortReads reads
  apply select c filter kind ready s span op a [b] (pair a b) rfl
    (SumCost.bound span op a b)
    (SumCost.charge c.projection c.fold a b
      (reads.elim (fun h => Or.inl h.1) (fun h => Or.inr h.1))
      (reads.elim (fun h => Or.inl h.2) (fun h => Or.inr h.1))) sortReads
  exact reads.elim (fun h => Or.inl (by simpa using h)) Or.inr

end
end Feelite.RankPair
