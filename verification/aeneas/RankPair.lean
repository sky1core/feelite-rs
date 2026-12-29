import RankPublication
import ProgramSum
import ExactStack
import ExtremaBoundary
import ModeBoundary

namespace Feelite.RankPair

open Aeneas Aeneas.Std
open BoundarySpec (Span)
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

theorem select (c : ProgramSum.Contracts) (filter : SumReader.Filter)
    (kind : Aggregate) (ready : Ready kind) (s : Evaluation)
    (span : Span) (op : Str) (a : Number) (ns : List Number) (values : Slice Value)
    (nums : SumReader.Numbers values (a :: ns))
    (size : (a :: ns).length ≤ ModeLayout.capacity)
    (bound : SumArguments.request span op ⟨values, 4#u8, none⟩ = .Ok values)
    (cost : SumDispatch.cost values = .ok 0#usize)
    (sortReads : SortReads kind)
    (reads : (∀ n ∈ a :: ns, IsNarrow n) ∨ WideReads ∧ WideCopyValue) :
    Run (returns (a :: ns) kind)
      (eval_builtin_values s span (builtin kind) op ⟨values, 4#u8, none⟩)
      (fun r => ∃ v xs, Answer (a :: ns) kind v xs ∧ r = (.Ok v, s)) := by
  let args : StackExtract.eval.BuiltinArguments := ⟨values, 4#u8, none⟩
  have content : values.val = Value.Number a :: ns.map Value.Number := nums
  cases ready with
  | extrema d eq cmp split =>
    let tail := ExtremaArguments.rest values
    have row : tail.val = ns.map Value.Number := by simp [tail, ExtremaArguments.rest, content]
    have request : ExtremaArguments.request d span op args = .Ok (.NumberExtremum d a tail) := by
      cases ns <;>
        simp only [ExtremaArguments.request, SumArguments.elements, args, content, List.map_nil, List.map_cons,
          SumArguments.ordinary, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, List.head?_cons] <;> rfl
    obtain ⟨x, _, best, returned⟩ := ExtremaBoundary.numbers eq cmp filter d a tail ns
      s.automatic_scale span op row (reads.elim Or.inr (fun h => Or.inl h.1))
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
    have execution := returned s.wide_slots copy
    rw [builtin, RankDispatch.extrema c.text c.backing c.transpose split d s span op args, request]
    simp only [args, cost, PowerAccountSpend.zero, Std.bind_ok]
    change Run _ (Std.bind (StackExtract.eval.builtin_aggregate.evaluate s.wide_slots
      (.NumberExtremum d a tail) s.automatic_scale span op)
      (fun (out, next) => .ok (out, {s with wide_slots := next}))) _
    constructor
    · rintro r run
      cases selected : StackExtract.eval.builtin_aggregate.evaluate s.wide_slots
          (.NumberExtremum d a tail) s.automatic_scale span op using Result.cases with
      | ret result =>
        have resultEq := execution.1 _ selected
        rw [selected, resultEq, Std.bind_ok] at run
        exact ⟨.Number x, [x], answer, (Result.ok_injective run).symm⟩
      | vis _ _ => simp only [selected, Std.bind_vis] at run; exact (vis_not_ok run).elim
      | div => simp only [selected, Std.bind_div] at run; exact (div_not_ok run).elim
    · intro clones
      obtain ⟨result, run⟩ := execution.2 (clones _ _ answer x (by simp))
      rw [execution.1 _ run] at run
      exact ⟨(.Ok (.Number x), s), by simp only [run, Std.bind_ok]⟩
  | mode lib ext sort =>
    obtain ⟨out, modes, checked⟩ := ModeBoundary.delivered lib filter ext sort
      values (a :: ns) s.automatic_scale span op nums (fun _ => sortReads rfl)
    have sub := (RankPublication.selected _ _ modes).1
    have fits := sub.length_le.trans size
    have copy : (∀ n ∈ out.take (ModeLayout.capacity + 1), IsNarrow n) ∨ WideCopyValue :=
      reads.elim (fun all => Or.inl (fun n mem => all n (sub.subset (List.mem_of_mem_take mem))))
        (fun h => Or.inr h.2)
    have execution := (checked copy).2 s s args 0#usize c.backing c.transpose bound cost
      (PowerAccountSpend.zero s span op)
    have answer (r : BoundarySpec.Outcome Value)
        (post : ModeBoundary.ResultOf out span op r) :
        ∃ v, Answer (a :: ns) (.Numeric .Mode) v out ∧ r = .Ok v := by
      rw [ModeBoundary.ResultOf, ite_eq_left fits] at post
      obtain ⟨col, eq, rows⟩ := post
      exact ⟨.List col, .mode modes rows, eq⟩
    constructor
    · rintro ⟨r, next⟩ run
      obtain ⟨e, post⟩ := execution.1 _ run
      obtain ⟨v, selected, eq⟩ := answer r post
      exact ⟨v, out, selected, by simp [eq, e]⟩
    · intro clones
      have cap : ModeLayout.capacity = 25575 := by decide
      have bounded : out.length ≤ 25575 := cap ▸ fits
      have elements : out.length + 1 ≤ Usize.max :=
        (show out.length + 1 ≤ 25576 by omega).trans (by scalar_tac)
      have measured : 41 * out.length ≤ Usize.max :=
        (show 41 * out.length ≤ 1048575 by omega).trans (by scalar_tac)
      let rows := alloc.vec.Vec.from (out.map Value.Number) (by simpa using Nat.le_of_succ_le elements)
      let layout : OperandCall.value.ValueLayout :=
        ⟨⟨Usize.ofNatCore (out.length + 1) (by scalar_tac),
          Usize.ofNatCore (41 * out.length) (by scalar_tac), 0#usize⟩,
          ModeLayout.height out.length, ModeLayout.kinds out.length, ModeLayout.kinds out.length,
          false, out.findSome? ModeLayout.error⟩
      have layoutMatches : ModeLayout.Matches out layout := by
        simp [ModeLayout.Matches, layout, Usize.ofNatCore_val_eq]
        rfl
      have logical : Answer (a :: ns) (.Numeric .Mode) (.List ⟨⟨⟨rows, layout⟩⟩⟩) out :=
        .mode modes ⟨by simp [rows, alloc.vec.Vec.from_val], layoutMatches⟩
      apply execution.2
      intro n mem
      exact clones _ _ logical n (List.mem_of_mem_take mem)

def Checks.calculated : Prop :=
  ProgramSum.Contracts → SumReader.Filter → ∀ (kind : Aggregate), Ready kind →
  ∀ (s : Evaluation) (span : Span) (op : Str) (a b : Number),
    SortReads kind → (IsNarrow a ∧ IsNarrow b ∨ WideReads ∧ WideCopyValue) →
    Run (returns [a, b] kind)
      (eval_builtin_values s span (builtin kind) op ⟨pair a b, 4#u8, none⟩)
      (fun r => ∃ v xs, Answer [a, b] kind v xs ∧ r = (.Ok v, s))

theorem calculated : Checks.calculated := by
  intro c filter kind ready s span op a b sortReads reads
  apply select c filter kind ready s span op a [b] (pair a b) rfl
    (by change 2 ≤ ModeLayout.capacity; decide) (SumCost.bound span op a b)
    (SumCost.charge c.projection c.fold a b
      (reads.elim (fun h => Or.inl h.1) (fun h => Or.inr h.1))
      (reads.elim (fun h => Or.inl h.2) (fun h => Or.inr h.1))) sortReads
  exact reads.elim (fun h => Or.inl (by simpa using h)) Or.inr

end
end Feelite.RankPair
