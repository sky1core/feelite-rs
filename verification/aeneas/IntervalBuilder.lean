import IntervalLiteralRun
import ModeLayout
import Batteries.Tactic.OpenPrivate

open Aeneas Aeneas.Std

namespace Feelite.IntervalBuilder

open feelite.number (Number)
open feelite.diagnostic (Span)
open OperandCall.value (Value ValueLayout Collection CollectionBacking)
open LinearIntervalExtract.eval.builtin_collection (ListBuilder)
open LinearIntervalExtract.iteration.iteration_output (Size)
open StackExtract.value (SizeLimit)
open IntervalInstructions (Failure)
open IntervalLiteralRun (Rows)
open RestatementView (IsNarrow WideReads)
open private make from PowerDiagnostics

noncomputable section

def emptyLayout : ValueLayout :=
  ⟨⟨1#usize, 0#usize, 0#usize⟩, 1#usize, 0#u8, 0#u8, false, none⟩

def empty : ListBuilder := ⟨alloc.vec.Vec.with_capacity _ 0#usize, ⟨emptyLayout⟩⟩

theorem initial : ListBuilder.new = .ok empty := by
  simp only [ListBuilder.new, ListBuilder.with_capacity, Size.new,
    LinearIntervalExtract.value.ValueLayout.empty, StackExtract.value.ValueLayout.empty,
    StackExtract.value.LayoutUse.scalar, StackExtract.value.ValueLayout.scalar, Std.bind_ok]
  rfl

def Fill (n : Number) (i : Nat) (out : ListBuilder) : Prop :=
  out.values.val = List.replicate i (.Number n) ∧
    ModeLayout.Matches (List.replicate i n) out.logical_size.layout

theorem initial_fill (n : Number) : Fill n 0 empty := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

def message : SizeLimit → Str
  | .Items => toStr "resulting value items"
  | .Bytes => toStr "resulting value size"
  | .Strings => toStr "resulting string bytes"
  | .Depth => toStr "resulting value depth"

def limited (span : Span) (limit : SizeLimit) : Failure :=
  .Failure ⟨span, .Borrowed (toStr "RESOURCE_LIMIT"), toStr "for", message limit, none, toStr ""⟩

theorem diagnose (text : PowerDiagnostics.Text) (span : Span) (limit : SizeLimit) :
    LinearIntervalExtract.eval.collection_size_limit limit span (toStr "for") = .ok (limited span limit) := by
  cases limit <;>
    simp only [LinearIntervalExtract.eval.collection_size_limit, StackExtract.eval.collection_size_limit,
      Std.bind_ok, make text, feelite.diagnostic.Diagnostic.at_operation, core.convert.IntoFrom.into, text.2.1,
      BinaryExtract.eval.failure.EvaluationFailure.Insts.CoreConvertFromDiagnostic.from,
      feelite.eval.failure.EvaluationFailure.Insts.CoreConvertFromDiagnostic.from, limited, message]

def Owned (rows : alloc.vec.Vec Value) (sz : Size) (c : Collection Value) : Prop :=
  BinaryExtract.alloc.rcs.arc.Arc.Insts.CoreOpsDerefDeref.deref alloc.alloc.Global c.rows =
    .ok (⟨rows, sz.layout⟩ : CollectionBacking Value)

def Shared : Prop :=
  ∀ (b : CollectionBacking Value), ∃ a, StackExtract.alloc.rcs.arc.Arc.new b = .ok a ∧
    BinaryExtract.alloc.rcs.arc.Arc.Insts.CoreOpsDerefDeref.deref alloc.alloc.Global a = .ok b

theorem complete (lib : Shared) (n : Number) (i : Nat) (out : ListBuilder)
    (filled : Fill n i out) (nonempty : 0 < i) :
    ∃ c, Owned out.values out.logical_size c ∧
      LinearIntervalExtract.value.Collection.with_layout out.values out.logical_size.layout = .ok c := by
  obtain ⟨a, build, owns⟩ := lib ⟨out.values, out.logical_size.layout⟩
  refine ⟨⟨a⟩, owns, ?_⟩
  have len : out.values.len.val = i := by simp [filled.1]
  have items : out.logical_size.layout.usage.items > out.values.len := by
    change out.values.len.val < out.logical_size.layout.usage.items.val
    rw [len, filled.2.1, List.length_replicate]
    omega
  have ne : out.values.length ≠ 0 := by simpa [filled.1] using Nat.ne_of_gt nonempty
  have ht : out.logical_size.layout.height ≠ 1#usize := by
    rw [filled.2.2.2.2.1, List.length_replicate, ModeLayout.height, ite_eq_right (Nat.ne_of_gt nonempty)]
    decide
  simp only [LinearIntervalExtract.value.Collection.with_layout, StackExtract.value.Collection.with_layout,
    items, ht, alloc.vec.Vec.is_empty, ne, decide_false, Bool.false_eq_true, eq_self, massert, ite_true,
    build, Std.bind_ok]

theorem append (lib : ModeLayout.Library) (n : Number) (i : Nat) (out : ListBuilder)
    (filled : Fill n i out) (below : i < ModeLayout.capacity)
    (reads : IsNarrow n ∨ WideReads) :
    ∃ next : ListBuilder,
      out.logical_size.check_value (.Number n) = .ok (.Ok (), next.logical_size) ∧
      alloc.vec.Vec.push out.values (.Number n) = .ok next.values ∧ Fill n (i + 1) next := by
  obtain ⟨checked, matched⟩ := ModeLayout.append lib (List.replicate i n) out.logical_size.layout n
    filled.2 (by simpa using below.le) reads
  simp only [List.length_replicate, ite_eq_left below] at checked
  have room : out.values.length < Usize.max := by
    have len : out.values.length = i := by simp [filled.1]
    have cap : ModeLayout.capacity < Usize.max := by
      unfold ModeLayout.capacity
      scalar_tac
    exact len ▸ below.trans cap
  have bound : (out.values.val ++ [Value.Number n]).length ≤ Usize.max := by
    simp only [List.length_append, List.length_cons, List.length_nil]
    exact room
  refine ⟨⟨IntervalMachine.vector (out.values.val ++ [Value.Number n]) bound, _⟩, checked, ?_, ?_, ?_⟩
  · unfold alloc.vec.Vec.push
    have admitted : (decide (out.values.val.length + 1 ≤ U32.max) ||
        decide (out.values.val.length + 1 ≤ Usize.max)) = true := by
      simp [show out.values.val.length + 1 ≤ Usize.max from room]
    rw [dite_eq_left admitted]
    apply congrArg Result.ok
    apply alloc.vec.Vec.ext
    simp [List.concat_eq_append]
  · simp only [alloc.vec.Vec.from_val, filled.1, List.replicate_succ']
  · simpa only [List.replicate_succ'] using matched

private theorem limit (lib : ModeLayout.Library) (n : Number) (out : ListBuilder)
    (filled : Fill n ModeLayout.capacity out) (reads : IsNarrow n ∨ WideReads) :
    out.logical_size.check_value (.Number n) = .ok (.Err .Bytes, out.logical_size) := by
  obtain ⟨checked, _⟩ := ModeLayout.append lib (List.replicate ModeLayout.capacity n)
    out.logical_size.layout n filled.2 (by simp) reads
  simp only [List.length_replicate, lt_self_iff_false, ↓reduceIte] at checked
  have stored : (⟨out.logical_size.layout⟩ : Size) = out.logical_size := by
    cases out.logical_size
    rfl
  simpa only [stored] using checked

def ResultValue (n : Number) (count : Nat) (v : Value) : Prop :=
  ∃ (xs : alloc.vec.Vec Value) (sz : Size) (c : Collection Value),
    xs.val = List.replicate count (.Number n) ∧ sz.layout.numeric_domain = ModeLayout.error n ∧
      Owned xs sz c ∧ v = .List c

theorem plan (lib : ModeLayout.Library) (share : Shared) (text : PowerDiagnostics.Text)
    (span : Span) (n : Number) (count i : Nat) (out : ListBuilder)
    (filled : Fill n i out) (within : i ≤ ModeLayout.capacity) (positive : 0 < count)
    (reads : IsNarrow n ∨ WideReads) :
    ∃ v, Rows n span v (fun e => i + count > ModeLayout.capacity ∧ e = limited span .Bytes)
      count out ∧ (i + count ≤ ModeLayout.capacity → ResultValue n (i + count) v) ∧
      (i + count > ModeLayout.capacity → v = .Null) := by
  induction count generalizing i out with
  | zero => omega
  | succ j ih =>
    by_cases full : i = ModeLayout.capacity
    · refine ⟨.Null, .limit (limit lib n out (full ▸ filled) reads) (diagnose text span .Bytes) ⟨by omega, rfl⟩, ?_, fun _ => rfl⟩
      omega
    · obtain ⟨next, check, push, updated⟩ := append lib n i out filled (by omega) reads
      cases j with
      | zero =>
        obtain ⟨c, own, made⟩ := complete share n (i + 1) next updated (by omega)
        refine ⟨.List c, .last check push made rfl, fun _ => ⟨_, _, c, updated.1, ?_, own, rfl⟩, ?_⟩
        simpa only [List.findSome?_replicate, Nat.succ_ne_zero, ↓reduceIte] using updated.2.2.2.2.2.2.2.2
        intro beyond
        omega
      | succ j =>
        obtain ⟨v, remaining, result, fail⟩ := ih (i + 1) next updated (by omega) (by omega)
        have countEq : i + 1 + (j + 1) = i + (j + 1 + 1) := by omega
        rw [countEq] at remaining result fail
        cases next
        exact ⟨v, .more check push remaining, result, fail⟩

end
end Feelite.IntervalBuilder
