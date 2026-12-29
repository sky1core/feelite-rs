import SumReader
import SumDispatch
import ExactPublication
import PowerAccountSpend
import DivisionProof

namespace Feelite.SumCost

open Aeneas Aeneas.Std
open BoundarySpec
open OperandCall.value (Value)
open SumDispatch (cost Calculation Dispatch)
open OutcomeCall.«syntax».names (Builtin NumericAggregate)
open PowerBudgetExtract.eval.state (Evaluation)
open PowerDiagnostics (Text)
open ExactOperators (Projection)
open RestatementView (IsNarrow WideReads stored)

noncomputable section

private theorem freeUnits (items bytes : Usize) (few : items.val < 64) (small : bytes.val < 256) :
    BinaryExtract.eval.data_units items bytes = .ok 0#usize := by
  obtain ⟨i, hi, iv⟩ := DivisionProof.checked (Usize.div_spec items (y := 64#usize) (by decide))
  obtain ⟨j, hj, jv⟩ := DivisionProof.checked (Usize.div_spec bytes (y := 256#usize) (by decide))
  obtain ⟨v, hv, h⟩ := DivisionProof.checked (Usize.add_spec (x := i) (y := j) (by scalar_tac))
  rw [BinaryExtract.eval.data_units, hi, Std.bind_ok, hj, Std.bind_ok, hv]
  congr 1
  scalar_tac

def pair (a b : Number) : Slice Value :=
  Slice.from [.Number a, .Number b] (by simp; scalar_tac)

theorem numbers (a b : Number) (ha : DecimalStorage.Fits 38 (value (stored a)))
    (hb : DecimalStorage.Fits 38 (value (stored b))) :
    SumReader.Numbers (pair a b) [a, b] ∧ ∀ n ∈ [a, b], DecimalStorage.Fits 76 (value (stored n)) := by
  have inputs : SumReader.Numbers (pair a b) [a, b] := by
    simp only [SumReader.Numbers, pair, Slice.from_val, List.map_cons, List.map_nil]
  have valid : ∀ n ∈ [a, b], DecimalStorage.Fits 76 (value (stored n)) := by
    intro n mem
    rcases List.mem_cons.mp mem with e | h
    · exact e.symm ▸ ha.widen (by decide)
    · exact (List.mem_singleton.mp h).symm ▸ hb.widen (by decide)
  exact ⟨inputs, valid⟩

abbrev Counts := Usize × Usize

def Fold : Prop :=
  ∀ (step : core.ops.function.FnMut Unit (Counts × Value) Counts) (xs : Slice Value)
    (a b : Value) (start mid last : Counts), xs.val = [a, b] →
    step.call_mut () (start, a) = .ok (mid, ()) →
    step.call_mut () (mid, b) = .ok (last, ()) →
    BinaryExtract.core.iter.traits.iterator.Iterator.fold (core.iter.traits.iterator.IteratorSliceIter Value)
      step (⟨xs, 0⟩ : core.slice.iter.Iter Value) start () = .ok last

private abbrev iter := SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter Value

private abbrev step :=
  BinaryExtract.eval.contents.closure.Insts.CoreOpsFunctionFnMutPairPairUsizeUsizeShared0ValuePairUsizeUsize iter

private theorem count (projection : Projection) (n : Number) (i j : Usize)
    (reads : IsNarrow n ∨ WideReads) :
    step.call_mut () ((i, j), .Number n) =
      .ok ((core.num.Usize.saturating_add i 1#usize, core.num.Usize.saturating_add j 41#usize), ()) := by
  simp only [step,
    BinaryExtract.eval.contents.closure.Insts.CoreOpsFunctionFnMutPairPairUsizeUsizeShared0ValuePairUsizeUsize,
    BinaryExtract.eval.contents.closure.Insts.CoreOpsFunctionFnMutPairPairUsizeUsizeShared0ValuePairUsizeUsize.call_mut,
    Std.uncurry_apply_pair]
  have read : feelite.number.Number.public_domain n = .ok (stored n).2 := by
    cases n with
    | Narrow n =>
      rcases n with ⟨flags, _, _⟩
      cases flags <;> rfl
    | Wide p =>
      have access := reads.resolve_left (by unfold IsNarrow; simp)
      change Std.bind (RestatementView.deref p) (fun w => .ok w.public_domain) = _
      rw [access p, Std.bind_ok]
      rfl
  cases h : (stored n).2 <;>
    simp only [BinaryExtract.value.Value.layout, read, h,
      projection.1, projection.2, BinaryExtract.value.LayoutUse.scalar,
      BinaryExtract.value.ValueLayout.scalar, BinaryExtract.number.LOGICAL_NUMBER_BYTES, Std.bind_ok, lift]

private theorem add (x y r : Usize) (h : x.val + y.val = r.val) :
    core.num.Usize.saturating_add x y = r := by
  unfold core.num.Usize.saturating_add UScalar.saturating_add
  rw [h, min_eq_right (by scalar_tac)]
  apply (Usize.eq_equiv_bv_eq _ _).mpr
  change BitVec.ofNat _ r.bv.toNat = r.bv
  simp only [BitVec.ofNat_toNat, BitVec.setWidth_eq]

theorem free (xs : Slice Value) (items bytes : Usize)
    (few : items.val < 64) (small : bytes.val < 256)
    (read : BinaryExtract.core.iter.traits.iterator.Iterator.fold
      (core.iter.traits.iterator.IteratorSliceIter Value) (step : core.ops.function.FnMut Unit (Counts × Value) Counts)
      (⟨xs, 0⟩ : core.slice.iter.Iter Value) (0#usize, 0#usize) () = .ok (items, bytes)) :
    cost xs = .ok 0#usize := by
  have start : iter.into_iter xs = .ok ⟨xs, 0⟩ := by rfl
  unfold cost BinaryExtract.eval.content_units BinaryExtract.eval.contents
  rw [start, Std.bind_ok]
  change (do
    let (i, j) ← BinaryExtract.core.iter.traits.iterator.Iterator.fold
      (core.iter.traits.iterator.IteratorSliceIter Value) (step : core.ops.function.FnMut Unit (Counts × Value) Counts)
      (⟨xs, 0⟩ : core.slice.iter.Iter Value) (0#usize, 0#usize) ()
    BinaryExtract.eval.data_units i j) = _
  erw [read]
  simp only [bind_tc_ok, freeUnits items bytes few small]

def single (a : Number) : Slice Value := Slice.from [.Number a] (by simp; scalar_tac)

def OneFold : Prop :=
  ∀ (fn : core.ops.function.FnMut Unit (Counts × Value) Counts) (xs : Slice Value)
    (a : Value) (start last : Counts), xs.val = [a] →
    fn.call_mut () (start, a) = .ok (last, ()) →
    BinaryExtract.core.iter.traits.iterator.Iterator.fold (core.iter.traits.iterator.IteratorSliceIter Value)
      fn (⟨xs, 0⟩ : core.slice.iter.Iter Value) start () = .ok last

private theorem first (projection : Projection) (a : Number) (reads : IsNarrow a ∨ WideReads) :
    step.call_mut () ((0#usize, 0#usize), .Number a) = .ok ((1#usize, 41#usize), ()) := by
  rw [count projection _ _ _ reads, add _ _ 1#usize (by scalar_tac), add _ _ 41#usize (by scalar_tac)]

theorem oneCharge (projection : Projection) (fold : OneFold) (a : Number)
    (reads : IsNarrow a ∨ WideReads) :
    cost (single a) = .ok 0#usize :=
  free (single a) 1#usize 41#usize (by decide) (by decide)
    (fold step (single a) _ _ _ rfl (first projection a reads))

theorem oneBound (span : Span) (op : Str) (a : Number) :
    SumArguments.request span op ⟨single a, 4#u8, none⟩ = .Ok (single a) := by
  have row : (single a).val = [.Number a] := by rfl
  simp only [SumArguments.request, SumArguments.elements, row, SumArguments.ordinary, Option.isSome_none,
    Bool.false_eq_true, show SumArguments.within 4#u8 4#u8 = true by decide, ↓reduceIte]

def Checks.charge : Prop :=
  Projection → Fold → ∀ a b,
    (RestatementView.IsNarrow a ∨ RestatementView.WideReads) →
    (RestatementView.IsNarrow b ∨ RestatementView.WideReads) →
    cost (pair a b) = .ok 0#usize

theorem charge : Checks.charge := by
  intro projection fold a b readsA readsB
  have one := first projection a readsA
  have two : step.call_mut () ((1#usize, 41#usize), .Number b) =
      .ok ((2#usize, 82#usize), ()) := by
    rw [count projection _ _ _ readsB, add _ _ 2#usize (by scalar_tac), add _ _ 82#usize (by scalar_tac)]
  have read := fold step (pair a b) _ _ _ _ _ rfl one two
  exact free (pair a b) 2#usize 82#usize (by decide) (by decide) read

abbrev builtin (kind : NumericAggregate) : Builtin := .Regular (.Aggregate (.Numeric kind))

theorem bound (span : Span) (op : Str) (a b : Number) :
    SumArguments.request span op ⟨pair a b, 4#u8, none⟩ = .Ok (pair a b) := by
  have row : (pair a b).val = [.Number a, .Number b] := by rfl
  simp only [SumArguments.request, SumArguments.elements, row, SumArguments.ordinary, Option.isSome_none,
    Bool.false_eq_true, show SumArguments.within 4#u8 4#u8 = true by decide, ↓reduceIte]

theorem computed {kind : NumericAggregate} {compute : Calculation}
    (dispatch : Dispatch kind compute) (text : Text) (access : SumArguments.Backing) (transpose : SumDispatch.Transpose)
    (s : Evaluation) (span : Span) (op : Str)
    (xs : Slice Value) (reply : Outcome Value) (next : feelite.number.WideSlots)
    (valid : SumArguments.request span op ⟨xs, 4#u8, none⟩ = .Ok xs)
    (nonempty : xs.val.length ≠ 0) (free : cost xs = .ok 0#usize)
    (call : compute s.wide_slots xs s.automatic_scale span op = .ok (reply, next)) :
    StackExtract.eval.eval_builtin_values s span (builtin kind) op ⟨xs, 4#u8, none⟩ =
      .ok (reply, { s with wide_slots := next }) := by
  rw [dispatch text access transpose s span op ⟨xs, 4#u8, none⟩, valid]
  simp only [free, PowerAccountSpend.zero, Std.bind_ok,
    Std.uncurry_apply_pair, nonempty, ↓reduceIte, call]

end
end Feelite.SumCost
