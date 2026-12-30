import OrderingNumbers
import PowerDiagnostics
import Batteries.Tactic.OpenPrivate

namespace Feelite.NumericDispatch

open Aeneas Aeneas.Std
open BoundarySpec (Number Span)
open OperandCall.value (Value)
open OperandCall.«syntax».ast (Op)
open PowerBudgetExtract.eval.state (Evaluation)
open BinaryExtract.eval (Ordered OrderedComparison operate_binary eval_ordering)
open feelite.Feelite
open feelite.Feelite.NumberMagnitude (Contracts)
open RestatementView (stored IsNarrow WideReads)

noncomputable section

open private make from PowerDiagnostics
open feelite.Feelite.ExactComparisonPremiseModels
open feelite.diagnostic (Diagnostic)
open feelite.eval.failure (EvaluationFailure)
open private narrowPair narrowScale from CoreWorld.NumberMagnitude

private theorem narrow_sign (mul : IntrinsicPremise feelite.core.num.U64.carrying_mul_add)
    (diff : AbsDiffPremise feelite.core.num.I64.abs_diff)
    (a b : feelite.number.NarrowNumber) :
    ∃ i, feelite.number.Number.compare (.Narrow a) (.Narrow b) = .ok i ∧
      i.val = NumberCompareTarget.expectedSign (stored (.Narrow a)).1 (stored (.Narrow b)).1 := by
  obtain ⟨_, _, x, readAl, readAh, runX, vx⟩ := narrowPair a.coefficient
  obtain ⟨_, _, y, readBl, readBh, runY, vy⟩ := narrowPair b.coefficient
  have zero (n : U128) : (n = 0#u128) = (n.val = 0) := propext (UScalar.eq_equiv _ _)
  have run := NumberMagnitude.comparison_plan_order diff (fun n : U128 => n.val)
    feelite.feelite_decnum.fixed_compare.scaled_narrow_order x y
    (core.convert.num.FromI64I32.from a.exponent) (core.convert.num.FromI64I32.from b.exponent)
    (RestatementView.narrowNegative a.flags) (RestatementView.narrowNegative b.flags)
    (fun _ _ hi lo _ gap => narrowScale mul hi gap lo)
  obtain ⟨out, run, value⟩ := run
  refine ⟨out, ?_, ?_⟩
  · rw [NumberParts.number_compare_narrow_path]
    unfold feelite.feelite_decnum.fixed_compare.narrow_decimal_order
    simp only [Std.lift, Std.bind_ok, Std.uncurry_apply_pair, readAl, readAh, readBl, readBh,
      runX, runY, zero]
    rw [← run]
    rfl
  · have coeff (n : feelite.number.NarrowNumber) :
        NumberCompareTarget.coefficientValue (stored (.Narrow n)).1.coefficient.val =
          NumberCompareTarget.coefficientValue n.coefficient.val := by
      change NumberCompareTarget.coefficientValue
        (Array.make 4#usize (n.coefficient.val ++ [0#u64, 0#u64])).val = _
      rw [Array.make_val _ _ (by simp [n.coefficient.property]), NumberParts.coefficientValue_append]
      rfl
    have exponent (n : feelite.number.NarrowNumber) :
        (stored (.Narrow n)).1.exponent = core.convert.num.FromI64I32.from n.exponent := by
      apply IScalar.eq_of_val_eq
      change (⟨BitVec.ofInt 64 n.exponent.val⟩ : I64).val =
        (core.convert.num.FromI64I32.from n.exponent).val
      rw [core.convert.num.FromI64I32.from_val_eq]
      exact I64.ofInt_val_eq (by scalar_tac)
    rw [← NumberParts.comparisonSign_expected, coeff a, coeff b, exponent a, exponent b]
    simpa only [vx, vy, stored, RestatementView.narrowFields] using value

def invalid (span : Span) (o : OrderedComparison) : EvaluationFailure :=
  .SemanticStop ⟨span, .Borrowed (toStr "TYPE_MISMATCH"), label o,
    toStr "ordering is defined only for matching ordered types", none, toStr ""⟩

def Checks.diagnostic : Prop :=
  PowerDiagnostics.Text →
  ∀ (s : Evaluation) (span : Span) (o : OrderedComparison) (a b : Value), Mismatch a b →
    operate_binary s span (token o) a b = .ok (.Err (invalid span o), s)

theorem diagnostic : Checks.diagnostic := by
  intro text s span o a b bad
  rw [mismatch s span o a b bad]
  simp only [OperandCall.eval.failure.type_error, make text, Std.bind_ok,
    Diagnostic.at_operation, core.convert.IntoFrom.into, text.2.1,
    feelite.eval.failure.semantic_stop, invalid]

def Checks.exact : Prop :=
  IntrinsicPremise feelite.core.num.U64.carrying_mul_add →
  FirstMutPremise feelite.core.slice.Slice.first_mut.{0} →
  IteratorCmpPremise feelite.core.iter.traits.iterator.Iterator.cmp.default.{0,0,0,0} →
  ReferenceOrdPremise feelite.Shared0A.Insts.CoreCmpOrd.cmp.{0} →
  AbsDiffPremise feelite.core.num.I64.abs_diff →
  ∀ (s : Evaluation) (span : Span) (o : OrderedComparison) (x y : Number),
    (IsNarrow x ∧ IsNarrow y ∨ (WideReads ∧ RPositionPremise NumberMagnitude.extractedRPosition)) →
    operate_binary s span (token o) (.Number x) (.Number y) =
      .ok (.Ok (.Boolean (comparesStored (op o) x y)), s)

theorem exact : Checks.exact := by
  intro mul head stream word diff s span o x y reads
  rcases reads with narrow | ⟨reads, search⟩
  · cases x with
    | Wide p => exact narrow.1.elim
    | Narrow a =>
      cases y with
      | Wide p => exact narrow.2.elim
      | Narrow b =>
        obtain ⟨i, run, value⟩ := narrow_sign mul diff a b
        have ordered := compare_of_sign o (.Narrow a) (.Narrow b) i run value
        rw [dispatch]
        cases o <;> simp only [eval_ordering, Op.text, Std.bind_ok, Ordered.new,
          core.result.Result.Insts.CoreOpsTry.branch, ordered]
  · exact numbers ⟨mul, head, stream, word, diff, search⟩ s span o x y (.inr reads)

end
end Feelite.NumericDispatch
