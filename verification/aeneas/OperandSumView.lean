import SumByWidth
import AggregateRestatement
import ExactDecimalRefFinalStatementTypes
import Batteries.Tactic.OpenPrivate

namespace Feelite.OperandSumView

open Aeneas Aeneas.Std
open feelite.number (Number)
open feelite.feelite_decnum.fixed_exact.normalized (ExactDecimalRef)
open RestatementView (stored operand)
open AggregateRestatement (toRational)
open IteratorOrder (wordsValue)
open private fromWords from ExactDecimalRefFinalStatementTypes
open private nonzero_magnitude from SumScalarScale
open private decimalValue_eq from SumByWidth

def Operands (ns : List Number) (refs : List ExactDecimalRef) : Prop :=
  List.Forall₂ (fun n ref => operand (stored n).1 = .ok ref) ns refs

private theorem trimmed_value (words : List U64) (i : Option Usize)
    (last : SliceSearch.Last (· != 0#u64) words i) :
    let used := i.elim 0 (fun j => j.val + 1)
    wordsValue (words.take used) = wordsValue words ∧
      (∀ w, (words.take used).getLast? = some w → w.val ≠ 0) := by
  have trailing_zero {ws : List U64} (zero : ∀ w ∈ ws, (w != 0#u64) = false) :
      wordsValue ws = 0 := by
    apply (DivisionProof.words_zero ws).mpr
    intro w mem
    exact UScalar.eq_of_val_eq ((SliceSearch.val_zero_iff_bne_false w).2 (zero w mem))
  cases i with
  | none =>
    simp only [Option.elim, List.take_zero]
    refine ⟨?_, by simp⟩
    exact (trailing_zero last).symm
  | some i =>
    obtain ⟨pre, top, tail, shape, index, hit, rest⟩ := last
    have contents : words.take (i.val + 1) = pre ++ [top] := by
      rw [shape, index, List.take_append]
      simp
    simp only [Option.elim]
    rw [contents]
    refine ⟨?_, ?_⟩
    · rw [show words = (pre ++ [top]) ++ tail by
        simpa only [List.append_assoc, List.singleton_append] using shape]
      change DivisionCorePremises.wordsValue (pre ++ [top]) = DivisionCorePremises.wordsValue ((pre ++ [top]) ++ tail)
      rw [DivisionProof.words_append (pre ++ [top]) tail,
        show DivisionCorePremises.wordsValue tail = 0 from trailing_zero rest,
        Nat.mul_zero, Nat.add_zero]
    · intro w hw
      have same : top = w := Option.some.inj ((by simp : (pre ++ [top]).getLast? = some top).symm.trans hw)
      subst w
      intro bad
      have := (SliceSearch.val_zero_iff_bne_false top).1 bad
      change (top != 0#u64) = true at hit
      rw [hit] at this
      contradiction

private theorem observes
    (search : ExactComparisonPremiseModels.RPositionPremise NumberMagnitude.extractedRPosition)
    (n : Number) (r : ExactDecimalRef) (run : operand (stored n).1 = .ok r) :
    (r.coefficient.val.length ≤ 4 ∧ ∀ w, r.coefficient.val.getLast? = some w → w.val ≠ 0) ∧
      SumByWidth.refValue r = toRational (stored n) := by
  let d := (stored n).1
  obtain ⟨i, last, out, call, exponent, sign, data⟩ :=
    fromWords search d.coefficient.to_slice (by simp [d.coefficient.property]) d.exponent d.negative
  have call' : operand (stored n).1 = .ok out := by
    simpa only [operand, ExactDecimalRef.from_wide, Std.lift, Std.bind_ok] using call
  have same := Result.ok_injective (call'.symm.trans run)
  subst r
  rw [Array.val_to_slice] at last data
  obtain ⟨coefficient, trimmed⟩ := trimmed_value d.coefficient.val i last
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [data, List.length_take, d.coefficient.property]
    exact Nat.min_le_right _ _
  · rw [data]
    exact trimmed
  · change SumByWidth.refValue out = RestatementView.value d
    unfold SumByWidth.refValue RestatementView.value RestatementView.coefficientValue
    change DivisionSpec.decimalValue (SumScalarScale.signed (wordsValue out.coefficient.val) out.negative)
      out.exponent.val = (if d.negative then -1 else 1) * (wordsValue d.coefficient.val : ℚ) * 10 ^ d.exponent.val
    rw [exponent, sign, data, coefficient, decimalValue_eq]
    cases d.negative <;> simp [SumScalarScale.signed]

theorem operands
    (search : ExactComparisonPremiseModels.RPositionPremise NumberMagnitude.extractedRPosition)
    {ns : List Number} {refs : List ExactDecimalRef} (relation : Operands ns refs) :
    SumAlignment.Valid refs ∧ refs.map SumByWidth.refValue = ns.map (toRational ∘ stored) := by
  induction relation with
  | nil => exact ⟨by simp [SumAlignment.Valid], rfl⟩
  | @cons x y xs ys xy _ ih =>
    obtain ⟨localValid, agrees⟩ := observes search x y xy
    refine ⟨?_, by simp only [List.map_cons, Function.comp_apply, agrees, ih.2]⟩
    intro ref mem
    rcases List.mem_cons.mp mem with rfl | mem
    · exact localValid
    · exact ih.1 ref mem

theorem by_width {I : Type}
    (search : ExactComparisonPremiseModels.RPositionPremise NumberMagnitude.extractedRPosition)
    (reader : core.iter.traits.iterator.Iterator I ExactDecimalRef) (copy : core.clone.Clone I)
    (it : I) (ns : List Number) (refs : List ExactDecimalRef)
    (items : IteratorItems.Yields (core.iter.traits.collect.IntoIterator.Blanket reader) it refs)
    (copyRun : copy.clone it = .ok it) (relation : Operands ns refs)
    (bounded : refs.length ≤ 2 ^ 20) :
    ∃ path, StackExtract.feelite_decnum.fixed_exact.sum.sum_by_width reader copy it = .ok path ∧
      (match path with
      | .Scalar t =>
        SumByWidth.value t = (refs.map SumByWidth.refValue).sum ∧
        SumByWidth.value t = (ns.map (toRational ∘ stored)).sum
      | .Expanded => True) ∧
      ((∀ r ∈ refs, SumByWidth.refValue r = 0) →
        ∃ zero, path = .Scalar zero ∧ SumByWidth.zeroFields zero) := by
  obtain ⟨valid, values⟩ := operands search relation
  obtain ⟨path, run, sum, noTerms⟩ := SumByWidth.by_width reader copy it refs items copyRun valid bounded
  refine ⟨path, run, ?_, ?_⟩
  · cases path with
    | Expanded => trivial
    | Scalar t => exact ⟨sum, sum.trans (congrArg List.sum values)⟩
  · intro allZero
    apply noTerms
    by_contra ne
    obtain ⟨r, mem⟩ := List.length_pos_iff_exists_mem.mp (List.length_pos_iff.mpr ne)
    have raw : r ∈ refs ∧ r.coefficient.val ≠ [] := by
      simpa [SumAlignment.nonzero, List.isEmpty_eq_false_iff] using mem
    have pos := nonzero_magnitude r raw.2 (valid r raw.1).2
    have zero := allZero r raw.1
    have scalar : (wordsValue r.coefficient.val : ℚ) ≠ 0 := by exact_mod_cast pos.ne'
    have power : (10 : ℚ) ^ r.exponent.val ≠ 0 := zpow_ne_zero _ (by decide)
    have signedNonzero : (SumScalarScale.signed (wordsValue r.coefficient.val) r.negative : ℚ) ≠ 0 := by
      cases r.negative <;> simp [SumScalarScale.signed, scalar]
    rw [SumByWidth.refValue, decimalValue_eq] at zero
    exact (mul_ne_zero signedNonzero power) zero

end Feelite.OperandSumView
