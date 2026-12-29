import BoundaryCommon
import CoreWorld.FixedDecimalQuantizationProof
import CoreWorld.DecimalQuantizationSpecEquivalence
import BoundaryFinalStatementTypes
import Batteries.Tactic.OpenPrivate

namespace Feelite.BoundaryRoundProof

open Aeneas Aeneas.Std
open BoundarySpec
open BoundaryCommon (valueOf_eq)
open RestatementView (stored WideReads IsNarrow toFixed)
open feelite.feelite_decnum.fixed_exact.normalized (ExactDecimalRef)
open PublicClassificationSpec (FixedExactDecimal valueOf)
open feelite.Feelite
open feelite.feelite_decnum (Uint256)
open private requiredResult_roundsTo exactValue_eq_signedValue from CoreWorld.DecimalQuantizationSpecEquivalence

theorem stored_eq (d : FixedExactDecimal) : PublicClassificationSpecIndependent.signedValue d = valueOf d := by
  rw [valueOf_eq, PublicClassificationSpecIndependent.signedValue, PublicClassificationSpecIndependent.exactValue,
    PublicClassificationSpecIndependent.valueOf, ← PublicClassificationSpecIndependent.coefficientValue_eq]
  cases d.negative <;> simp

private theorem words_eq (words : List U64) :
    DecimalQuantizationSpecIndependent.wordsValue words =
      words.foldr (fun word higher => word.val + 2 ^ 64 * higher) 0 := by
  induction words with
  | nil => rfl
  | cons word words ih => simp only [DecimalQuantizationSpecIndependent.wordsValue, List.foldr_cons, ih]

theorem signed_eq (negative : Bool) (coefficient : Uint256) (exponent : I64) :
    DecimalQuantizationSpecIndependent.signedValue negative coefficient exponent =
      valueOf ⟨coefficient, exponent, negative⟩ := by
  rw [valueOf_eq]
  unfold DecimalQuantizationSpecIndependent.signedValue DecimalQuantizationSpecIndependent.magnitude
  rw [words_eq]
  cases negative <;> simp [PublicClassificationSpec.coefficientValue]

theorem roundsTo_of {mode : RoundingMode} {q x r : ℚ}
    (h : DecimalQuantizationSpecIndependent.RoundsTo mode q x r) : RoundsTo mode q x r := by
  cases mode <;> exact h

private theorem from_words (contracts : DecimalQuantizationPremises.Contracts) (words : Slice U64)
    (positive : 1 ≤ words.val.length) (width : words.val.length ≤ 4) (exponent : I64)
    (negative : Bool) :
    ∃ ref, ExactDecimalRef.from_words words exponent negative = .ok ref ∧
      ref.coefficient.val.length ≤ 4 ∧
      (ref.coefficient.val.length = 0 ↔ DecimalQuantizationPremises.wordsValue ref.coefficient.val = 0) ∧
      DecimalQuantizationPremises.wordsValue ref.coefficient.val = DecimalQuantizationPremises.wordsValue words.val ∧
      ref.exponent = exponent ∧ ref.negative = negative := by
  obtain ⟨used, hUsed, hBound, hValue, hZero⟩ :=
    DecimalQuantizationProof.integer_words_correct contracts words positive width
  obtain ⟨active, hIndex, hPrefix, _⟩ := DecimalQuantizationProof.result_witness
    (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec
      ⟨used⟩ words (by simpa only [Slice.length] using hBound))
  rw [List.slice_zero_j] at hPrefix
  have hWidth : active.val.length = used.val := by
    rw [hPrefix, List.length_take, Nat.min_eq_left hBound]
  refine ⟨⟨active, exponent, negative⟩, ?_, hWidth ▸ hBound.trans width, ?_, by rw [hPrefix, hValue], rfl, rfl⟩
  · unfold ExactDecimalRef.from_words
    rw [hUsed, Std.bind_ok]
    change Std.bind (core.slice.index.SliceIndexRangeToUsizeSlice.index ⟨used⟩ words) _ = _
    rw [hIndex, Std.bind_ok]
  · rw [hWidth, hPrefix, hValue]
    exact hZero

private theorem quantize_operand (contracts : DecimalQuantizationPremises.Contracts) (input : Number)
    (reads : IsNarrow input ∨ WideReads) :
    ∃ ref, feelite.number.Number.exact_operand_ref input = .ok ref ∧
      ref.coefficient.val.length ≤ 4 ∧
      (ref.coefficient.val.length = 0 ↔ DecimalQuantizationPremises.wordsValue ref.coefficient.val = 0) ∧
      DecimalQuantizationPremises.wordsValue ref.coefficient.val = DecimalQuantizationSpec.coefficientValue (stored input).1.coefficient ∧
      ref.exponent = (stored input).1.exponent ∧ ref.negative = (stored input).1.negative := by
  cases input with
  | Narrow n =>
    let d := (stored (.Narrow n)).1
    have length : n.coefficient.to_slice.val.length = 2 := by
      rw [Array.val_to_slice]
      exact n.coefficient.property
    have exponent : core.convert.num.FromI64I32.from n.exponent = d.exponent := by
      apply IScalar.eq_of_val_eq
      rw [core.convert.num.FromI64I32.from_val_eq]
      change n.exponent.val = (⟨BitVec.ofInt 64 n.exponent.val⟩ : I64).val
      have bound : -(2 ^ 63 : Int) ≤ n.exponent.val ∧ n.exponent.val < 2 ^ 63 := by scalar_tac
      exact (I64.ofInt_val_eq (x := n.exponent.val) bound).symm
    have negative : feelite.number.NarrowFlags.negative n.flags = .ok d.negative := by
      cases h : n.flags <;> simp [h, d, stored, RestatementView.narrowFields, RestatementView.narrowNegative, feelite.number.NarrowFlags.negative]
    obtain ⟨ref, run, width, zero, magnitude, e, neg⟩ := from_words contracts
      n.coefficient.to_slice (by omega) (by omega) d.exponent d.negative
    refine ⟨ref, ?_, width, zero, ?_, e, neg⟩
    · simp only [feelite.number.Number.exact_operand_ref, Std.lift, exponent, Std.bind_ok,
        negative, ExactDecimalRef.from_narrow, run]
    · rw [magnitude, Array.val_to_slice]
      simp only [DecimalQuantizationSpec.coefficientValue, stored, RestatementView.narrowFields, Array.make_val,
        DecimalQuantizationPremises.wordsValue, DecimalQuantizationPremises.radix, List.foldr_append, List.foldr_cons, List.foldr_nil]
      rfl
  | Wide p =>
    let d := p.val.numeric
    have length : d.coefficient.to_slice.val.length = 4 := by
      rw [Array.val_to_slice]
      exact d.coefficient.property
    obtain ⟨ref, run, width, zero, magnitude, e, neg⟩ := from_words contracts
      d.coefficient.to_slice (by omega) (by omega) d.exponent d.negative
    have read := (reads.resolve_left (fun impossible => impossible)) p
    refine ⟨ref, ?_, width, zero, ?_, e, neg⟩
    · unfold feelite.number.Number.exact_operand_ref
      change Std.bind (RestatementView.deref p) _ = _
      rw [read, Std.bind_ok]
      simpa only [feelite.feelite_decnum.fixed_exact.normalized.FixedExactDecimal.as_operand,
        ExactDecimalRef.from_wide, Std.lift, Std.bind_ok] using run
    · change DecimalQuantizationPremises.wordsValue ref.coefficient.val = DecimalQuantizationSpec.coefficientValue d.coefficient
      simpa only [Array.val_to_slice, DecimalQuantizationPremises.wordsValue, DecimalQuantizationPremises.radix, DecimalQuantizationSpec.coefficientValue] using magnitude

theorem with_storage :
    DecimalQuantizationPremises.Contracts → BoundaryFinalStatementTypes.QuantizeLibraryContracts →
      NumberStorageSpec.StoreExact →
      NumberStorageSpec.ExactStoreContracts PublicClassificationPremises.Contracts →
      BoundaryResults.CheckedRoundExecutionTarget feelite.eval.builtin_scalar.round := by
  intro quantize _ storage library slots span operation mode input target lower upper
  let d := (stored input).1
  let q := DecimalQuantizationSpec.requiredResult (DecimalQuantizationSpec.coefficientValue d.coefficient) d.exponent.val
    target.val mode d.negative
  refine ⟨q, ?_, ?_, ?_⟩
  · have rounded := requiredResult_roundsTo (DecimalQuantizationSpec.coefficientValue d.coefficient)
      d.exponent.val target.val mode d.negative
    change RoundsTo mode _ (valueOf d) q
    rw [← signed_eq, ← exactValue_eq_signedValue]
    exact roundsTo_of rounded
  · intro fit reads
    obtain ⟨ref, read, width, zero, magnitude, e, neg⟩ := quantize_operand quantize input reads
    obtain ⟨result, run, required⟩ := DecimalQuantizationProof.quantize_ref_correct quantize ref target mode width zero
    have same : valueOf (toFixed result) = q := by
      rw [magnitude, e, neg] at required
      have fields : DecimalQuantizationSpec.toFixed result = toFixed result := by cases result <;> rfl
      rw [fields, exactValue_eq_signedValue, signed_eq] at required
      exact required
    simp only [feelite.eval.builtin_scalar.round, read, run, Std.bind_ok]
    rw [← same]
    exact BoundaryFinalStatementTypes.store_success storage library slots span operation result _
      (by simp only [BoundaryResults.roundInput, read, run, Std.bind_ok])
      (by rwa [BoundaryFinalStatementTypes.storage_value_eq, same])
  · intro outside reads
    obtain ⟨ref, read, width, zero, magnitude, e, neg⟩ := quantize_operand quantize input reads
    obtain ⟨result, run, required⟩ := DecimalQuantizationProof.quantize_ref_correct quantize ref target mode width zero
    have same : valueOf (toFixed result) = q := by
      rw [magnitude, e, neg] at required
      have fields : DecimalQuantizationSpec.toFixed result = toFixed result := by cases result <;> rfl
      rw [fields, exactValue_eq_signedValue, signed_eq] at required
      exact required
    simp only [feelite.eval.builtin_scalar.round, read, run, Std.bind_ok]
    exact (storage library.2 slots span operation result (library.1 _)).2
      (by rwa [BoundaryFinalStatementTypes.storage_value_eq, same])

theorem holds : BoundaryFinalStatementTypes.round := by
  intro quantize library
  exact with_storage quantize library BoundaryCommon.store_exact

end Feelite.BoundaryRoundProof
