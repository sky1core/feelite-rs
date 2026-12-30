import WordDivisionAgreement
import ScaledRadicandDivision
import AggregateDivision
import RoundedPowerWriterCore

namespace Feelite.WordDivisionCallers

open Aeneas.Std
open WordDivisionModel

theorem preparation (drop : AggregateDecimalDownshiftSpec.Contracts)
    (w : Slice U64) (d : U64)
    (hd : 0 < d.val) (covered : ScaledRadicandSpec.Covered w d) :
    feelite_decnum.div_word.div_word_in_place w d = divWordModel w d := by
  obtain ⟨q, r, division⟩ := ScaledRadicand.division drop w d hd
  exact (division.call covered).trans
    (model_result division.pair.length division.pair.value division.pair.bound).symm

theorem power_writer (premise : RoundedPowerWriterModel.DivisionPremise)
    (w : Slice U64) (nonempty : 0 < w.val.length) (size : w.val.length ≤ 4) :
    let base := PowerWriter.feelite_decnum.decimal_limb.Uint256.split_decimal_blocks.BASE
    PowerWriter.feelite_decnum.div_word.div_word_in_place w base = divWordModel w base := by
  obtain ⟨r, q, call, len, val, lt⟩ := premise w nonempty size
  exact call.trans (model_result len val lt).symm

theorem common_calls (drop : AggregateDecimalDownshiftSpec.Contracts)
    (writer : RoundedPowerWriterModel.DivisionPremise) :
    let base := PowerWriter.feelite_decnum.decimal_limb.Uint256.split_decimal_blocks.BASE
    ∀ w : Slice U64, 0 < w.val.length → w.val.length ≤ 4 →
      PowerWriter.feelite_decnum.div_word.div_word_in_place w base =
        feelite_decnum.div_word.div_word_in_place w base := by
  intro base w pos len
  have block : base.val = 10 ^ 19 := by decide +kernel
  have covered : ScaledRadicandSpec.Covered w base :=
    Or.inr (Or.inr ⟨pos, 19, by decide, by decide, block⟩)
  exact (power_writer writer w pos len).trans
    (preparation drop w base (pow10_positive block) covered).symm

theorem product (w out : Slice U64) (d : U64)
    (pos : 0 < w.val.length) (size : w.val.length ≤ out.val.length)
    (power : ∃ k : ℕ, 0 < k ∧ k ≤ 19 ∧ d.val = 10 ^ k) :
    ∃ r q written,
      divWordModel w d = .ok (r, q) ∧
      feelite_decnum.div_word.div_word_in_place w d = .ok (r, q) ∧
      feelite_decnum.div_word.div_word w d out = .ok (r, written) ∧
      written.val.length = out.val.length ∧ written.val.take w.val.length = q.val := by
  obtain ⟨t, dest, separate, length, val, lt⟩ := AggregateDivision.separate w out d pos power size
  obtain ⟨r, q, call, len, value, bound⟩ := WordDivisionTraversal.divide w d (Nat.zero_lt_of_lt lt)
  obtain ⟨same, first⟩ := prefix_agrees len value bound size length val lt
  exact ⟨r, q, dest, model_result len value bound, call, same ▸ separate, length, first⟩

end Feelite.WordDivisionCallers

#print axioms Feelite.WordDivisionCallers.preparation
#print axioms Feelite.WordDivisionCallers.power_writer
#print axioms Feelite.WordDivisionCallers.common_calls
#print axioms Feelite.WordDivisionCallers.product
