import CoreDivision
import CorePadding
import CoreWorld.ArithmeticNormalizePadding
import CoreWorld.QuantizeExtractedWordProof
import CoreWorld.QuantizeWordSearch
import DecimalClassificationProved

namespace Feelite.CoreQuantizeWords

open Aeneas Aeneas.Std
open feelite.Feelite

private theorem strip128 (digits : DecimalClassificationProved.Calls) :
    DecimalQuantizationPremises.StripPaddingPremise (fun c : U128 => c.val) 38
      feelite.U128.Insts.Feelite_decnumFixed_exactNormalizedCoefficient.strip_padding := by
  intro c limit
  obtain ⟨out, removed, run, within, _, value, zero, normal⟩ :=
    ArithmeticNormalizePadding.stripDoubleWordHolds digits.trailing c limit
  refine ⟨out, removed, run, within, ?_, value, zero, normal⟩
  by_cases empty : c.val = 0
  · rw [zero empty]
    decide
  by_contra! beyond
  have positive : 0 < out.val := by
    by_contra! nonpositive
    simp [Nat.eq_zero_of_le_zero nonpositive, empty] at value
  have fit : c.val < 2 ^ 128 := c.hBounds
  have power := Nat.pow_le_pow_right (by decide : 0 < 10) (show 39 ≤ removed.val by omega)
  have lower : 10 ^ removed.val ≤ c.val := by
    change c.val = out.val * 10 ^ removed.val at value
    rw [value]
    exact Nat.le_mul_of_pos_left _ positive
  exact fit.not_ge ((by decide : 2 ^ 128 ≤ 10 ^ 39).trans (power.trans lower))

theorem contracts (fromU32 : DecimalQuantizationPremises.FromU32Premise feelite.I64.Insts.CoreConvertFromU32.from)
    (digits : DecimalClassificationProved.Calls) : DecimalQuantizationPremises.Contracts :=
  DecimalQuantizationMapOrDischarged.complete {
    rPositionHolds := QuantizeWordSearch.premise digits.search
    divWordHolds := CoreDivision.quantize
    fromU32Holds := fromU32
    discard64 := QuantizeExtractedWordProof.discard64
    discard128 := QuantizeExtractedWordProof.discard128
    addOne64 := QuantizeExtractedWordProof.addOne64
    addOne128 := QuantizeExtractedWordProof.addOne128
    addOne256 := QuantizeExtractedWordProof.addOne256
    stripPadding64 := QuantizeExtractedWordProof.stripPadding64
    stripPadding128 := strip128 digits
    stripPadding256 := CorePadding.padding digits.trailing digits.widening digits.search }

end Feelite.CoreQuantizeWords
