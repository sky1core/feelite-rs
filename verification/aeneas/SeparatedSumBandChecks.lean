import SeparatedSumBandSpec
import ExactDecimalArithmeticGap
import Batteries.Tactic.OpenPrivate

namespace Feelite.SeparatedSumBandChecks

open Aeneas.Std ExactDecimalArithmeticSpec SeparatedSumBandSpec ExactDecimalArithmeticProof
open private noStorage_of_large_coefficient from ExactDecimalArithmeticGap

theorem pair_rejects_constant (result : Result Bool) : ¬ Pair (fun _ => result) := by
  intro h
  obtain ⟨a, ha, ea, _⟩ := h 77#u128 (by decide)
  obtain ⟨b, hb, eb, _⟩ := h 78#u128 (by decide)
  have same := Result.ok_injective (ha.symm.trans hb)
  exact (by decide : ¬ 78 ≤ (77#u128).val) (ea.mp (same.trans (eb.mpr (by decide))))

theorem bands_reject_constant (result : Result Bool) : ¬ Bands (fun _ _ _ => result) := by
  intro h
  obtain ⟨a, ha, ea, _⟩ := h 96#u128 21#u128 19#u128 1
    (by decide) (by decide) (by decide) rfl rfl
  obtain ⟨b, hb, eb, _⟩ := h 97#u128 21#u128 19#u128 1
    (by decide) (by decide) (by decide) rfl rfl
  have same := Result.ok_injective (ha.symm.trans hb)
  exact (by decide : ¬ 20 * 1 + 77 ≤ (96#u128).val) (ea.mp (same.trans (eb.mpr (by decide))))

theorem last_fitting_gaps :
    FitsStorage (Total 1 1 0 77) ∧
    (10 : Int) ^ 19 < 2 ^ 64 ∧ FitsStorage (Total (10 ^ 19) 1 0 96) := by
  exact ⟨⟨10 ^ 77 + 1, 0, by decide, by decide, by decide, by decide +kernel⟩, by decide,
    ⟨10 ^ 77 + 1, 19, by decide, by decide, by decide, by decide +kernel⟩⟩

theorem zero_gap_can_overflow : ¬ FitsStorage (Total 1 (2 ^ 256 - 1) 0 0) := by
  have h : Total 1 (2 ^ 256 - 1) 0 0 = decimalValue (2 ^ 256) 0 := by decide +kernel
  rw [h]
  exact noStorage_of_large_coefficient (by decide) (by decide)

#print axioms pair_rejects_constant
#print axioms bands_reject_constant
#print axioms last_fitting_gaps
#print axioms zero_gap_can_overflow

end Feelite.SeparatedSumBandChecks
