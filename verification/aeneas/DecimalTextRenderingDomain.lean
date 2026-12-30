import DecimalTextRenderingDigits
import DecimalTextRenderingMath

namespace Feelite.DecimalTextRenderingDomain

open PublicClassificationSpec (coefficientValue)
open PublicClassificationSpecIndependent (Decimal signedValue Publishable)
open DecimalTextRenderingPlacement DecimalTextRenderingDigits DecimalTextRenderingMath DecimalTextRenderingSpec

theorem public_placement {d : Decimal} (hc : coefficientValue d.coefficient ≠ 0)
    (hp : Publishable (signedValue d)) :
    let raw := digits (coefficientValue d.coefficient)
    DigitShape raw d.exponent.val ∧ Plain (signedValue d) (placed d.negative raw d.exponent.val) := by
  let raw := digits (coefficientValue d.coefficient)
  obtain ⟨m, hn, ht, hs⟩ := normalized_digits (d := d) hc
  have hm : m ≠ 0 := fun h => hn.1 (by rw [h]; exact dvd_zero _)
  have hw : (trimmed raw).length = (Nat.digits 10 m.natAbs).length := by
    rw [show trimmed raw = digits m.natAbs from ht]
    simp only [digits, List.length_map, List.length_reverse]
  obtain ⟨hd, hi, hf⟩ := normal_bounds hp hn
  have hpos : 0 < (Nat.digits 10 m.natAbs).length :=
    List.length_pos_iff.mpr (Nat.digits_ne_nil_iff_ne_zero.mpr (by omega))
  obtain ⟨hl, ha⟩ := digits_shape hc
  refine ⟨⟨hl, ha, ?_, ?_, hf⟩, Or.inr ⟨m, adjusted raw d.exponent.val, hn, ?_⟩⟩
  · rw [hw]
    exact ⟨hpos, hd⟩
  · rw [hw]
    exact hi
  · rw [placed, ht, hs]
    exact place_normal m _ hm

end Feelite.DecimalTextRenderingDomain
