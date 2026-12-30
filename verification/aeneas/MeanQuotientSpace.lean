import MeanQuotientSpec

namespace Feelite.MeanQuotient

open Aeneas Aeneas.Std
open MeanQuotientSpec

private theorem negativeShift (e : I64) (t : I32) (hshift : e.val < t.val) :
    ∃ p : U128, 1 ≤ p.val ∧ p.val = (t.val - e.val).toNat := by
  have he : -9223372036854775808 ≤ e.val := by
    simpa only [IScalar.rMin_eq_min, IScalar.min_IScalarTy_I64_eq, I64.min_eq]
      using e.hrBounds.1
  have ht : t.val ≤ 2147483647 := by
    simpa only [IScalar.rMax_eq_max, IScalar.max_IScalarTy_I32_eq, I32.max_eq]
      using t.hrBounds.2
  have hfits : (t.val - e.val).toNat < 2 ^ 128 := by omega
  refine ⟨U128.ofNatCore _ hfits, ?_, rfl⟩
  change 1 ≤ (t.val - e.val).toNat
  omega

theorem space : SpaceStatement := by
  intro s d w r e t hstart hreserve
  have hwidth := hstart.width
  constructor
  · intro hshift
    have hcarry : d.val ≠ 1 ∨ e.val < t.val := Or.inr hshift
    simp only [extra, ite_eq_left hcarry] at hreserve
    exact ⟨by omega, negativeShift e t hshift⟩
  · intro _ hnonzero
    have hdivisor : d.val ≠ 1 := by
      intro hone
      have hrem := hstart.bound
      omega
    have hcarry : d.val ≠ 1 ∨ e.val < t.val := Or.inl hdivisor
    simp only [extra, ite_eq_right hdivisor, ite_eq_left hcarry] at hreserve
    omega

end Feelite.MeanQuotient
