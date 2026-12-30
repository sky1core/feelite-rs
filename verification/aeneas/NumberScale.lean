import ScaleLoop
import ScaleZero

namespace Feelite.NumberScale
open Aeneas Aeneas.Std Result
open feelite.feelite_decnum
open NumberMultiply (IntrinsicContract)

noncomputable abbrev Scale := decimal_limb.Uint256.scale

private theorem large_shift_overflows (x shift : Nat) (hx : x ≠ 0) (hn : 77 < shift) :
    cap ≤ x * 10^shift := by
  have h : cap ≤ (10 : Nat)^78 := by decide
  have hp : (10 : Nat)^78 ≤ 10^shift := Nat.pow_le_pow_right (by decide) (by omega)
  have hm : 10^shift ≤ x * 10^shift := by
    simpa only [Nat.one_mul] using Nat.mul_le_mul_right (10^shift) (show 1 ≤ x by omega)
  exact h.trans (hp.trans hm)

theorem scale_correct (hmul : IntrinsicContract)
    (hfirst : FirstMutContract) (x : Uint256) (n : U64) :
    ∃ (y : Uint256) (fits : Bool),
      Scale x n = .ok (y, fits) ∧
      (fits = true ↔ V x.val * 10^n.val < cap) ∧
      (fits = true → V y.val = V x.val * 10^n.val) ∧
      (fits = false → V y.val = 0) := by
  have hlen := (x : Array U64 4#usize).property
  let z : Uint256 := Array.repeat 4#usize 0#u64
  have hzv : V z.val = 0 := zero_array_value
  unfold Scale decimal_limb.Uint256.scale
  rw [is_zero_exact, Aeneas.Std.bind_ok]
  by_cases hzero : V x.val = 0
  · simp only [hzero, decide_true, ite_true, Nat.zero_mul]
    exact ⟨x, true, rfl, by simp [cap], fun _ => hzero, by simp⟩
  simp only [hzero, decide_false, Bool.false_eq_true, ite_false]
  by_cases hn : n = 0#u64
  · subst n
    simp only [ite_true]
    refine ⟨x, true, rfl, ?_, ?_, by simp⟩
    · simp only [true_iff]
      change V x.val * 10^0 < cap
      simpa only [Nat.pow_zero, Nat.mul_one] using V_bound _ hlen
    · intro _
      change V x.val = V x.val * 10^0
      simp
  simp only [hn, ite_false, gt_iff_lt]
  rw [decimal_limb.MAX_POWER10_SHIFT]
  by_cases hbig : (77#u64) < n
  · rw [ite_eq_left hbig]
    have h := large_shift_overflows (V x.val) n.val hzero (by scalar_tac)
    exact ⟨z, false, rfl, by simp [Nat.not_lt.mpr h], by simp, fun _ => hzv⟩
  rw [ite_eq_right hbig]
  let s := Array.to_slice (x : Array U64 4#usize)
  have hsv : s.val = x.val := Array.val_to_slice _
  have hs : s.length = 4 := by
    change s.val.length = 4
    rw [hsv]
    exact hlen
  have hp := scale_words_full hmul hfirst s hs n
  obtain ⟨⟨used, carry, words⟩, hloop, _, hwords, hgood, hbad⟩ := ok_of_spec hp
  have hf : decimal_limb.scale_words s 4#usize n = .ok ((used, carry), words) := by
    unfold decimal_limb.scale_words
    rw [hloop, Aeneas.Std.bind_ok]
    rfl
  simp only [Array.to_slice_mut, Aeneas.Std.lift, Aeneas.Std.bind_ok]
  change ∃ (y : Uint256) (fits : Bool),
    Aeneas.Std.bind (decimal_limb.scale_words s 4#usize n) (fun pair =>
      if pair.1.2 = 0#u64 then .ok (Array.from_slice x pair.2, true) else .ok (z, false)) =
      .ok (y, fits) ∧
    (fits = true ↔ V x.val * 10^n.val < cap) ∧
    (fits = true → V y.val = V x.val * 10^n.val) ∧
    (fits = false → V y.val = 0)
  rw [hf, Aeneas.Std.bind_ok]
  rw [hsv] at hgood hbad
  by_cases hc : carry = 0#u64
  · rw [ite_eq_left hc]
    let y := Array.from_slice (x : Array U64 4#usize) words
    have hy : y.val = words.val := Array.from_slice_val _ _ hwords
    refine ⟨y, true, rfl, ?_, ?_, by simp⟩
    · simp only [true_iff]
      rw [← hgood hc]
      exact V_bound _ hwords
    · intro _
      rw [hy]
      exact hgood hc
  · rw [ite_eq_right hc]
    have hh := hbad hc
    exact ⟨z, false, rfl, by simp [Nat.not_lt.mpr hh], by simp, fun _ => hzv⟩

#print axioms large_shift_overflows
#print axioms scale_correct

end Feelite.NumberScale
