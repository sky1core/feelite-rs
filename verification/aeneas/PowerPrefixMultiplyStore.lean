import PowerPrefixMultiplyDefs

namespace Feelite.PowerPrefixMultiply

open Aeneas Aeneas.Std Result
open PowerPrefixMultiplySpec

theorem result_ok {α : Type} {r : Result α} {P : α → Prop} (h : r ⦃ P ⦄) :
    ∃ x, r = .ok x ∧ P x := by
  cases r with
  | ret x => exact ⟨x, rfl, (WP.spec_ok x).1 h⟩
  | vis _ _ => simp only [WP.spec_vis] at h
  | div => simp only [WP.spec_div] at h

private theorem written_set (xs : Digits) (i : Usize) (d : U8) :
    Written xs (xs.set i d) i.val d.val := by
  have hlen : (xs.set i d).val.length = xs.val.length := by simp
  refine ⟨hlen, ?_⟩
  intro j hj
  have hj' : j < (xs.set i d).val.length := hlen.symm ▸ hj
  rw [digit, dite_eq_left hj', digit, dite_eq_left hj]
  simp only [Slice.set_val_eq, List.getElem_set]
  by_cases h : j = i.val
  · simp [h]
  · simp [h, Ne.symm h]

private theorem loss (p k : Usize) (xs : Digits) (lost : Bool)
    (hp : 0 < p.val) (hs : xs.val.length = p.val) :
    (if k >= p then do
        let i ← k % p
        let x ← Slice.index_usize xs i
        ok (lost || (x != 0#u8))
      else ok lost) = ok (dropFlag p.val k.val lost xs) := by
  unfold dropFlag
  by_cases h : p.val ≤ k.val
  · have h' : k >= p := h
    obtain ⟨i, hi, hv⟩ := result_ok (UScalar.rem_spec k (y := p) hp.ne')
    have hidx : i.val < xs.val.length := by rw [hv, hs]; exact Nat.mod_lt _ hp
    obtain ⟨x, hx, hxv⟩ := result_ok (Slice.index_usize_spec xs i hidx)
    simp only [ite_eq_left h', ite_eq_left h, hi, bind_ok, hx, ← hv, digit, dite_eq_left hidx, ← hxv]
    by_cases hz : x = 0#u8
    · simp [hz]
    · have hzv : x.val ≠ 0 := fun e => hz ((UScalar.eq_equiv x (0#u8)).2 e)
      simp [hz, hzv]
  · have h' : ¬ k >= p := h
    simp only [ite_eq_right h', ite_eq_right h]

theorem store (p k : Usize) (xs : Digits) (lost : Bool) (sum : U64)
    (hp : 0 < p.val) (hs : xs.val.length = p.val) (hk : k.val + 1 ≤ Usize.max) :
    ∃ (idx : Usize) (rem : U64) (ys : Digits) (carry : U64) (next : Usize),
      (if k >= p then do
          let i ← k % p
          let x ← Slice.index_usize xs i
          ok (lost || (x != 0#u8))
        else ok lost) = ok (dropFlag p.val k.val lost xs) ∧
      sum % 10#u64 = ok rem ∧ k % p = ok idx ∧
      Slice.update xs idx (UScalar.cast .U8 rem) = ok ys ∧
      sum / 10#u64 = ok carry ∧ k + 1#usize = ok next ∧
      Written xs ys (k.val % p.val) (sum.val % 10) ∧
      carry.val = sum.val / 10 ∧ next.val = k.val + 1 := by
  obtain ⟨idx, hi, hi'⟩ := result_ok (UScalar.rem_spec k (y := p) hp.ne')
  have hidx : idx.val < xs.val.length := by rw [hi', hs]; exact Nat.mod_lt _ hp
  obtain ⟨rem, hr, hr'⟩ := result_ok (UScalar.rem_spec sum (y := 10#u64) (by decide))
  have hrem : rem.val = sum.val % 10 := hr'
  have hd : (UScalar.cast .U8 rem).val = sum.val % 10 := by
    rw [UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by
      change rem.val < 256
      omega), hrem]
  obtain ⟨ys, hw, hys⟩ := result_ok (Slice.update_spec xs idx (UScalar.cast .U8 rem) hidx)
  obtain ⟨carry, hc, hcv⟩ := UScalar.div_spec sum (y := 10#u64) (by decide)
  obtain ⟨next, hn, hnv⟩ := result_ok (Usize.add_spec (x := k) (y := 1#usize) hk)
  refine ⟨idx, rem, ys, carry, next, loss p k xs lost hp hs, hr, hi, hw, hc, hn, ?_, hcv, hnv⟩
  rw [hys, ← hi', ← hd]
  exact written_set _ _ _

end Feelite.PowerPrefixMultiply
