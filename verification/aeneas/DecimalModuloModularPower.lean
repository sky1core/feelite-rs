import DecimalModuloDivision
import Mathlib.Data.Nat.ModEq

namespace Feelite.DecimalModuloProof
open Aeneas Aeneas.Std Result ControlFlow
open DecimalModuloSpec DecimalModuloPremises
open feelite_decnum

theorem remainder_correct (c : Contracts) (a d : Uint256) (hd : 0 < coefficientValue d) :
    ∃ r, fixed_modulo.remainder a d = .ok r ∧
      coefficientValue r = coefficientValue a % coefficientValue d := by
  obtain ⟨q, r, he, hv⟩ := division_remainder_correct c a d hd (Or.inl (uint256_length a))
  unfold fixed_modulo.remainder
  rw [he, Std.bind_ok]
  exact ⟨r, rfl, hv⟩

theorem multiply_mod_correct (c : Contracts) (a b d : Uint256) (hd : 0 < coefficientValue d) :
    ∃ r, fixed_modulo.multiply_mod a b d = .ok r ∧
      coefficientValue r = coefficientValue a * coefficientValue b % coefficientValue d := by
  obtain ⟨out, hprod, hv⟩ := product_correct c a b
  obtain ⟨q, r, hdiv, hval⟩ := division_remainder_correct c out d hd (Or.inr out.property)
  unfold fixed_modulo.multiply_mod
  rw [hprod, Std.bind_ok, hdiv, Std.bind_ok]
  exact ⟨r, rfl, hval.trans (by rw [hv])⟩

private theorem shifted_loop_correct (c : Contracts) (d r factor : Uint256) (n : U64)
    (hd : 0 < coefficientValue d) (hr : coefficientValue r < coefficientValue d) :
    fixed_modulo.shifted_remainder_loop n d r factor
      ⦃ out => coefficientValue out =
        (coefficientValue r * coefficientValue factor^n.val) % coefficientValue d ⦄ := by
  let m := coefficientValue d
  let target := (coefficientValue r * coefficientValue factor^n.val) % m
  let inv (s : U64 × Uint256 × Uint256) : Prop :=
    coefficientValue s.2.1 < m ∧ (coefficientValue s.2.1 * coefficientValue s.2.2^s.1.val) % m = target
  unfold fixed_modulo.shifted_remainder_loop
  apply loop.spec_decr_nat (fun s : U64 × Uint256 × Uint256 => s.1.val) inv (fun o => coefficientValue o = target)
  · rintro ⟨shift, rem, f⟩ ⟨hrem, heq⟩
    dsimp only at hrem heq
    unfold fixed_modulo.shifted_remainder_loop.body
    simp only [bne_iff_ne]
    by_cases hshift : shift = 0#u64
    · rw [ite_eq_right (not_not_intro hshift), WP.spec_ok]
      rw [hshift] at heq
      simpa [Nat.mod_eq_of_lt hrem] using heq
    · rw [ite_eq_left hshift, is_zero_correct, Std.bind_ok]
      by_cases hz : coefficientValue rem = 0
      · simp only [hz, decide_true, ite_true, WP.spec_ok]
        simpa [hz] using heq
      · simp only [hz, decide_false, Bool.false_eq_true, ↓reduceIte, Std.lift, Std.bind_ok]
        let t := (shift &&& 1#u64)
        have ht : t.val = shift.val % 2 := val_and_one shift
        have hm : (if t ≠ 0#u64 then fixed_modulo.multiply_mod rem f d else ok rem)
            ⦃ rem' => coefficientValue rem' < m ∧
              (coefficientValue rem' : Nat) ≡
                coefficientValue rem * coefficientValue f^(shift.val % 2) [MOD m] ⦄ := by
          by_cases ht0 : t = 0#u64
          · rw [ite_eq_right (not_not_intro ht0), WP.spec_ok]
            have hzero : shift.val % 2 = 0 := ht.symm.trans (by rw [ht0]; rfl)
            exact ⟨hrem, by rw [hzero, pow_zero, Nat.mul_one]⟩
          · rw [ite_eq_left ht0]
            obtain ⟨r', hrun, hv⟩ := multiply_mod_correct c rem f d hd
            rw [hrun, WP.spec_ok]
            have hne : t.val ≠ 0 := fun hv => ht0 ((UScalar.eq_equiv ..).mpr hv)
            have hodd : shift.val % 2 = 1 := by omega
            exact ⟨hv ▸ Nat.mod_lt _ hd, by rw [hodd, pow_one, hv]; exact Nat.mod_modEq _ _⟩
        apply WP.spec_bind hm
        rintro rem' ⟨hrem', hmod⟩
        apply WP.spec_bind (U64.ShiftRight_IScalar_spec shift 1#i32 (by decide) (by decide))
        rintro half ⟨hh, _⟩
        have hhalf : half.val = shift.val / 2 := hh.trans (Nat.shiftRight_eq_div_pow ..)
        have hpos : shift.val ≠ 0 := fun h => hshift ((UScalar.eq_equiv ..).mpr h)
        have hdecr : half.val < shift.val := by omega
        have hcond : ∀ fs, (coefficientValue fs)^half.val ≡
            (coefficientValue f)^ (2 * half.val) [MOD m] →
            inv (half, rem', fs) := by
          intro fs hf
          refine ⟨hrem', ?_⟩
          have hm := hmod.mul hf
          rw [Nat.mul_assoc, ← pow_add, show shift.val % 2 + 2 * half.val = shift.val by omega] at hm
          exact hm.trans heq
        by_cases hhalf0 : half = 0#u64
        · rw [ite_eq_right (not_not_intro hhalf0), WP.spec_ok]
          exact ⟨hcond f (by rw [hhalf0]; rfl), hdecr⟩
        · rw [ite_eq_left hhalf0]
          obtain ⟨ff, hrun, hv⟩ := multiply_mod_correct c f f d hd
          rw [hrun, Std.bind_ok, WP.spec_ok]
          refine ⟨hcond ff ?_, hdecr⟩
          have hf : coefficientValue ff ≡ coefficientValue f ^ 2 [MOD m] := by
            rw [hv, pow_two]
            exact Nat.mod_modEq _ _
          simpa only [pow_mul] using hf.pow half.val
  · exact ⟨hr, rfl⟩

theorem shifted_remainder_correct (c : Contracts) (a d : Uint256) (n : U64)
    (hd : 0 < coefficientValue d) :
    ∃ r, fixed_modulo.shifted_remainder a n d = .ok r ∧
      coefficientValue r = (coefficientValue a * 10^n.val) % coefficientValue d := by
  let m := coefficientValue d
  obtain ⟨r, hrun, hv⟩ := remainder_correct c a d hd
  unfold fixed_modulo.shifted_remainder
  rw [hrun, Std.bind_ok]
  by_cases hn : n = 0#u64
  · rw [ite_eq_left hn]
    exact ⟨r, rfl, by rw [hn]; simpa using hv⟩
  · rw [ite_eq_right hn, is_zero_correct, Std.bind_ok]
    by_cases hr : coefficientValue r = 0
    · simp only [hr, decide_true, ite_true]
      refine ⟨r, rfl, ?_⟩
      rw [← Nat.mod_mul_mod (coefficientValue a) (10 ^ n.val) m, ← hv, hr, Nat.zero_mul, Nat.zero_mod]
    · simp only [hr, decide_false, Bool.false_eq_true, ↓reduceIte]
      let ten := Array.make 4#usize [10#u64, 0#u64, 0#u64, 0#u64]
      have ht : coefficientValue ten = 10 := rfl
      obtain ⟨f, hf, hfval⟩ := remainder_correct c ten d hd
      rw [ht] at hfval
      rw [hf, Std.bind_ok]
      obtain ⟨o, ho, hval⟩ := checked
        (shifted_loop_correct c d r f n hd (hv ▸ Nat.mod_lt _ hd))
      refine ⟨o, ho, ?_⟩
      have hcong : coefficientValue f ≡ 10 [MOD m] := by rw [hfval]; exact Nat.mod_modEq _ _
      have hcongr : coefficientValue r ≡ coefficientValue a [MOD m] := by rw [hv]; exact Nat.mod_modEq _ _
      exact hval.trans (hcongr.mul (hcong.pow n.val))

end Feelite.DecimalModuloProof
