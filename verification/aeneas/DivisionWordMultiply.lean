import DivisionCarry
import DivisionFactors

namespace Feelite.DivisionProof

open Aeneas Aeneas.Std Result ControlFlow
open Feelite.DivisionSpec Feelite.DivisionCorePremises
open feelite_decnum feelite_decnum.fixed_division

def FitsCoefficient (value : Nat) : Option Uint256 → Prop
  | some q => coefficientValue q = value
  | none => capacity ≤ value

theorem multiply_word_correct (c : Contracts) (n : Uint256) (factor : U64) :
    ∃ q, wide.multiply_word n factor = .ok q ∧
      FitsCoefficient (coefficientValue n * factor.val) q := by
  obtain ⟨carry, low, hr, hl, hv⟩ :=
    multiply_add_correct c.1.carryingMulAdd n.to_slice factor 0#u64
  have hl' : low.val.length = 4 := hl.trans (uint256_slice_length n)
  have val : coefficientValue (Array.from_slice n low) + carry.val * capacity =
      coefficientValue n * factor.val := by
    rw [coefficient_words, Array.from_slice_val _ _ hl']
    change wordsValue low.val + carry.val * radix ^ 4 = _
    simpa only [uint256_slice_length, slice_array_val, uint256_length, ← coefficient_words,
      show (0#u64).val = 0 from rfl, Nat.add_zero] using hv
  unfold wide.multiply_word decimal_limb.Uint256.mul_word decimal_limb.Uint256.mul_word_with_carry
  simp only [Array.to_slice_mut, Std.lift, Std.bind_ok]
  change ∃ q, Std.bind (Std.bind (Std.bind (radix_carry.multiply_add n.to_slice factor 0#u64)
    (fun (carry, low) => .ok (Array.from_slice n low, carry)))
    (fun (low, carry) => .ok (low, decide (carry = 0#u64))))
    (fun (low, fits) => if fits then .ok (some low) else .ok none) = .ok q ∧ _
  rw [hr, Std.bind_ok, Std.bind_ok, Std.bind_ok]
  dsimp only
  by_cases h : carry = 0#u64
  · simp only [h, decide_true, ite_true]
    exact ⟨_, rfl, by simpa [h, FitsCoefficient] using val⟩
  · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte]
    refine ⟨none, rfl, ?_⟩
    have hpos : 1 ≤ carry.val := by
      have hn : carry.val ≠ 0 := fun he => h ((UScalar.eq_equiv ..).mpr he)
      omega
    have hmul := Nat.mul_le_mul_right capacity hpos
    simp only [Nat.one_mul] at hmul
    unfold FitsCoefficient
    omega

private theorem multiply_factor_loop_correct (c : Contracts) (n : Uint256) (count : U32)
    (factor : U64) (chunk : U32) (power : U64)
    (hf : 1 ≤ factor.val) (hc : 0 < chunk.val)
    (hp : factor.val ^ chunk.val < radix) (hpower : power.val = factor.val ^ chunk.val) :
    ∃ q, wide.multiply_factor_loop n factor count chunk power = .ok q ∧
      FitsCoefficient (coefficientValue n * factor.val ^ count.val) q := by
  let post := FitsCoefficient (coefficientValue n * factor.val ^ count.val)
  let inv (s : Uint256 × U32) : Prop :=
    coefficientValue s.1 * factor.val ^ s.2.val = coefficientValue n * factor.val ^ count.val
  apply checked
  unfold wide.multiply_factor_loop
  apply loop.spec_decr_nat (fun s : Uint256 × U32 => s.2.val) inv post
  · rintro ⟨current, remaining⟩ hcurrent
    unfold wide.multiply_factor_loop.body
    dsimp only at hcurrent ⊢
    by_cases hle : chunk ≤ remaining
    · rw [ite_eq_left hle]
      have hle' : chunk.val ≤ remaining.val := hle
      apply WP.spec_bind
      · obtain ⟨q, hq, hv⟩ := multiply_word_correct c current power
        exact show wide.multiply_word current power ⦃ q =>
          FitsCoefficient (coefficientValue current * power.val) q ⦄ from by rwa [hq, WP.spec_ok]
      intro q hq
      have hb := c.1.branch q
      change feelite_decnum.core.option.Option.Insts.CoreOpsTry_traitTry.branch q = _ at hb
      rw [hb]
      have he : factor.val ^ remaining.val = power.val *
          factor.val ^ (remaining.val - chunk.val) := by
        rw [hpower, ← pow_add, Nat.add_sub_of_le hle']
      cases q with
      | none =>
        have hr := c.1.fromResidual
        change feelite_decnum.core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual
          Uint256 none = _ at hr
        simp only [branchModel, hr, Std.bind_ok, WP.spec_ok]
        change capacity ≤ coefficientValue current * power.val at hq
        change capacity ≤ coefficientValue n * factor.val ^ count.val
        rw [← hcurrent, he, ← mul_assoc]
        exact hq.trans (Nat.le_mul_of_pos_right _ (pow_pos (by omega) _))
      | some out =>
        simp only [branchModel, Std.bind_ok]
        apply WP.spec_bind (U32.sub_spec (x := remaining) (y := chunk) hle')
        rintro rest ⟨hrest, _⟩
        rw [WP.spec_ok]
        change (coefficientValue out * factor.val ^ rest.val = _) ∧ rest.val < remaining.val
        change coefficientValue out = _ at hq
        change rest.val = remaining.val - chunk.val at hrest
        exact ⟨by rw [hq, hrest, mul_assoc, ← he, hcurrent], by omega⟩
    · rw [ite_eq_right hle]
      have hlt : remaining.val < chunk.val := by
        exact Nat.lt_of_not_ge (fun h => hle h)
      by_cases hz : remaining = 0#u32
      · simp only [hz, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
        change coefficientValue current = _
        simpa [inv, hz] using hcurrent
      · have hb : (remaining != 0#u32) = true := by simpa only [bne_iff_ne] using hz
        rw [ite_eq_left hb]
        obtain ⟨p, hrun, hval⟩ := c.1.pow factor remaining
          ((Nat.pow_le_pow_right hf hlt.le).trans_lt hp)
        change feelite_decnum.core.num.U64.pow factor remaining = _ at hrun
        rw [hrun, Std.bind_ok]
        obtain ⟨q, hq, hv⟩ := multiply_word_correct c current p
        rw [hq, Std.bind_ok]
        have hb := c.1.branch q
        change feelite_decnum.core.option.Option.Insts.CoreOpsTry_traitTry.branch q = _ at hb
        rw [hb]
        have hr := c.1.fromResidual
        change feelite_decnum.core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual
          Uint256 none = _ at hr
        rw [hval, hcurrent] at hv
        cases q <;> simpa only [branchModel, hr, Std.bind_ok, WP.spec_ok] using hv
  · rfl

theorem multiply_factor_correct (c : Contracts) (n : Uint256) (count : U32)
    (factor : U64) (hfactor : factor = 2#u64 ∨ factor = 5#u64) :
    ∃ q, wide.multiply_factor n factor count = .ok q ∧
      FitsCoefficient (coefficientValue n * factor.val ^ count.val) q := by
  let chunk := if factor = 2#u64 then 63#u32 else 27#u32
  have ⟨hf, hc, hp⟩ : 1 ≤ factor.val ∧ 0 < chunk.val ∧ factor.val ^ chunk.val < radix := by
    rcases hfactor with rfl | rfl
    all_goals decide +kernel
  unfold wide.multiply_factor
  have hchunk : (if factor = 2#u64 then .ok 63#u32 else .ok 27#u32 : Result U32) = .ok chunk := by
    by_cases h : factor = 2#u64 <;> simp [chunk, h]
  rw [hchunk, Std.bind_ok]
  obtain ⟨p, h, hv⟩ := c.1.pow factor chunk hp
  change feelite_decnum.core.num.U64.pow factor chunk = _ at h
  rw [h, Std.bind_ok]
  exact multiply_factor_loop_correct c n count factor chunk p hf hc hp hv

private theorem scalar_shift_factor {ty : UScalarTy} (n : UScalar ty) (count : U32)
    (nonzero : n.val ≠ 0) (fits : n.val * 2 ^ count.val < 2 ^ ty.numBits) :
    (UScalar.wrapping_shl n count).val = n.val * 2 ^ count.val := by
  have shiftFits : count.val < ty.numBits := by
    by_contra! large
    exact (not_le_of_gt fits) ((Nat.pow_le_pow_right (by decide) large).trans
      (Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero nonzero)))
  change (UScalar.wrapping_shl n count).bv.toNat = _
  rw [UScalar.wrapping_shl_bv_eq, Nat.mod_eq_of_lt shiftFits]
  change (n.bv <<< count.val).toNat = _
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
  exact Nat.mod_eq_of_lt fits

private theorem scalar_five_factor {ty : UScalarTy} (n power : UScalar ty) (count : U32)
    (vp : power.val = 5 ^ count.val % 2 ^ ty.numBits)
    (fits : n.val * 5 ^ count.val < 2 ^ ty.numBits) :
    (UScalar.wrapping_mul n power).val = n.val * 5 ^ count.val := by
  rw [UScalar.wrapping_mul_val_eq, UScalar.size_def, vp, Nat.mul_mod_mod]
  exact Nat.mod_eq_of_lt fits

theorem multiply_factor_word (c : Contracts) (n : U64) (factor : decimal_factors.DecimalFactor)
    (count : U32) (nonzero : n.val ≠ 0) (fits : n.val * factorValue factor ^ count.val < 2 ^ 64) :
    ∃ q, U64.Insts.Feelite_decnumFixed_divisionWideDivisionCoefficient.multiply n factor count =
      .ok (some q) ∧ q.val = n.val * factorValue factor ^ count.val := by
  cases factor
  · refine ⟨_, ?_, scalar_shift_factor n count nonzero fits⟩
    simp only [U64.Insts.Feelite_decnumFixed_divisionWideDivisionCoefficient.multiply, Std.lift, Std.bind_ok]
    rfl
  · obtain ⟨power, run, value⟩ := c.1.wrappingPow64 5#u64 count
    change feelite_decnum.core.num.U64.wrapping_pow 5#u64 count = .ok power at run
    refine ⟨_, ?_, scalar_five_factor n power count value fits⟩
    simp only [U64.Insts.Feelite_decnumFixed_divisionWideDivisionCoefficient.multiply,
      run, Std.bind_ok, Std.lift]
    rfl

theorem multiply_factor_double (c : Contracts) (n : U128) (factor : decimal_factors.DecimalFactor)
    (count : U32) (nonzero : n.val ≠ 0) (fits : n.val * factorValue factor ^ count.val < 2 ^ 128) :
    ∃ q, U128.Insts.Feelite_decnumFixed_divisionWideDivisionCoefficient.multiply n factor count =
      .ok (some q) ∧ q.val = n.val * factorValue factor ^ count.val := by
  cases factor
  · refine ⟨_, ?_, scalar_shift_factor n count nonzero fits⟩
    simp only [U128.Insts.Feelite_decnumFixed_divisionWideDivisionCoefficient.multiply, Std.lift, Std.bind_ok]
    rfl
  · obtain ⟨power, run, value⟩ := c.1.wrappingPow128 5#u128 count
    change feelite_decnum.core.num.U128.wrapping_pow 5#u128 count = .ok power at run
    refine ⟨_, ?_, scalar_five_factor n power count value fits⟩
    simp only [U128.Insts.Feelite_decnumFixed_divisionWideDivisionCoefficient.multiply,
      run, Std.bind_ok, Std.lift]
    rfl

theorem multiply_factor_wide (c : Contracts) (n : Uint256)
    (factor : decimal_factors.DecimalFactor) (count : U32) :
    ∃ out, Uint256.Insts.Feelite_decnumFixed_divisionWideDivisionCoefficient.multiply n factor count =
      .ok out ∧ FitsCoefficient (coefficientValue n * factorValue factor ^ count.val) out := by
  cases factor
  · simpa only [Uint256.Insts.Feelite_decnumFixed_divisionWideDivisionCoefficient.multiply,
      Std.bind_ok, show factorValue .Two = (2#u64).val from rfl] using multiply_factor_correct c n count 2#u64 (Or.inl rfl)
  · simpa only [Uint256.Insts.Feelite_decnumFixed_divisionWideDivisionCoefficient.multiply,
      Std.bind_ok, show factorValue .Five = (5#u64).val from rfl] using multiply_factor_correct c n count 5#u64 (Or.inr rfl)

end Feelite.DivisionProof
