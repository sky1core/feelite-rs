import ScalarRewrites
import NumberScale
import NumberCmp
import IntegerProjectionDiscard
import Batteries.Tactic.OpenPrivate

namespace Feelite.NumberMagnitude

open Aeneas Aeneas.Std Result
open feelite.feelite_decnum
open NumberScale (V cap)
def unsignedAt (q : Int) (x : Uint256) (e : I64) : Nat :=
  V x.val * 10 ^ (e.val - q).toNat

theorem cmp_mag_exact (hCmp : NumberCmp.IteratorCmpBoundary.{0,0,0,0})
    (hOrd : NumberCmp.ReferenceOrdBoundary.{0}) (x y : Uint256) :
    ∃ out : I8, Uint256.cmp_mag x y = .ok out ∧
      out.val = Int.sign ((V x.val : Int) - V y.val) := by
  simpa only [NumberCmp.magnitude_eq_target] using
    NumberCmp.cmp_mag_sign hCmp hOrd x y

private theorem natAbs_toNat_of_nonneg (z : Int) (h : 0 ≤ z) : z.natAbs = z.toNat := by
  have hc := Int.natAbs_of_nonneg h
  omega

/-- The magnitude comparison that `fixed_parts_order` evaluates when both signs are equal and
nonzero, with the generated body copied verbatim; `NumberParts` checks by `change` that the
generated model contains exactly this term. -/
noncomputable def magnitudeOrder (x : Uint256) (e : I64) (y : Uint256) (f : I64) : Result I8 :=
  if e = f
  then Uint256.cmp_mag x y
  else
    do
    let shift ←
      if e < f
      then
        do
        let i ← lift (IScalar.hcast .U64 f)
        let i1 ← lift (IScalar.hcast .U64 e)
        ok (core.num.U64.wrapping_sub i i1)
      else
        do
        let i ← lift (IScalar.hcast .U64 e)
        let i1 ← lift (IScalar.hcast .U64 f)
        ok (core.num.U64.wrapping_sub i i1)
    if e > f
    then
      let (v, ok1) ← decimal_limb.Uint256.scale x shift
      if ok1
      then Uint256.cmp_mag v y
      else ok 1#i8
    else
      let (v, ok1) ← decimal_limb.Uint256.scale y shift
      if ok1
      then Uint256.cmp_mag x v
      else ok (-1)#i8

theorem magnitude_order_correct (h : Contracts) (x : Uint256) (e : I64)
    (y : Uint256) (f : I64) :
    let q := min e.val f.val
    ∃ out : I8, magnitudeOrder x e y f = .ok out ∧
      out.val = Int.sign ((unsignedAt q x e : Int) - unsignedAt q y f) := by
  dsimp only
  unfold magnitudeOrder
  by_cases hef : e = f
  · subst f
    simp only [ite_true, min_self, unsignedAt, Int.sub_self, Int.toNat_zero, Nat.pow_zero,
      Nat.mul_one]
    exact cmp_mag_exact h.iteratorCmp h.referenceOrd x y
  rw [ite_eq_right hef]
  simp only [Std.lift, Std.bind_ok]
  have shift_correct :
      ∃ d : U64, (if e < f
        then ok (core.num.U64.wrapping_sub (IScalar.hcast .U64 f) (IScalar.hcast .U64 e))
        else ok (core.num.U64.wrapping_sub (IScalar.hcast .U64 e) (IScalar.hcast .U64 f))) = ok d ∧
        d.val = (e.val - f.val).natAbs := by
    by_cases hlt : e < f
    · rw [ite_eq_left hlt]
      have hle : e.val ≤ f.val := by scalar_tac
      refine ⟨_, rfl, ?_⟩
      rw [ScalarRewrites.wrapping_sub_cast_val _ _ hle,
        ← Int.natAbs_neg (e.val - f.val), Int.neg_sub,
        natAbs_toNat_of_nonneg _ (Int.sub_nonneg.mpr hle)]
    · rw [ite_eq_right hlt]
      have hle : f.val ≤ e.val := by scalar_tac
      refine ⟨_, rfl, ?_⟩
      rw [ScalarRewrites.wrapping_sub_cast_val _ _ hle,
        natAbs_toNat_of_nonneg _ (Int.sub_nonneg.mpr hle)]
  obtain ⟨d, hr, hd⟩ := shift_correct
  rw [hr, Aeneas.Std.bind_ok]
  by_cases hgt : e > f
  · rw [ite_eq_left hgt]
    have hv : f.val ≤ e.val := by scalar_tac
    have hk : d.val = (e.val - f.val).toNat := hd.trans
      (natAbs_toNat_of_nonneg _ (Int.sub_nonneg.mpr hv))
    simp only [min_eq_right hv, unsignedAt, Int.sub_self, Int.toNat_zero, Nat.pow_zero, Nat.mul_one]
    obtain ⟨v, fits, hv, hs, hval, _⟩ := NumberScale.scale_correct h.intrinsic h.firstMut x d
    change decimal_limb.Uint256.scale x d = .ok (v, fits) at hv
    rw [hv, Aeneas.Std.bind_ok]
    cases fits with
    | false =>
      have hc : cap ≤ V x.val * 10^d.val := Nat.le_of_not_lt (fun k => Bool.false_ne_true (hs.2 k))
      have hy := NumberScale.V_bound y.val (y : Array U64 4#usize).property
      have hpos : 0 < (↑(V x.val * 10^d.val) : Int) - V y.val := by omega
      refine ⟨1#i8, ?_, ?_⟩
      · rfl
      · rw [← hk, Int.sign_eq_one_of_pos hpos]
        rfl
    | true =>
      obtain ⟨o, ho, hos⟩ := cmp_mag_exact h.iteratorCmp h.referenceOrd v y
      refine ⟨o, ?_, ?_⟩
      · exact ho
      · simpa only [hval rfl, hk] using hos
  · rw [ite_eq_right hgt]
    have hv : e.val ≤ f.val := by scalar_tac
    have he : (e.val - f.val).natAbs = (f.val - e.val).natAbs := by
      rw [← Int.natAbs_neg (e.val - f.val), Int.neg_sub]
    have hk : d.val = (f.val - e.val).toNat :=
      hd.trans (he.trans (natAbs_toNat_of_nonneg _ (Int.sub_nonneg.mpr hv)))
    simp only [min_eq_left hv, unsignedAt, Int.sub_self, Int.toNat_zero, Nat.pow_zero, Nat.mul_one]
    obtain ⟨v, fits, hv, hs, hval, _⟩ := NumberScale.scale_correct h.intrinsic h.firstMut y d
    change decimal_limb.Uint256.scale y d = .ok (v, fits) at hv
    rw [hv, Aeneas.Std.bind_ok]
    cases fits with
    | false =>
      have hc : cap ≤ V y.val * 10^d.val := Nat.le_of_not_lt (fun k => Bool.false_ne_true (hs.2 k))
      have hx := NumberScale.V_bound x.val (x : Array U64 4#usize).property
      have hneg : (↑(V x.val) : Int) - V y.val * 10^d.val < 0 := by
        change (↑(V x.val) : Int) - ↑(V y.val * 10^d.val) < 0
        omega
      refine ⟨(-1)#i8, ?_, ?_⟩
      · rfl
      · rw [← hk, Int.sign_eq_neg_one_of_neg]
        · rfl
        · exact hneg
    | true =>
      obtain ⟨o, ho, hos⟩ := cmp_mag_exact h.iteratorCmp h.referenceOrd x v
      refine ⟨o, ?_, ?_⟩
      · exact ho
      · simpa only [hval rfl, hk] using hos

#print axioms cmp_mag_exact
#print axioms natAbs_toNat_of_nonneg
#print axioms magnitude_order_correct

open ExactComparisonPremiseModels NumberCompareTarget
open private coefficient_u128_correct power10_u128_correct from IntegerProjectionDiscard

private theorem ordering_sign_u128 (a b : U128) :
    ∃ out, fixed_compare.ordering_sign (compare a.val b.val) = .ok out ∧
      out.val = Int.sign ((a.val : Int) - b.val) := by
  cases h : compare a.val b.val with
  | lt =>
    have hv := Nat.compare_eq_lt.mp h
    exact ⟨(-1)#i8, rfl, (Int.sign_eq_neg_one_of_neg (by omega)).symm⟩
  | eq =>
    have hv := Nat.compare_eq_eq.mp h
    exact ⟨0#i8, rfl, by simp [hv]⟩
  | gt =>
    have hv := Nat.compare_eq_gt.mp h
    exact ⟨1#i8, rfl, (Int.sign_eq_one_of_pos (by omega)).symm⟩

private theorem checked_scale_order (a b factor : U128) :
    ∃ out, (match U128.checked_mul a factor with
      | none => Result.ok 1#i8
      | some aligned => fixed_compare.ordering_sign (compare aligned.val b.val)) = .ok out ∧
      out.val = Int.sign ((↑(a.val * factor.val) : Int) - b.val) := by
  have spec := U128.checked_mul_bv_spec a factor
  cases h : U128.checked_mul a factor with
  | none =>
    rw [h] at spec
    have bound := U128.le_max b
    rw [U128.max_eq] at spec
    exact ⟨1#i8, rfl, (Int.sign_eq_one_of_pos (by omega)).symm⟩
  | some aligned =>
    rw [h] at spec
    simpa only [← spec.2.1] using ordering_sign_u128 aligned b

private theorem narrowScale (h : IntrinsicPremise feelite.core.num.U64.carrying_mul_add)
    (high : U128) (gap : U64) (low : U128) :
    ∃ out, fixed_compare.scaled_narrow_order high gap low = .ok out ∧
      out.val = Int.sign ((↑(high.val * 10 ^ gap.val) : Int) - low.val) := by
  unfold fixed_compare.scaled_narrow_order
  by_cases zero : gap = 0#u64
  · simpa [zero, Std.lift, Std.bind_ok] using ordering_sign_u128 high low
  · rw [ite_eq_right zero]
    simp only [Std.lift, Std.bind_ok]
    let chunk := core.convert.num.FromU64U32.from decimal_limb.POWER10_CHUNK_DIGITS
    have chunkVal : chunk.val = 19 := by
      unfold chunk decimal_limb.POWER10_CHUNK_DIGITS
      exact U32.cast_U64_val_eq _
    obtain ⟨n, run, val⟩ := NumberScale.ok_of_spec
      (U64.mul_spec (x := 2#u64) (y := chunk) (by rw [chunkVal, U64.max_eq]; decide))
    have same : n = 38#u64 := (UScalar.eq_equiv _ _).2 (by rw [val, chunkVal]; rfl)
    rw [same] at run
    change ∃ out, Std.bind (2#u64 * chunk) _ = .ok out ∧ _
    rw [run, Std.bind_ok]
    by_cases large : 38#u64 < gap
    · rw [ite_eq_left large]
      by_cases hz : high = 0#u128
      · simpa [hz] using ordering_sign_u128 high low
      · rw [ite_eq_right hz]
        have nonzero : 0 < high.val := by scalar_tac
        have width : 39 ≤ gap.val := by scalar_tac
        have power := Nat.pow_le_pow_right (show 0 < (10 : Nat) by decide) width
        have scaled : 10 ^ gap.val ≤ high.val * 10 ^ gap.val := by
          simpa only [Nat.one_mul] using Nat.mul_le_mul_right (10 ^ gap.val) nonzero
        have limit := U128.le_max low
        change low.val ≤ 340282366920938463463374607431768211455 at limit
        have sign : 0 < (↑(high.val * 10 ^ gap.val) : Int) - low.val := by omega
        exact ⟨1#i8, rfl, (Int.sign_eq_one_of_pos sign).symm⟩
    · rw [ite_eq_right large]
      let places := UScalar.cast .U32 gap
      have gapBound : gap.val ≤ 38 := by scalar_tac
      have placesVal : places.val = gap.val := by
        dsimp only [places]
        exact UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (show gap.val < 2 ^ 32 by omega)
      have hpow : ∀ a, (∃ factor, decimal_limb.power10_u128 places = .ok factor ∧
          factor.val = 10 ^ gap.val) →
          ∃ out, (Std.bind (decimal_limb.power10_u128 places) fun factor =>
            match U128.checked_mul a factor with
            | none => Result.ok 1#i8
            | some aligned => fixed_compare.ordering_sign (compare aligned.val low.val)) = .ok out ∧
            out.val = Int.sign ((↑(a.val * 10 ^ gap.val) : Int) - low.val) := by
        rintro a ⟨factor, run, value⟩
        rw [run, Std.bind_ok]
        simpa only [value] using checked_scale_order a low factor
      have power : ∃ factor, decimal_limb.power10_u128 places = .ok factor ∧ factor.val = 10 ^ gap.val := by
        rw [← placesVal]
        obtain ⟨factor, run, value⟩ := power10_u128_correct places (placesVal ▸ gapBound)
        refine ⟨factor, ?_, value⟩
        with_unfolding_all exact run
      by_cases short : places ≤ decimal_limb.POWER10_CHUNK_DIGITS
      · rw [ite_eq_left short]
        let maxWord := core.convert.num.FromU128U64.from core.num.U64.MAX
        by_cases single : high ≤ maxWord
        · rw [ite_eq_left single]
          have wordBound : high.val ≤ U64.max := by
            have maxVal : maxWord.val = U64.max := by
              unfold maxWord
              rw [show core.convert.num.FromU128U64.from core.num.U64.MAX =
                UScalar.cast .U128 core.num.U64.MAX from rfl, U64.cast_U128_val_eq, U64.max_eq]
              rfl
            have less : high.val ≤ maxWord.val := by scalar_tac
            omega
          let word := UScalar.cast .U64 high
          have wordVal : word.val = high.val := by
            dsimp only [word]
            exact UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (show high.val < 2 ^ 64 by scalar_tac)
          have placeBound : places.val ≤ 19 := by
            change places.val ≤ (19#u32).val
            scalar_tac
          obtain ⟨power, powRun, powVal⟩ := NumberScale.small_power10_exact places placeBound
          rw [powRun, Std.bind_ok]
          obtain ⟨lo, hi, mulRun, mulVal⟩ := h word power 0#u64
          rw [mulRun, Std.bind_ok, Std.uncurry_apply_pair]
          have pack := coefficient_u128_correct lo hi
          change ∃ packed, decimal_limb.coefficient_u128 lo hi = .ok packed ∧ _ at pack
          obtain ⟨packed, packRun, packVal⟩ := pack
          simp only [packRun, Std.bind_ok]
          have value : packed.val = high.val * 10 ^ gap.val := by
            rw [packVal]
            change lo.val + (2 ^ 64) * hi.val = _
            rw [Nat.mul_comm (2 ^ 64)]
            change lo.val + hi.val * (2 ^ 64) = _ at mulVal
            rw [mulVal, wordVal, powVal, placesVal]
            rfl
          obtain ⟨out, res, correct⟩ := ordering_sign_u128 packed low
          exact ⟨out, res, by simpa only [value] using correct⟩
        · rw [ite_eq_right single]
          exact hpow high power
      · rw [ite_eq_right short]
        exact hpow high power

def signedMagnitude (negative : Bool) (n : Nat) : Int :=
  if negative then -(n : Int) else n

private theorem ordering_sign_i8 (a b : I8) :
    ∃ out, fixed_compare.ordering_sign (core.cmp.impls.OrdI8.cmp a b) = .ok out ∧
      out.val = Int.sign (a.val - b.val) := by
  change ∃ out, fixed_compare.ordering_sign (compare a.val b.val) = .ok out ∧ _
  cases h : compare a.val b.val with
  | lt =>
    have hv := Int.compare_eq_lt.mp h
    exact ⟨(-1)#i8, rfl, (Int.sign_eq_neg_one_of_neg (by omega)).symm⟩
  | eq =>
    have hv := Int.compare_eq_eq.mp h
    exact ⟨0#i8, rfl, by simp [hv]⟩
  | gt =>
    have hv := Int.compare_eq_gt.mp h
    exact ⟨1#i8, rfl, (Int.sign_eq_one_of_pos (by omega)).symm⟩

private theorem negate_order (z : Int) (n : I8) (hv : n.val = z.sign) (flip : Bool) :
    ∃ out, fixed_compare.signed_order n flip = .ok out ∧
      out.val = (if flip then -z else z).sign := by
  cases flip
  · exact ⟨n, rfl, hv⟩
  · simp only [ite_true]
    rcases lt_trichotomy z 0 with h | rfl | h
    · rw [Int.sign_eq_neg_one_of_neg h] at hv
      have same : n = (-1)#i8 := IScalar.val_eq_imp n _ hv
      exact ⟨1#i8, by rw [same]; rfl, (Int.sign_eq_one_of_pos (by omega)).symm⟩
    · have same : n = 0#i8 := IScalar.val_eq_imp n _ hv
      exact ⟨0#i8, by rw [same]; rfl, rfl⟩
    · rw [Int.sign_eq_one_of_pos h] at hv
      have same : n = 1#i8 := IScalar.val_eq_imp n _ hv
      refine ⟨(-1)#i8, by rw [same]; rfl, ?_⟩
      change (-1 : Int) = (-z).sign
      exact (Int.sign_eq_neg_one_of_neg (show -z < 0 by omega)).symm

private theorem signedMagnitude_sign (negative : Bool) (n : Nat) :
    ∃ out, fixed_compare.sign (decide (n = 0)) negative = .ok out ∧
      out.val = (signedMagnitude negative n).sign := by
  by_cases zero : n = 0
  · subst n
    exact ⟨0#i8, rfl, by cases negative <;> simp [signedMagnitude]⟩
  · cases negative
    · refine ⟨1#i8, by simp [fixed_compare.sign, zero], ?_⟩
      exact (Int.sign_eq_one_of_pos (by simp [signedMagnitude]; omega)).symm
    · refine ⟨(-1)#i8, by simp [fixed_compare.sign, zero], ?_⟩
      exact (Int.sign_eq_neg_one_of_neg (by simp [signedMagnitude]; omega)).symm

private theorem decided_sign (a b : Nat) (an bn : Bool)
    (condition : an ≠ bn ∨ a = 0 ∨ b = 0) :
    ((signedMagnitude an a).sign - (signedMagnitude bn b).sign).sign =
      (signedMagnitude an a - signedMagnitude bn b).sign := by
  by_cases ha : a = 0 <;> by_cases hb : b = 0
  · subst a b
    cases an <;> cases bn <;> simp [signedMagnitude]
  · subst a
    cases an <;> cases bn <;>
      simp [signedMagnitude, Int.sign_neg, Int.sign_eq_one_of_pos (show 0 < (b : Int) by omega)]
  · subst b
    cases an <;> cases bn <;>
      simp [signedMagnitude, Int.sign_neg, Int.sign_eq_one_of_pos (show 0 < (a : Int) by omega)]
  · have neq : an ≠ bn := by tauto
    cases an <;> cases bn <;> try exact (neq rfl).elim
    all_goals simp only [signedMagnitude, Bool.false_eq_true, ite_false, ite_true]
    · rw [Int.sign_eq_one_of_pos (show 0 < (a : Int) by omega),
        Int.sign_eq_neg_one_of_neg (show -(b : Int) < 0 by omega),
        Int.sign_eq_one_of_pos (show 0 < (a : Int) - -(b : Int) by omega)]
      decide
    · rw [Int.sign_eq_neg_one_of_neg (show -(a : Int) < 0 by omega),
        Int.sign_eq_one_of_pos (show 0 < (b : Int) by omega),
        Int.sign_eq_neg_one_of_neg (show -(a : Int) - (b : Int) < 0 by omega)]
      decide

private theorem no_scale_sign (n t : Nat) (negative : Bool) :
    (signedMagnitude negative (n * 10 ^ t)).sign = (signedMagnitude negative n).sign := by
  by_cases z : n = 0
  · subst n; simp
  have p : 0 < (n * 10 ^ t) := Nat.mul_pos (by omega) (by positivity)
  cases negative
  · simp only [signedMagnitude, Bool.false_eq_true, ite_false]
    rw [Int.sign_eq_one_of_pos (by omega), Int.sign_eq_one_of_pos (by omega)]
  · simp only [signedMagnitude, ite_true]
    rw [Int.sign_eq_neg_one_of_neg (by omega), Int.sign_eq_neg_one_of_neg (by omega)]

def comparisonSign (a : Nat) (e : I64) (an : Bool) (b : Nat) (f : I64) (bn : Bool) : Int :=
  let q := min e.val f.val
  (signedMagnitude an (a * 10 ^ (e.val - q).toNat) -
    signedMagnitude bn (b * 10 ^ (f.val - q).toNat)).sign

private theorem decided_order (a b : Nat) (an bn : Bool) (e f : I64)
    (condition : an ≠ bn ∨ a = 0 ∨ b = 0)
    (k : fixed_compare.ComparisonPlan → Result I8) (done : ∀ m, k (.Decided m) = .ok m) :
    ∃ out,
      Std.bind (do
        let x ← fixed_compare.sign (decide (a = 0)) an
        let y ← fixed_compare.sign (decide (b = 0)) bn
        let m ← fixed_compare.ordering_sign (core.cmp.impls.OrdI8.cmp x y)
        Result.ok (fixed_compare.ComparisonPlan.Decided m)) k = .ok out ∧
      out.val = comparisonSign a e an b f bn := by
  obtain ⟨x, hx, vx⟩ := signedMagnitude_sign an a
  obtain ⟨y, hy, vy⟩ := signedMagnitude_sign bn b
  obtain ⟨out, run, value⟩ := ordering_sign_i8 x y
  refine ⟨out, ?_, ?_⟩
  · simp only [hx, hy, run, Std.bind_ok, done]
  · rw [value, vx, vy]
    unfold comparisonSign
    rw [← decided_sign _ _ _ _ (by simpa using condition),
        no_scale_sign, no_scale_sign]

theorem comparison_plan_order {α : Type} (absDiff : ExactComparisonPremiseModels.AbsDiffPremise feelite.core.num.I64.abs_diff)
    (mag : α → Nat) (scale : α → U64 → α → Result I8)
    (a b : α) (e f : I64) (an bn : Bool)
    (scaleCorrect : mag a ≠ 0 → mag b ≠ 0 →
      ∀ (high low : α), (high = a ∧ low = b ∨ high = b ∧ low = a) → ∀ gap : U64,
        ∃ out, scale high gap low = .ok out ∧
          out.val = Int.sign ((↑(mag high * 10 ^ gap.val) : Int) - mag low)) :
    ∃ out,
      (Std.bind (fixed_compare.comparison_plan (decide (mag a = 0)) e an (decide (mag b = 0)) f bn)
        (fun plan => match plan with
          | .Decided out => .ok out
          | .SameExponent => Std.bind (scale a 0#u64 b) (fun m => fixed_compare.signed_order m an)
          | .Magnitude gap swapped reverse =>
            Std.bind (if swapped then Result.ok (b, a) else Result.ok (a, b))
              (fun (high, low) => Std.bind (scale high gap low) (fun m => fixed_compare.signed_order m reverse)))) =
        .ok out ∧ out.val = comparisonSign (mag a) e an (mag b) f bn := by
  let k : fixed_compare.ComparisonPlan → Result I8 := fun plan => match plan with
    | .Decided out => .ok out
    | .SameExponent => Std.bind (scale a 0#u64 b) (fun m => fixed_compare.signed_order m an)
    | .Magnitude gap swapped reverse =>
      Std.bind (if swapped then Result.ok (b, a) else Result.ok (a, b))
        (fun (high, low) => Std.bind (scale high gap low) (fun m => fixed_compare.signed_order m reverse))
  change ∃ out, Std.bind
    (fixed_compare.comparison_plan (decide (mag a = 0)) e an (decide (mag b = 0)) f bn) k =
      .ok out ∧ _
  by_cases condition : an ≠ bn ∨ mag a = 0 ∨ mag b = 0
  · obtain ⟨out, run, value⟩ := decided_order (mag a) (mag b) an bn e f condition k (fun _ => rfl)
    refine ⟨out, ?_, value⟩
    unfold fixed_compare.comparison_plan
    simp only [Std.lift, Std.bind_ok]
    rcases condition with h | h | h
    · simpa only [bne_iff_ne, ite_eq_left h] using run
    · by_cases flags : an = bn
      · simpa only [bne_iff_ne, ite_eq_right (not_not_intro flags), h, decide_true, ite_true] using run
      · simpa only [bne_iff_ne, ite_eq_left flags] using run
    · by_cases flags : an = bn
      · by_cases za : mag a = 0 <;>
          simpa only [bne_iff_ne, ite_eq_right (not_not_intro flags), h, za, decide_true, decide_false,
            Bool.false_eq_true, ite_false, ite_true] using run
      · simpa only [bne_iff_ne, ite_eq_left flags] using run
  have flags : an = bn := by tauto
  have za : mag a ≠ 0 := by tauto
  have zb : mag b ≠ 0 := by tauto
  subst bn
  simp only [fixed_compare.comparison_plan, bne_self_eq_false, Bool.false_eq_true,
    za, zb, decide_false, ite_false]
  by_cases exponent : e = f
  · subst f
    simp only [ite_true, Std.bind_ok, k]
    obtain ⟨m, run, value⟩ := scaleCorrect za zb a b (Or.inl ⟨rfl, rfl⟩) 0#u64
    rw [run, Std.bind_ok]
    obtain ⟨out, hr, hv⟩ := negate_order _ m value an
    refine ⟨out, hr, ?_⟩
    rw [hv]
    cases an <;>
      simp only [comparisonSign, min_self, Int.sub_self, Int.toNat_zero, pow_zero, Nat.mul_one,
        signedMagnitude, Bool.false_eq_true, ite_false, ite_true,
        show (0#u64).val = 0 from rfl, Int.neg_sub]; congr 1; omega
  · rw [ite_eq_right exponent]
    obtain ⟨gap, run, value⟩ := absDiff e f
    rw [run, Std.bind_ok, Std.bind_ok]
    dsimp only [k]
    by_cases lt : e < f
    · have le : e.val ≤ f.val := by scalar_tac
      have gapVal : gap.val = (f.val - e.val).toNat := by
        rw [value, ← Int.natAbs_neg (e.val - f.val), Int.neg_sub]
        omega
      simp only [lt, decide_true, ite_true, Std.bind_ok]
      obtain ⟨m, run, value⟩ := scaleCorrect za zb b a (Or.inr ⟨rfl, rfl⟩) gap
      rw [run, Std.bind_ok]
      obtain ⟨out, hr, hv⟩ := negate_order _ m value (an ^^ true)
      refine ⟨out, hr, ?_⟩
      rw [hv, gapVal]
      cases an <;>
        simp only [comparisonSign, min_eq_left le, Int.sub_self, Int.toNat_zero, pow_zero, Nat.mul_one,
          signedMagnitude, Bool.false_eq_true, ite_false, ite_true, Bool.xor_true, Bool.not_false,
          Bool.not_true, Int.neg_sub]; congr 1; omega
    · have le : f.val ≤ e.val := by scalar_tac
      have gapVal : gap.val = (e.val - f.val).toNat := by
        rw [value]
        omega
      simp only [lt, decide_false, Bool.false_eq_true, ite_false, Std.bind_ok]
      obtain ⟨m, run, value⟩ := scaleCorrect za zb a b (Or.inl ⟨rfl, rfl⟩) gap
      rw [run, Std.bind_ok]
      obtain ⟨out, hr, hv⟩ := negate_order _ m value (an ^^ false)
      refine ⟨out, hr, ?_⟩
      rw [hv, gapVal]
      cases an <;>
        simp only [comparisonSign, min_eq_right le, Int.sub_self, Int.toNat_zero, pow_zero, Nat.mul_one,
          signedMagnitude, Bool.false_eq_true, ite_false, ite_true, Bool.xor_false,
          Int.neg_sub]; congr 1; omega

open private coefficient_u128_correct read_uint256_correct from IntegerProjectionDiscard

private theorem readWide (words : Slice U64) (width : words.val.length ≤ 4) :
    ∃ out, payload.read_uint256 words = .ok out ∧
      coefficientValue out.val = coefficientValue words.val := by
  obtain ⟨out, run, value⟩ := read_uint256_correct words width
  exact ⟨out, run, value⟩

private theorem readNarrow (words : Slice U64) (pos : 0 < words.val.length) (width : words.val.length ≤ 2) :
    ∃ out, payload.read_u128 words = .ok out ∧ out.val = coefficientValue words.val := by
  cases contents : words.val with
  | nil => simp [contents] at pos
  | cons a rest =>
    cases rest with
    | nil =>
      refine ⟨core.convert.num.FromU128U64.from a, ?_, ?_⟩
      · have hlen : Slice.len words = 1#usize := by
          apply (UScalar.eq_equiv _ _).2
          simp [Slice.len, contents]
        simp [payload.read_u128, hlen, Slice.index_usize, Slice.getElem?_Usize_eq, contents, Std.bind_ok]
      · exact U64.cast_U128_val_eq a
    | cons b rest =>
      cases rest with
      | nil =>
        obtain ⟨out, run, val⟩ := coefficient_u128_correct a b
        refine ⟨out, ?_, ?_⟩
        · have hlen : Slice.len words ≠ 1#usize := by
            intro eq
            have v := congrArg (fun n : Usize => n.val) eq
            simp [Slice.len, contents] at v
          simp [payload.read_u128, hlen, Slice.index_usize, Slice.getElem?_Usize_eq, contents,
            Std.bind_ok]
          exact run
        · change out.val = a.val + (2 ^ 64) * (b.val + (2 ^ 64) * 0)
          simpa only [Nat.mul_zero, Nat.add_zero, NumberMultiply.radix] using val
      | cons c rest => simp [contents] at width

private theorem wideScale (h : Contracts) (high low : Slice U64) (gap : U64)
    (ha : high.val.length ≤ 4) (hb : low.val.length ≤ 4) :
    ∃ out, fixed_compare.scaled_wide_order high gap low = .ok out ∧
      out.val = Int.sign ((↑(coefficientValue high.val * 10 ^ gap.val) : Int) - coefficientValue low.val) := by
  obtain ⟨x, readX, valueX⟩ := readWide high ha
  obtain ⟨scaled, fits, run, bound, correct, _⟩ := NumberScale.scale_correct h.intrinsic h.firstMut x gap
  unfold fixed_compare.scaled_wide_order
  simp only [readX, run, Std.bind_ok, Std.uncurry_apply_pair]
  cases fits
  · have overflow : NumberScale.cap ≤ coefficientValue x.val * 10 ^ gap.val :=
      Nat.le_of_not_lt (fun less => Bool.false_ne_true (bound.2 less))
    have lowBound := _root_.Feelite.IteratorOrder.wordsValue_lt low.val
    change coefficientValue low.val < (2 ^ 64) ^ low.val.length at lowBound
    have below : coefficientValue low.val < NumberScale.cap := lowBound.trans_le
      (Nat.pow_le_pow_right (by decide) hb)
    have positive : 0 < (↑(coefficientValue high.val * 10 ^ gap.val) : Int) - coefficientValue low.val := by
      rw [valueX] at overflow
      omega
    exact ⟨1#i8, rfl, (Int.sign_eq_one_of_pos positive).symm⟩
  · obtain ⟨y, readY, valueY⟩ := readWide low hb
    simp only [ite_true, readY, Std.bind_ok]
    obtain ⟨out, compare, value⟩ := cmp_mag_exact h.iteratorCmp h.referenceOrd scaled y
    have scaledValue := correct rfl
    change coefficientValue scaled.val = coefficientValue x.val * 10 ^ gap.val at scaledValue
    exact ⟨out, compare, by simpa only [scaledValue, valueX, valueY] using value⟩

private theorem sliceMagnitude (h : Contracts) (a b : Slice U64) (gap : U64)
    (pa : 0 < a.val.length) (pb : 0 < b.val.length) (wa : a.val.length ≤ 4) (wb : b.val.length ≤ 4) :
    ∃ out, fixed_compare.magnitude_order a gap b = .ok out ∧
      out.val = Int.sign ((↑(coefficientValue a.val * 10 ^ gap.val) : Int) - coefficientValue b.val) := by
  unfold fixed_compare.magnitude_order
  by_cases ha : Slice.len a ≤ 2#usize
  · rw [ite_eq_left ha]
    by_cases hb : Slice.len b ≤ 2#usize
    · rw [ite_eq_left hb]
      have ha' : a.val.length ≤ 2 := by scalar_tac
      have hb' : b.val.length ≤ 2 := by scalar_tac
      obtain ⟨x, readX, valueX⟩ := readNarrow a pa ha'
      obtain ⟨y, readY, valueY⟩ := readNarrow b pb hb'
      rw [readX, Std.bind_ok, readY, Std.bind_ok]
      simpa only [valueX, valueY] using narrowScale h.intrinsic x gap y
    · rw [ite_eq_right hb]
      exact wideScale h a b gap wa wb
  · rw [ite_eq_right ha]
    exact wideScale h a b gap wa wb

open feelite.feelite_decnum.fixed_exact.normalized in
theorem exact_order (h : Contracts) (a b : ExactDecimalRef)
    (wa : a.coefficient.val.length ≤ 4) (wb : b.coefficient.val.length ≤ 4)
    (za : a.coefficient.val.length = 0 ↔ coefficientValue a.coefficient.val = 0)
    (zb : b.coefficient.val.length = 0 ↔ coefficientValue b.coefficient.val = 0) :
    ∃ out, fixed_compare.exact_decimal_order a b = .ok out ∧
      out.val = comparisonSign (coefficientValue a.coefficient.val) a.exponent a.negative
        (coefficientValue b.coefficient.val) b.exponent b.negative := by
  let mag : Slice U64 → Nat := fun s => coefficientValue s.val
  have empty (s : Slice U64) (z : s.val.length = 0 ↔ mag s = 0) :
      core.slice.Slice.is_empty s = .ok (decide (mag s = 0)) := by
    unfold core.slice.Slice.is_empty
    congr 1
    rw [decide_eq_decide]
    simpa [Slice.len] using z
  have run := comparison_plan_order h.absDiff mag fixed_compare.magnitude_order
    a.coefficient b.coefficient a.exponent b.exponent a.negative b.negative (by
      intro ha hb hi lo order gap
      have pa : 0 < a.coefficient.val.length := Nat.pos_of_ne_zero (mt za.mp ha)
      have pb : 0 < b.coefficient.val.length := Nat.pos_of_ne_zero (mt zb.mp hb)
      rcases order with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact sliceMagnitude h _ _ gap pa pb wa wb
      · exact sliceMagnitude h _ _ gap pb pa wb wa)
  unfold fixed_compare.exact_decimal_order
  simp only [ExactDecimalRef.parts, Std.bind_ok, Std.uncurry_apply_pair, empty _ za, empty _ zb]
  exact run

private theorem narrowPair (a : Array U64 2#usize) :
    ∃ lo hi x, a.index_usize 0#usize = .ok lo ∧ a.index_usize 1#usize = .ok hi ∧
      decimal_limb.coefficient_u128 lo hi = .ok x ∧ x.val = coefficientValue a.val := by
  have length : a.val.length = 2 := a.property
  obtain ⟨lo, hi, shape⟩ : ∃ lo hi, a.val = [lo, hi] := by
    cases content : a.val with
    | nil => simp [content] at length
    | cons lo rest =>
      cases rest with
      | nil => simp [content] at length
      | cons hi rest =>
        have : rest = [] := by simpa [content] using length
        subst rest
        exact ⟨lo, hi, rfl⟩
  obtain ⟨x, hx, vx⟩ := coefficient_u128_correct lo hi
  refine ⟨lo, hi, x, ?_, ?_, hx, ?_⟩
  · simp [Array.index_usize, Array.getElem?_Usize_eq, shape]
  · simp [Array.index_usize, Array.getElem?_Usize_eq, shape]
  · rw [shape]
    change x.val = lo.val + (2 ^ 64) * (hi.val + (2 ^ 64) * 0)
    simpa only [Nat.mul_zero, Nat.add_zero, NumberMultiply.radix] using vx

theorem narrow_order (h : Contracts) (a b : Array U64 2#usize) (e f : I32) (an bn : Bool) :
    ∃ out, fixed_compare.narrow_decimal_order (a, e, an) (b, f, bn) = .ok out ∧
      out.val = comparisonSign (coefficientValue a.val) (core.convert.num.FromI64I32.from e) an
        (coefficientValue b.val) (core.convert.num.FromI64I32.from f) bn := by
  obtain ⟨alo, ahi, x, readAl, readAh, runX, vx⟩ := narrowPair a
  obtain ⟨blo, bhi, y, readBl, readBh, runY, vy⟩ := narrowPair b
  have zero (n : U128) : (n = 0#u128) = (n.val = 0) := propext (UScalar.eq_equiv _ _)
  have run := comparison_plan_order h.absDiff (fun n : U128 => n.val) fixed_compare.scaled_narrow_order
    x y (core.convert.num.FromI64I32.from e) (core.convert.num.FromI64I32.from f) an bn
    (fun _ _ hi lo _ gap => narrowScale h.intrinsic hi gap lo)
  unfold fixed_compare.narrow_decimal_order
  simp only [Std.lift, Std.bind_ok, Std.uncurry_apply_pair, readAl, readAh, readBl, readBh, runX, runY, zero]
  obtain ⟨out, run, value⟩ := run
  refine ⟨out, ?_, by simpa only [vx, vy] using value⟩
  rw [← run]
  congr 1

end Feelite.NumberMagnitude
