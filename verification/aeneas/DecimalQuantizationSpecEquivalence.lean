import DecimalQuantizationSpec
import DecimalQuantizationSpecIndependent

namespace Feelite.DecimalQuantizationSpecEquivalence

open Aeneas.Std (I64 Result)
open feelite_decnum (Uint256)
open feelite_decnum.fixed_exact.normalized (FixedExactDecimal ExactDecimal)
open feelite_decnum.quantize (RoundingMode)

private theorem foldr_eq_wordsValue (words : List Aeneas.Std.U64) :
    words.foldr (fun word higher => word.val + 2 ^ 64 * higher) 0 = DecimalQuantizationSpecIndependent.wordsValue words := by
  induction words with
  | nil => rfl
  | cons word words ih => simp only [List.foldr_cons, DecimalQuantizationSpecIndependent.wordsValue, ih]

private theorem coefficientValue_eq_magnitude (coefficient : Uint256) :
    DecimalQuantizationSpec.coefficientValue coefficient = DecimalQuantizationSpecIndependent.magnitude coefficient :=
  foldr_eq_wordsValue coefficient.val

private def applySign (negative : Bool) (value : ℚ) : ℚ :=
  if negative then -value else value

private theorem abs_applySign (negative : Bool) (x : ℚ) :
    |applySign negative x| = |x| := by
  cases negative <;> simp [applySign]

private theorem applySign_sub (negative : Bool) (x y : ℚ) :
    applySign negative x - applySign negative y = applySign negative (x - y) := by
  cases negative with
  | false => rfl
  | true =>
      change -x - -y = -(x - y)
      ring

private theorem exactValue_eq (n : ℕ) (e : ℤ) (negative : Bool) :
    DecimalQuantizationSpec.exactValue n e negative = applySign negative ((n : ℚ) * (10 : ℚ) ^ e) := by
  have power_eq : (10 : ℚ) ^ e = (10 : ℚ) ^ e.toNat / (10 : ℚ) ^ (-e).toNat := by
    rcases le_or_gt 0 e with he | he
    · have hz : (-e).toNat = 0 := by omega
      rw [hz, pow_zero, div_one, ← zpow_natCast, Int.toNat_of_nonneg he]
    · have hz : e.toNat = 0 := by omega
      have hneg : -e = ((-e).toNat : ℤ) := (Int.toNat_of_nonneg (by omega)).symm
      rw [hz, pow_zero, one_div, ← zpow_natCast, ← hneg, ← zpow_neg, neg_neg]
  by_cases hn : n = 0
  · subst n
    cases negative <;> simp [DecimalQuantizationSpec.exactValue, applySign]
  · rw [DecimalQuantizationSpec.exactValue, ite_eq_right hn, power_eq]
    cases negative <;> push_cast <;> simp [applySign, div_eq_mul_inv, mul_assoc]

private theorem exactValue_eq_signedValue (negative : Bool) (c : Uint256) (e : I64) :
    DecimalQuantizationSpec.exactValue (DecimalQuantizationSpec.coefficientValue c) e.val negative = DecimalQuantizationSpecIndependent.signedValue negative c e := by
  rw [coefficientValue_eq_magnitude, exactValue_eq]
  cases negative <;> simp [applySign, DecimalQuantizationSpecIndependent.signedValue]

private theorem signed_grid (negative : Bool) (k : ℕ) (q : ℚ) :
    DecimalQuantizationSpecIndependent.OnGrid q (applySign negative ((k : ℚ) * q)) := by
  cases negative
  · exact ⟨(k : ℤ), by simp [applySign]⟩
  · exact ⟨-(k : ℤ), by simp [applySign]⟩

private theorem halfEven_of_even_index {q x : ℚ} {k : ℕ} {negative : Bool}
    (hq : 0 < q) (heven : k % 2 = 0)
    (hd : |x - applySign negative ((k : ℚ) * q)| = q / 2) :
    DecimalQuantizationSpecIndependent.RoundsTo .HalfEven q x (applySign negative ((k : ℚ) * q)) := by
  have hk : (k : ℚ) = 2 * ((k / 2 : ℕ) : ℚ) := by
    exact_mod_cast (show k = 2 * (k / 2) by omega)
  cases negative with
  | false =>
      refine DecimalQuantizationSpecIndependent.halfEven_tie hq ((k / 2 : ℕ) : ℤ) ?_ hd
      change (k : ℚ) * q = 2 * (((k / 2 : ℕ) : ℤ) : ℚ) * q
      rw [Int.cast_natCast, hk]
  | true =>
      refine DecimalQuantizationSpecIndependent.halfEven_tie hq (-((k / 2 : ℕ) : ℤ)) ?_ hd
      change -((k : ℚ) * q) = 2 * ((-((k / 2 : ℕ) : ℤ)) : ℚ) * q
      rw [Int.cast_natCast, hk]
      ring

private theorem selectMagnitude_roundsTo (mode : RoundingMode) (negative : Bool)
    (lower : ℕ) (q δ : ℚ) (hq : 0 < q) (hδ : 0 < δ) (hδq : δ < q)
    (half : Ordering)
    (hhalf : match half with
      | .lt => 2 * δ < q
      | .eq => 2 * δ = q
      | .gt => q < 2 * δ) :
    DecimalQuantizationSpecIndependent.RoundsTo mode q (applySign negative ((lower : ℚ) * q + δ))
      (applySign negative ((DecimalQuantizationSpec.selectMagnitude mode negative lower true half : ℕ) * q)) := by
  let lo : ℚ := (lower : ℚ) * q
  let hi : ℚ := lo + q
  let x : ℚ := lo + δ
  have hi_eq : ((lower + 1 : ℕ) : ℚ) * q = hi := by
    push_cast
    simp [hi, lo, add_mul]
  have gridLo : DecimalQuantizationSpecIndependent.OnGrid q (applySign negative lo) := signed_grid negative lower q
  have gridHi : DecimalQuantizationSpecIndependent.OnGrid q (applySign negative hi) := by
    rw [← hi_eq]
    exact signed_grid negative (lower + 1) q
  have lo_nonneg : 0 ≤ lo := by dsimp [lo]; positivity
  have hi_nonneg : 0 ≤ hi := by dsimp [hi]; linarith
  have distanceLo : |applySign negative x - applySign negative lo| = δ := by
    rw [applySign_sub, abs_applySign, show x - lo = δ by dsimp [x]; ring, abs_of_pos hδ]
  have distanceHi : |applySign negative x - applySign negative hi| = q - δ := by
    rw [applySign_sub, abs_applySign, show x - hi = δ - q by dsimp [x, hi]; ring,
      abs_of_neg (sub_neg.mpr hδq)]
    ring
  have strictLo (h : 2 * δ < q) :=
    DecimalQuantizationSpecIndependent.half_of_strict hq gridLo (show |applySign negative x - applySign negative lo| < q / 2 by
      rw [distanceLo]; linarith)
  have strictHi (h : q < 2 * δ) :=
    DecimalQuantizationSpecIndependent.half_of_strict hq gridHi (show |applySign negative x - applySign negative hi| < q / 2 by
      rw [distanceHi]; linarith)
  have tieLo (h : 2 * δ = q) : |applySign negative x - applySign negative lo| = q / 2 := by
    rw [distanceLo]; linarith
  have tieHi (h : 2 * δ = q) : |applySign negative x - applySign negative hi| = q / 2 := by
    rw [distanceHi]; linarith
  have mirrorLo (h : 2 * δ = q) :
      2 * applySign negative x - applySign negative lo = applySign negative hi := by
    cases negative <;> simp [applySign, x, hi] <;> linarith
  have mirrorHi (h : 2 * δ = q) :
      2 * applySign negative x - applySign negative hi = applySign negative lo := by
    linarith [mirrorLo h]
  have abs_order : |applySign negative lo| < |applySign negative hi| := by
    rw [abs_applySign, abs_applySign, abs_of_nonneg lo_nonneg, abs_of_nonneg hi_nonneg]
    dsimp [hi]
    linarith
  cases mode with
  | Floor =>
      cases negative
      · change DecimalQuantizationSpecIndependent.RoundsTo .Floor q (applySign false x) (applySign false lo)
        exact DecimalQuantizationSpecIndependent.floor_of hq gridLo (by dsimp [applySign, x]; linarith)
          (by dsimp [applySign, x]; linarith)
      · change DecimalQuantizationSpecIndependent.RoundsTo .Floor q (applySign true x)
          (applySign true (((lower + 1 : ℕ) : ℚ) * q))
        rw [hi_eq]
        exact DecimalQuantizationSpecIndependent.floor_of hq gridHi (by dsimp [applySign, x, hi]; linarith)
          (by dsimp [applySign, x, hi]; linarith)
  | Ceil =>
      cases negative
      · change DecimalQuantizationSpecIndependent.RoundsTo .Ceil q (applySign false x)
          (applySign false (((lower + 1 : ℕ) : ℚ) * q))
        rw [hi_eq]
        exact DecimalQuantizationSpecIndependent.ceil_of hq gridHi (by dsimp [applySign, x, hi]; linarith)
          (by dsimp [applySign, x, hi]; linarith)
      · change DecimalQuantizationSpecIndependent.RoundsTo .Ceil q (applySign true x) (applySign true lo)
        exact DecimalQuantizationSpecIndependent.ceil_of hq gridLo (by dsimp [applySign, x]; linarith)
          (by dsimp [applySign, x]; linarith)
  | TowardZero =>
      cases negative
      · change DecimalQuantizationSpecIndependent.RoundsTo .TowardZero q (applySign false x) (applySign false lo)
        exact DecimalQuantizationSpecIndependent.towardZero_of_nonneg hq (by dsimp [applySign, x]; linarith) gridLo
          (by dsimp [applySign, x]; linarith) (by dsimp [applySign, x]; linarith)
      · change DecimalQuantizationSpecIndependent.RoundsTo .TowardZero q (applySign true x) (applySign true lo)
        exact DecimalQuantizationSpecIndependent.towardZero_of_nonpos hq (by dsimp [applySign, x]; linarith) gridLo
          (by dsimp [applySign, x]; linarith) (by dsimp [applySign, x]; linarith)
  | AwayFromZero =>
      change DecimalQuantizationSpecIndependent.RoundsTo .AwayFromZero q (applySign negative x)
        (applySign negative (((lower + 1 : ℕ) : ℚ) * q))
      rw [hi_eq]
      cases negative
      · exact DecimalQuantizationSpecIndependent.awayFromZero_of_nonneg hq (by dsimp [applySign, x]; linarith) gridHi
          (by dsimp [applySign, x, hi]; linarith) (by dsimp [applySign, x, hi]; linarith)
      · exact DecimalQuantizationSpecIndependent.awayFromZero_of_nonpos hq (by dsimp [applySign, x]; linarith) gridHi
          (by dsimp [applySign, x, hi]; linarith) (by dsimp [applySign, x, hi]; linarith)
  | HalfUp =>
      cases half with
      | lt => exact (strictLo hhalf).1
      | eq =>
          change DecimalQuantizationSpecIndependent.RoundsTo .HalfUp q (applySign negative x)
            (applySign negative (((lower + 1 : ℕ) : ℚ) * q))
          rw [hi_eq]
          exact DecimalQuantizationSpecIndependent.halfUp_tie hq gridHi (tieHi hhalf) (by rw [mirrorHi hhalf]; exact abs_order)
      | gt =>
          change DecimalQuantizationSpecIndependent.RoundsTo .HalfUp q (applySign negative x)
            (applySign negative (((lower + 1 : ℕ) : ℚ) * q))
          rw [hi_eq]
          exact (strictHi hhalf).1
  | HalfDown =>
      cases half with
      | lt => exact (strictLo hhalf).2.1
      | eq =>
          change DecimalQuantizationSpecIndependent.RoundsTo .HalfDown q (applySign negative x) (applySign negative lo)
          exact DecimalQuantizationSpecIndependent.halfDown_tie hq gridLo (tieLo hhalf) (by rw [mirrorLo hhalf]; exact abs_order)
      | gt =>
          change DecimalQuantizationSpecIndependent.RoundsTo .HalfDown q (applySign negative x)
            (applySign negative (((lower + 1 : ℕ) : ℚ) * q))
          rw [hi_eq]
          exact (strictHi hhalf).2.1
  | HalfEven =>
      cases half with
      | lt => exact (strictLo hhalf).2.2
      | eq =>
          by_cases hodd : lower % 2 = 1
          · have hselect : DecimalQuantizationSpec.selectMagnitude .HalfEven negative lower true .eq = lower + 1 := by
              simp [DecimalQuantizationSpec.selectMagnitude, hodd]
            rw [hselect]
            exact halfEven_of_even_index hq (by omega) (by rw [hi_eq]; exact tieHi hhalf)
          · have hselect : DecimalQuantizationSpec.selectMagnitude .HalfEven negative lower true .eq = lower := by
              simp [DecimalQuantizationSpec.selectMagnitude, hodd]
            rw [hselect]
            exact halfEven_of_even_index hq (by omega) (tieLo hhalf)
      | gt =>
          change DecimalQuantizationSpecIndependent.RoundsTo .HalfEven q (applySign negative x)
            (applySign negative (((lower + 1 : ℕ) : ℚ) * q))
          rw [hi_eq]
          exact (strictHi hhalf).2.2

private theorem roundedUnits_roundsTo (mode : RoundingMode) (negative : Bool)
    (n d : ℕ) (hd : 0 < d) (q : ℚ) (hq : 0 < q) :
    DecimalQuantizationSpecIndependent.RoundsTo mode q (applySign negative ((n : ℚ) / (d : ℚ) * q))
      (applySign negative ((DecimalQuantizationSpec.roundedUnits mode negative n d hd : ℕ) * q)) := by
  let lower := n / d
  let rem := n % d
  let δ := (rem : ℚ) / (d : ℚ) * q
  have hdq : (0 : ℚ) < d := by exact_mod_cast hd
  have hdecomp : (n : ℚ) = d * (lower : ℚ) + rem := by
    exact_mod_cast (show n = d * lower + rem by
      dsimp [lower, rem]
      rw [add_comm, Nat.mod_add_div])
  have hx : (n : ℚ) / (d : ℚ) * q = (lower : ℚ) * q + δ := by
    dsimp [δ]
    rw [hdecomp, add_div, mul_comm (d : ℚ), mul_div_cancel_right₀ _ hdq.ne', add_mul]
  rw [hx]
  by_cases hz : rem = 0
  · have δzero : δ = 0 := by simp [δ, hz]
    have hunits : DecimalQuantizationSpec.roundedUnits mode negative n d hd = lower := by
      change DecimalQuantizationSpec.selectMagnitude mode negative lower (rem != 0) (compare (2 * rem) d) = lower
      rw [hz]
      rfl
    rw [δzero, add_zero, hunits]
    exact DecimalQuantizationSpecIndependent.roundsTo_self hq mode (signed_grid negative lower q)
  · have hrem : 0 < rem := Nat.pos_of_ne_zero hz
    have hδ : 0 < δ := mul_pos (div_pos (by exact_mod_cast hrem) hdq) hq
    have hδq : δ < q := by
      have hlt : (rem : ℚ) < d := by exact_mod_cast (Nat.mod_lt n hd)
      exact (mul_lt_iff_lt_one_left hq).2 ((div_lt_one hdq).2 hlt)
    let half := compare (2 * rem) d
    have hhalf : match half with
        | .lt => 2 * δ < q
        | .eq => 2 * δ = q
        | .gt => q < 2 * δ := by
      have hscale : 2 * δ = (2 * (rem : ℚ) / (d : ℚ)) * q := by
        dsimp [δ]
        ring
      cases hc : half with
      | lt =>
          have hlt : 2 * rem < d := Nat.compare_eq_lt.mp hc
          rw [hscale]
          exact (mul_lt_iff_lt_one_left hq).2 ((div_lt_one hdq).2 (by exact_mod_cast hlt))
      | eq =>
          have heq : 2 * rem = d := compare_eq_iff_eq.mp hc
          have heq' : 2 * (rem : ℚ) = d := by exact_mod_cast heq
          rw [hscale, heq', div_self hdq.ne', one_mul]
      | gt =>
          have hgt : d < 2 * rem := Nat.compare_eq_gt.mp hc
          rw [hscale]
          exact (lt_mul_iff_one_lt_left hq).2 ((one_lt_div hdq).2 (by exact_mod_cast hgt))
    have hunits : DecimalQuantizationSpec.roundedUnits mode negative n d hd =
        DecimalQuantizationSpec.selectMagnitude mode negative lower true half := by
      change DecimalQuantizationSpec.selectMagnitude mode negative lower (rem != 0) half = _
      rw [show (rem != 0) = true from bne_iff_ne.mpr hz]
    rw [hunits]
    exact selectMagnitude_roundsTo mode negative lower q δ hq hδ hδq half hhalf

private theorem twice_lt_pow_of_log_lt (n gap : ℕ) (h : Nat.log 10 n + 1 < gap) :
    2 * n < 10 ^ gap := by
  have hlog : n < 10 ^ (Nat.log 10 n + 1) := Nat.lt_pow_succ_log_self (by decide) n
  have hpow : 10 ^ (Nat.log 10 n + 1 + 1) ≤ 10 ^ gap :=
    Nat.pow_le_pow_right (by decide) (by omega)
  rw [pow_succ] at hpow
  omega

private theorem shortcut_eq_roundedUnits (mode : RoundingMode) (negative : Bool)
    (n gap : ℕ) (hn : n ≠ 0) (h : Nat.log 10 n + 1 < gap) :
    DecimalQuantizationSpec.selectMagnitude mode negative 0 true .lt =
      DecimalQuantizationSpec.roundedUnits mode negative n (10 ^ gap) (Nat.pow_pos (by decide)) := by
  have hdouble := twice_lt_pow_of_log_lt n gap h
  have hnlt : n < 10 ^ gap := by omega
  simp only [DecimalQuantizationSpec.roundedUnits, Nat.div_eq_of_lt hnlt, Nat.mod_eq_of_lt hnlt,
    Nat.compare_eq_lt.mpr hdouble, show (n != 0) = true from bne_iff_ne.mpr hn]

private theorem power_at_gap {a b : ℤ} (h : a ≤ b) :
    (10 : ℚ) ^ b = (10 : ℚ) ^ a * (10 : ℚ) ^ (b - a).toNat := by
  rw [← zpow_natCast, Int.toNat_of_nonneg (sub_nonneg.mpr h), ← zpow_add₀ (by norm_num),
    show a + (b - a) = b by omega]

private theorem requiredResult_roundsTo (n : ℕ) (source target : ℤ)
    (mode : RoundingMode) (negative : Bool) :
    DecimalQuantizationSpecIndependent.RoundsTo mode ((10 : ℚ) ^ target) (DecimalQuantizationSpec.exactValue n source negative)
      (DecimalQuantizationSpec.requiredResult n source target mode negative) := by
  have hq : 0 < (10 : ℚ) ^ target := by positivity
  by_cases hn : n = 0
  · subst n
    simpa [DecimalQuantizationSpec.exactValue, DecimalQuantizationSpec.requiredResult] using
      (DecimalQuantizationSpecIndependent.roundsTo_self hq mode (show DecimalQuantizationSpecIndependent.OnGrid ((10 : ℚ) ^ target) 0 from ⟨0, by simp⟩))
  rw [DecimalQuantizationSpec.requiredResult, ite_eq_right hn]
  by_cases htarget : target ≤ source
  · rw [ite_eq_left htarget, exactValue_eq, power_at_gap htarget]
    have hcast : (n : ℚ) * (10 : ℚ) ^ (source - target).toNat =
        ((n * 10 ^ (source - target).toNat : ℕ) : ℚ) := by push_cast; rfl
    rw [mul_comm ((10 : ℚ) ^ target), ← mul_assoc, hcast]
    exact DecimalQuantizationSpecIndependent.roundsTo_self hq mode (signed_grid negative _ _)
  · rw [ite_eq_right htarget]
    let gap := (target - source).toNat
    have hunits : (if Nat.log 10 n + 1 < gap then DecimalQuantizationSpec.selectMagnitude mode negative 0 true .lt
        else DecimalQuantizationSpec.roundedUnits mode negative n (10 ^ gap) (Nat.pow_pos (by decide))) =
        DecimalQuantizationSpec.roundedUnits mode negative n (10 ^ gap) (Nat.pow_pos (by decide)) := by
      split
      · exact shortcut_eq_roundedUnits mode negative n gap hn ‹_›
      · rfl
    change DecimalQuantizationSpecIndependent.RoundsTo mode ((10 : ℚ) ^ target) (DecimalQuantizationSpec.exactValue n source negative)
      (DecimalQuantizationSpec.exactValue _ target negative)
    rw [hunits, exactValue_eq, exactValue_eq]
    have hinput : (n : ℚ) * (10 : ℚ) ^ source =
        (n : ℚ) / ((10 ^ gap : ℕ) : ℚ) * (10 : ℚ) ^ target := by
      push_cast
      change (n : ℚ) * (10 : ℚ) ^ source =
        (n : ℚ) / (10 : ℚ) ^ gap * (10 : ℚ) ^ target
      rw [power_at_gap (le_of_lt (lt_of_not_ge htarget)), ← mul_assoc]
      change (n : ℚ) * (10 : ℚ) ^ source =
        ((n : ℚ) / (10 : ℚ) ^ gap * (10 : ℚ) ^ source) * (10 : ℚ) ^ gap
      rw [mul_right_comm, div_mul_cancel₀ _ (by positivity)]
    rw [hinput]
    exact roundedUnits_roundsTo mode negative n (10 ^ gap) (Nat.pow_pos (by decide)) _ hq

theorem output_value_equiv (input : FixedExactDecimal) (target : I64)
    (mode : RoundingMode) (stored : ExactDecimal)
    (_ : DecimalQuantizationSpecIndependent.TargetInDomain target) :
    let actual := DecimalQuantizationSpec.toFixed stored
    DecimalQuantizationSpec.OutputHasRequiredValue input target mode stored ↔
      DecimalQuantizationSpecIndependent.Required mode target.val
        (DecimalQuantizationSpecIndependent.signedValue input.negative input.coefficient input.exponent)
        (DecimalQuantizationSpecIndependent.signedValue actual.negative actual.coefficient actual.exponent) := by
  let actual := DecimalQuantizationSpec.toFixed stored
  have hround := requiredResult_roundsTo (DecimalQuantizationSpec.coefficientValue input.coefficient)
    input.exponent.val target.val mode input.negative
  have hq : 0 < (10 : ℚ) ^ target.val := by positivity
  change DecimalQuantizationSpec.exactValue (DecimalQuantizationSpec.coefficientValue actual.coefficient)
    actual.exponent.val actual.negative = _ ↔ _
  unfold DecimalQuantizationSpecIndependent.Required
  rw [← exactValue_eq_signedValue input.negative input.coefficient input.exponent,
    ← exactValue_eq_signedValue actual.negative actual.coefficient actual.exponent]
  constructor
  · intro heq
    rw [heq]
    exact hround
  · intro hout
    exact DecimalQuantizationSpecIndependent.roundsTo_unique hq mode hout hround

theorem targets_equiv_for_kernel (kernel : DecimalQuantizationSpec.Kernel) :
    DecimalQuantizationSpec.Target kernel ↔ DecimalQuantizationSpecIndependent.TargetFor kernel := by
  constructor <;> intro h input target mode hd
  · obtain ⟨stored, hr, hv⟩ := h input target mode hd
    exact ⟨stored, hr, (output_value_equiv input target mode stored hd).mp hv⟩
  · obtain ⟨stored, hr, hv⟩ := h input target mode hd
    exact ⟨stored, hr, (output_value_equiv input target mode stored hd).mpr hv⟩

theorem targets_equiv :
    DecimalQuantizationSpec.Target DecimalQuantizationSpec.run ↔ DecimalQuantizationSpecIndependent.Target :=
  targets_equiv_for_kernel DecimalQuantizationSpec.run

end Feelite.DecimalQuantizationSpecEquivalence

#check Feelite.DecimalQuantizationSpecEquivalence.output_value_equiv
#check Feelite.DecimalQuantizationSpecEquivalence.targets_equiv

#print axioms Feelite.DecimalQuantizationSpecEquivalence.output_value_equiv
#print axioms Feelite.DecimalQuantizationSpecEquivalence.targets_equiv
#print axioms Feelite.DecimalQuantizationSpecEquivalence.targets_equiv_for_kernel
#print axioms feelite_decnum.quantize.quantize_fixed
