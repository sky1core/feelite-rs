import DivisionExactArithmetic

namespace Feelite.DivisionProof

open Aeneas Aeneas.Std
open Feelite.DivisionSpec Feelite.DivisionCorePremises
open feelite_decnum.fixed_division

def roundingIncrement (mode : wide.QuantumRounding) (inexact : Bool)
    (midpoint : Ordering) (odd : Bool) : Bool :=
  inexact && match mode with
  | .TowardZero => false
  | .AwayFromZero => true
  | .HalfEven => (midpoint == .gt) || ((midpoint == .eq) && odd)

def incrementUnits (mode : wide.QuantumRounding) (p r d : Nat) : Nat :=
  (roundingIncrement mode (r != 0) (compare (2 * r) d) (p % 2 != 0)).toNat

theorem incrementUnits_le (mode : wide.QuantumRounding) (p r d : Nat) :
    incrementUnits mode p r d ≤ 1 := by
  unfold incrementUnits
  cases roundingIncrement mode (r != 0) (compare (2 * r) d) (p % 2 != 0) <;> decide

theorem incrementUnits_exact (mode : wide.QuantumRounding) (p d : Nat) :
    incrementUnits mode p 0 d = 0 := by
  simp [incrementUnits, roundingIncrement]

def RoundAt (mode : wide.QuantumRounding) (quantum : Int) (negative : Bool)
    (magnitude value : ℚ) : Prop :=
  ∀ (p r d : Nat) (exponent : Int), 0 < d → r < d →
    quantum ≤ exponent → (quantum = exponent ∨ r = 0) →
    magnitude = ((p : ℚ) + (r : ℚ) / (d : ℚ)) * (10 : ℚ) ^ exponent →
    value = decimalValue (signedCoefficient (p + incrementUnits mode p r d) negative) exponent

theorem positive_scaled_ratio {n d : Nat} {delta exponent : Int}
    (p r : Nat) (denominator positivePower : Nat) (hp : 0 < denominator)
    (relation : n * positivePower = p * denominator + r)
    (scaling : ((n : ℚ) / (d : ℚ)) * (10 : ℚ) ^ delta =
      ((n : ℚ) * positivePower / denominator) * (10 : ℚ) ^ exponent) :
    scaledRatio n d delta false =
      ((p : ℚ) + (r : ℚ) / (denominator : ℚ)) * (10 : ℚ) ^ exponent := by
  have hden : (denominator : ℚ) ≠ 0 := by exact_mod_cast hp.ne'
  have eq : (n : ℚ) * (positivePower : ℚ) = (p : ℚ) * (denominator : ℚ) + (r : ℚ) := by
    exact_mod_cast relation
  simp only [scaledRatio, signedCoefficient, Bool.false_eq_true, ite_false, Int.cast_natCast]
  rw [scaling, eq, add_div, mul_div_cancel_right₀ _ hden]

theorem scaled_at_coarser_quantum {n d : Nat} (hd : 0 < d) {delta quantum : Int}
    (h : delta ≤ quantum) :
    let denominator := d * 10 ^ (quantum - delta).toNat
    scaledRatio n d delta false =
      (((n / denominator : Nat) : ℚ) + ((n % denominator : Nat) : ℚ) / (denominator : ℚ)) *
        (10 : ℚ) ^ quantum := by
  dsimp only
  let gap := (quantum - delta).toNat
  have he : delta = quantum - (gap : Int) := by dsimp [gap]; omega
  apply positive_scaled_ratio _ _ _ 1 (Nat.mul_pos hd (by positivity))
  · simp only [Nat.mul_one]; rw [Nat.mul_comm (n / _)]; exact (Nat.div_add_mod ..).symm
  · change (n : ℚ) / d * (10 : ℚ) ^ delta = ((n : ℚ) * (1 : Nat) / (d * 10 ^ gap : Nat)) * (10 : ℚ) ^ quantum
    conv_lhs => rw [he, zpow_sub₀ (by decide : (10 : ℚ) ≠ 0), zpow_natCast]
    push_cast
    ring

theorem scaled_at_stream_position (n d j : Nat) (hd : 0 < d) (delta : Int) :
    scaledRatio n d delta false =
      ((quotientPrefix n d j : ℚ) + (quotientRemainder n d j : ℚ) / (d : ℚ)) *
        (10 : ℚ) ^ (delta - (j : Int)) := by
  apply positive_scaled_ratio _ _ d (10 ^ j) hd (by
    unfold quotientPrefix quotientRemainder
    rw [Nat.mul_comm ((n * 10 ^ j) / d)]
    exact (Nat.div_add_mod ..).symm)
  rw [Nat.cast_pow, Nat.cast_ofNat, zpow_sub₀ (by decide : (10 : ℚ) ≠ 0), zpow_natCast]
  have hn : (10 : ℚ) ^ j ≠ 0 := pow_ne_zero _ (by decide)
  have hdn : (d : ℚ) ≠ 0 := by exact_mod_cast hd.ne'
  field_simp

theorem prefix_div_pow (n d : Nat) {i j : Nat} (h : i ≤ j) :
    quotientPrefix n d j / 10 ^ (j - i) = quotientPrefix n d i := by
  unfold quotientPrefix
  have hp : 0 < (10 : Nat) ^ (j - i) := by positivity
  conv_lhs => rw [← Nat.add_sub_of_le h, pow_add]
  rw [Nat.add_sub_cancel_left, Nat.div_div_eq_div_mul]
  rw [Nat.mul_comm d, ← Nat.mul_assoc, Nat.mul_comm (n * 10 ^ i), Nat.mul_div_mul_left _ _ hp]

theorem prefix_suffix_decomposition (n d : Nat) {i j : Nat} (h : i ≤ j) :
    quotientPrefix n d j =
      quotientPrefix n d i * 10 ^ (j - i) + quotientPrefix n d j % 10 ^ (j - i) := by
  conv_rhs => rw [← prefix_div_pow n d h, Nat.mul_comm (_ / _), Nat.div_add_mod]

theorem cannot_store_wide_prefix {p cut : Nat} {exponent : Int} {negative : Bool}
    (wide : capacity ≤ p / 10 ^ cut) (suffix : p % 10 ^ (cut + 1) ≠ 0) :
    ¬ FitsStorage (decimalValue (signedCoefficient p negative) exponent) := by
  rintro ⟨coef, e, hcoef, _, heq⟩
  change coef.natAbs < capacity at hcoef
  by_cases hf : e ≤ exponent
  · have shift := coefficient_at_finer_exponent hf heq
    have abs := congrArg Int.natAbs shift
    have bound : p ≤ coef.natAbs := by
      rw [abs, Int.natAbs_mul, Int.natAbs_pow, signedCoefficient_natAbs]
      exact Nat.le_mul_of_pos_right _ (by positivity)
    exact (Nat.not_lt_of_ge (wide.trans ((Nat.div_le_self ..).trans bound))) hcoef
  · have shift := coefficient_at_finer_exponent (le_of_not_ge hf) heq.symm
    have abs := congrArg Int.natAbs shift
    simp only [Int.natAbs_mul, Int.natAbs_pow, signedCoefficient_natAbs,
      show (10 : Int).natAbs = 10 by rfl] at abs
    by_cases within : (e - exponent).toNat ≤ cut
    · have bound : p / 10 ^ cut ≤ coef.natAbs := by
        calc
          _ ≤ p / 10 ^ (e - exponent).toNat := Nat.div_le_div_left
            (Nat.pow_le_pow_right (by decide) within) (by positivity)
          _ = _ := by rw [abs, Nat.mul_div_cancel _ (by positivity)]
      exact (Nat.not_lt_of_ge (wide.trans bound)) hcoef
    · have dvd : 10 ^ (cut + 1) ∣ p := by
        rw [abs]
        exact dvd_mul_of_dvd_right (Nat.pow_dvd_pow _ (by omega)) _
      exact suffix (Nat.mod_eq_zero_of_dvd dvd)

theorem rat_floor_as_int (x : ℚ) : x.floor = ⌊x⌋ := rfl

theorem rat_ceil_as_int (x : ℚ) : x.ceil = ⌈x⌉ := by
  rw [Rat.ceil_eq_neg_floor_neg, rat_floor_as_int, Int.floor_neg, neg_neg]

theorem floor_and_ceil_of_remainder {p r d : Nat} (hd : 0 < d) (hr : r < d) :
    let x := (p : ℚ) + (r : ℚ) / (d : ℚ)
    x.floor = (p : Int) ∧ x.ceil = ((p + if r = 0 then 0 else 1 : Nat) : Int) := by
  have hdp : (0 : ℚ) < (d : ℚ) := by exact_mod_cast hd
  have hratio : (r : ℚ) / (d : ℚ) < 1 := (div_lt_one hdp).2 (by exact_mod_cast hr)
  have hnn : 0 ≤ (r : ℚ) / (d : ℚ) := div_nonneg (by positivity) hdp.le
  have hceil : ((p : ℚ) + (r : ℚ) / (d : ℚ)).ceil =
      ((p + if r = 0 then 0 else 1 : Nat) : Int) := by
    by_cases hzero : r = 0
    · simp [hzero, rat_ceil_as_int]
    · have hpos : 0 < (r : ℚ) / (d : ℚ) := div_pos (by exact_mod_cast Nat.pos_of_ne_zero hzero) hdp
      rw [rat_ceil_as_int, Int.ceil_eq_iff]
      push_cast
      simp only [hzero, ↓reduceIte]
      constructor <;> linarith
  refine ⟨?_, hceil⟩
  rw [rat_floor_as_int, Int.floor_eq_iff]
  push_cast
  constructor <;> linarith

def directedMagnitude (away negative : Bool) (x : ℚ) : ℚ :=
  let units : Int := if away then x.ceil else x.floor
  if negative then -(units : ℚ) else (units : ℚ)

def directedMode (away : Bool) : wide.QuantumRounding :=
  if away then .AwayFromZero else .TowardZero

theorem directed_roundAt (away negative : Bool) (x : ℚ) :
    RoundAt (directedMode away) 0 negative x (directedMagnitude away negative x) := by
  intro p r d e hd hr he hquantum xeq
  by_cases h : r = 0
  · subst r
    have eqCast : x = ((p * 10 ^ e.toNat : Nat) : ℚ) := by
      rw [xeq]
      have pow : (10 : ℚ) ^ e = ((10 ^ e.toNat : Nat) : ℚ) := by
        conv_lhs => rw [← Int.toNat_of_nonneg he, zpow_natCast]
        norm_cast
      simp only [Nat.cast_zero, zero_div, add_zero, pow, Nat.cast_mul]
    have pow : (10 : ℚ) ^ e = ((10 ^ e.toNat : Nat) : ℚ) := by
      conv_lhs => rw [← Int.toNat_of_nonneg he, zpow_natCast]
      norm_cast
    have hf : x.floor = (p * 10 ^ e.toNat : Nat) := by
      rw [eqCast, rat_floor_as_int, Int.floor_natCast]
    have hc : x.ceil = (p * 10 ^ e.toNat : Nat) := by
      rw [eqCast, rat_ceil_as_int, Int.ceil_natCast]
    cases away <;> cases negative <;>
      simp [directedMagnitude, hf, hc, incrementUnits_exact, decimalValue_eq,
        signedCoefficient, pow, Nat.cast_mul, neg_mul]
  · have ex : e = 0 := hquantum.resolve_right h |>.symm
    subst e
    rw [zpow_zero, mul_one] at xeq
    obtain ⟨hf, hc⟩ := floor_and_ceil_of_remainder (p := p) hd hr
    have hrb : (r != 0) = true := bne_iff_ne.mpr h
    cases away <;> cases negative <;>
      simp [directedMagnitude, directedMode, incrementUnits, roundingIncrement, xeq, hf, hc,
        decimalValue_eq, signedCoefficient, h, hrb]

end Feelite.DivisionProof
