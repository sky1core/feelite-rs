import PublicClassificationSpec
import PublicClassificationSpecIndependent

open Aeneas.Std (I64 Result U64)
open feelite.feelite_decnum (Uint256)

private theorem foldr_eq_limbsValue (words : List U64) :
    words.foldr (fun word higher => word.val + 2 ^ 64 * higher) 0 =
      Feelite.PublicClassificationSpecIndependent.limbsValue words := by
  induction words with
  | nil => rfl
  | cons word words ih =>
    simp only [List.foldr_cons, Feelite.PublicClassificationSpecIndependent.limbsValue, ih]

theorem Feelite.PublicClassificationSpecIndependent.coefficientValue_eq (c : Uint256) :
    Feelite.PublicClassificationSpec.coefficientValue c = Feelite.PublicClassificationSpecIndependent.coefficientValue c :=
  foldr_eq_limbsValue c.val

private theorem decimalDigits_mul_pow (m k : ℕ) (t : ℤ) (hm : ¬ 10 ∣ m) :
    Feelite.PublicClassificationSpec.decimalDigits (m * 10 ^ k) t =
      let s := Feelite.PublicClassificationSpecIndependent.digitCount m
      let normalizedExponent := t + (k : ℤ)
      let decimalPoint := (s : ℤ) + normalizedExponent
      ⟨false, decimalPoint - 1, s, max 1 decimalPoint.toNat, (-normalizedExponent).toNat⟩ := by
  have hm0 : m ≠ 0 := by omega
  have hnonzero : m * 10 ^ k ≠ 0 := mul_ne_zero hm0 (pow_ne_zero _ (by decide))
  have hd : Nat.digits 10 (m * 10 ^ k) = List.replicate k 0 ++ Nat.digits 10 m := by
    rw [mul_comm, Nat.digits_base_pow_mul (by decide : 1 < (10 : ℕ)) (Nat.pos_of_ne_zero hm0)]
  have hdrop : (Nat.digits 10 (m * 10 ^ k)).dropWhile (· == 0) = Nat.digits 10 m := by
    rw [hd, List.dropWhile_append_of_pos (by simp)]
    rw [Nat.digits_eq_cons_digits_div (by decide : 1 < (10 : ℕ)) hm0]
    have hmod : m % 10 ≠ 0 := by omega
    simp [hmod]
  have hlength : (Nat.digits 10 (m * 10 ^ k)).length - (Nat.digits 10 m).length = k := by
    rw [hd, List.length_append, List.length_replicate]
    omega
  unfold Feelite.PublicClassificationSpec.decimalDigits Feelite.PublicClassificationSpecIndependent.digitCount
  simp only [ite_eq_right hnonzero, hdrop, hlength]

theorem Feelite.PublicClassificationSpecIndependent.magnitude_at_least (m : ℕ) (t bound : ℤ) (hm : m ≠ 0) :
    (10 : ℚ) ^ bound ≤ |Feelite.PublicClassificationSpecIndependent.valueOf m t| ↔
      bound ≤ (Feelite.PublicClassificationSpecIndependent.digitCount m : ℤ) + t - 1 := by
  let len := Feelite.PublicClassificationSpecIndependent.digitCount m
  have hlen : 0 < len := by
    simp [len, Feelite.PublicClassificationSpecIndependent.digitCount, List.length_pos_iff, Nat.digits_ne_nil_iff_ne_zero, hm]
  have hlo : 10 ^ (len - 1) ≤ m :=
    (Nat.lt_digits_length_iff (by decide : 1 < (10 : ℕ)) m).mp (by change len - 1 < len; omega)
  have hhi : m < 10 ^ len :=
    (Nat.digits_length_le_iff (by decide : 1 < (10 : ℕ)) m).mp le_rfl
  have hs : (1 : ℚ) < 10 := by norm_num
  have hp : 0 < (10 : ℚ) ^ t := zpow_pos (by norm_num) t
  have habs : |Feelite.PublicClassificationSpecIndependent.valueOf m t| = (m : ℚ) * 10 ^ t := by
    unfold Feelite.PublicClassificationSpecIndependent.valueOf
    exact abs_of_nonneg (mul_nonneg (by positivity) hp.le)
  have lower : (10 : ℚ) ^ ((len : ℤ) + t - 1) ≤ (m : ℚ) * 10 ^ t := by
    rw [show (len : ℤ) + t - 1 = ((len - 1 : ℕ) : ℤ) + t by omega,
      zpow_add₀ (by norm_num : (10 : ℚ) ≠ 0), zpow_natCast]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hlo) hp.le
  have upper : (m : ℚ) * 10 ^ t < (10 : ℚ) ^ ((len : ℤ) + t) := by
    rw [zpow_add₀ (by norm_num : (10 : ℚ) ≠ 0), zpow_natCast]
    exact mul_lt_mul_of_pos_right (by exact_mod_cast hhi) hp
  rw [habs]
  change _ ↔ bound ≤ (len : ℤ) + t - 1
  constructor
  · intro h
    by_contra hbound
    have hle : (len : ℤ) + t ≤ bound := by omega
    exact (not_lt_of_ge ((zpow_le_zpow_right₀ hs.le hle).trans h)) upper
  · intro h
    exact (zpow_le_zpow_right₀ hs.le h).trans lower

private theorem allowedResult_iff_value (c : ℕ) (e : ℤ) (r : Feelite.PublicClassificationSpec.Classification) :
    Feelite.PublicClassificationSpec.allowedResult c e r ↔
      Feelite.PublicClassificationSpecIndependent.Allowed (Feelite.PublicClassificationSpecIndependent.valueOf c e) r := by
  by_cases hc : c = 0
  · subst c
    have hp : Feelite.PublicClassificationSpecIndependent.Publishable
        (Feelite.PublicClassificationSpecIndependent.valueOf 0 e) :=
      Or.inl ((Feelite.PublicClassificationSpecIndependent.valueOf_eq_zero 0 e).mpr rfl)
    rcases r with ⟨⟨⟩⟩ | ⟨_ | _ | _⟩ <;>
      simp [Feelite.PublicClassificationSpec.allowedResult, Feelite.PublicClassificationSpec.decimalDigits,
      Feelite.PublicClassificationSpec.publishable, Feelite.PublicClassificationSpec.rangeViolation,
      Feelite.PublicClassificationSpec.fractionalViolation, Feelite.PublicClassificationSpec.significantViolation,
      Feelite.PublicClassificationSpecIndependent.Allowed, hp]
  · let m := (Feelite.PublicClassificationSpecIndependent.stripTens c c).1
    let k := (Feelite.PublicClassificationSpecIndependent.stripTens c c).2
    let t := e + (k : ℤ)
    let s := Feelite.PublicClassificationSpecIndependent.digitCount m
    have hm : ¬ 10 ∣ m := Feelite.PublicClassificationSpecIndependent.stripTens_not_dvd c c hc le_rfl
    have hm0 : m ≠ 0 := by omega
    have hform : Feelite.PublicClassificationSpecIndependent.IsNormalForm
        (Feelite.PublicClassificationSpecIndependent.valueOf c e) (m : ℤ) t :=
      Feelite.PublicClassificationSpecIndependent.valueOf_normalForm c e hc
    have hvalue : Feelite.PublicClassificationSpecIndependent.valueOf c e =
        Feelite.PublicClassificationSpecIndependent.valueOf m t := by
      simpa only [Feelite.PublicClassificationSpecIndependent.valueOf, Int.cast_natCast] using hform.2
    have hd : Feelite.PublicClassificationSpec.decimalDigits c e =
        ⟨false, (s : ℤ) + t - 1, s, max 1 ((s : ℤ) + t).toNat, (-t).toNat⟩ :=
      (congrArg (fun n => Feelite.PublicClassificationSpec.decimalDigits n e)
        (Feelite.PublicClassificationSpecIndependent.stripTens_eq c c)).trans (decimalDigits_mul_pow m k e hm)
    have hrange : ¬ Feelite.PublicClassificationSpec.rangeViolation (Feelite.PublicClassificationSpec.decimalDigits c e) ↔
        Feelite.PublicClassificationSpecIndependent.MagnitudeInRange (Feelite.PublicClassificationSpecIndependent.valueOf c e) ∧
        ¬ Feelite.PublicClassificationSpecIndependent.IntegerPartExceeds
          (Feelite.PublicClassificationSpecIndependent.valueOf c e) := by
      unfold Feelite.PublicClassificationSpec.rangeViolation Feelite.PublicClassificationSpecIndependent.MagnitudeInRange
      rw [hd, Feelite.PublicClassificationSpecIndependent.integerPartExceeds_iff, hvalue]
      simp only [eq_self, true_and]
      have hupper : |Feelite.PublicClassificationSpecIndependent.valueOf m t| < (10 : ℚ) ^ (38 : ℤ) ↔
          (s : ℤ) + t - 1 < 38 := by
        rw [← not_le, Feelite.PublicClassificationSpecIndependent.magnitude_at_least m t 38 hm0, not_le]
      rw [Feelite.PublicClassificationSpecIndependent.magnitude_at_least m t (-38) hm0, not_le, hupper]
      omega
    have hfrac : Feelite.PublicClassificationSpec.fractionalViolation (Feelite.PublicClassificationSpec.decimalDigits c e) ↔
        Feelite.PublicClassificationSpecIndependent.FractionalExceeds (Feelite.PublicClassificationSpecIndependent.valueOf c e) := by
      rw [Feelite.PublicClassificationSpecIndependent.fractionalExceeds_iff hform, Feelite.PublicClassificationSpec.fractionalViolation, hd]
      change 38 < (-t).toNat ↔ (38 : ℤ) < -t
      omega
    have hsig : Feelite.PublicClassificationSpec.significantViolation (Feelite.PublicClassificationSpec.decimalDigits c e) ↔
        Feelite.PublicClassificationSpecIndependent.SignificantExceeds (Feelite.PublicClassificationSpecIndependent.valueOf c e) := by
      rw [Feelite.PublicClassificationSpecIndependent.significantExceeds_iff hform,
        ← Feelite.PublicClassificationSpecIndependent.lt_digitCount_iff, Feelite.PublicClassificationSpec.significantViolation, hd]
      rfl
    have hp : Feelite.PublicClassificationSpec.publishable (Feelite.PublicClassificationSpec.decimalDigits c e) ↔
        Feelite.PublicClassificationSpecIndependent.Publishable (Feelite.PublicClassificationSpecIndependent.valueOf c e) := by
      unfold Feelite.PublicClassificationSpec.publishable Feelite.PublicClassificationSpecIndependent.Publishable
      rw [Feelite.PublicClassificationSpecIndependent.valueOf_eq_zero, hrange, hfrac, hsig]
      tauto
    rcases r with ⟨⟨⟩⟩ | ⟨error⟩
    · exact hp
    · cases error <;>
        simp only [Feelite.PublicClassificationSpec.allowedResult, Feelite.PublicClassificationSpecIndependent.Allowed, hp, hfrac, hsig]
      all_goals unfold Feelite.PublicClassificationSpecIndependent.Publishable
      all_goals rw [Feelite.PublicClassificationSpecIndependent.valueOf_eq_zero]
      all_goals tauto

theorem allowedResult_iff_exactValue (c : Uint256) (e : I64) (r : Feelite.PublicClassificationSpec.Classification) :
    Feelite.PublicClassificationSpec.allowedResult (Feelite.PublicClassificationSpec.coefficientValue c) e.val r ↔
      Feelite.PublicClassificationSpecIndependent.Allowed (Feelite.PublicClassificationSpecIndependent.exactValue c e) r := by
  rw [Feelite.PublicClassificationSpecIndependent.coefficientValue_eq]
  exact allowedResult_iff_value _ _ _

theorem allowedResult_iff_signedValue (d : Feelite.PublicClassificationSpec.FixedExactDecimal)
    (r : Feelite.PublicClassificationSpec.Classification) :
    Feelite.PublicClassificationSpec.allowedResult (Feelite.PublicClassificationSpec.coefficientValue d.coefficient) d.exponent.val r ↔
      Feelite.PublicClassificationSpecIndependent.Allowed (Feelite.PublicClassificationSpecIndependent.signedValue d) r :=
  (allowedResult_iff_exactValue d.coefficient d.exponent r).trans
    (Feelite.PublicClassificationSpecIndependent.allowed_signedValue d r).symm

theorem classifyNumber_targets_equiv (f : Uint256 → I64 → Result Feelite.PublicClassificationSpec.Classification) :
    Feelite.PublicClassificationSpec.ClassifyNumberTarget f ↔ Feelite.PublicClassificationSpecIndependent.ClassifyNumberTarget f := by
  constructor
  · intro h c e
    obtain ⟨r, ha, hf⟩ := h c e
    exact ⟨r, hf, (allowedResult_iff_exactValue c e r).mp ha⟩
  · intro h c e
    obtain ⟨r, hf, ha⟩ := h c e
    exact ⟨r, (allowedResult_iff_exactValue c e r).mpr ha, hf⟩

namespace Feelite.PublicClassificationSpecEquivalence

open Aeneas.Std RestatementView PublicClassificationSpec
open feelite.number (WideSlots Number)

abbrev Store := WideSlots → FixedExactDecimal → Result (Number × WideSlots)

theorem fromExact_targets_equiv :
  ∀ f : Store,
    FromExactTarget f ↔
      (PublicClassificationSpecIndependent.FromExactTarget f ∧
        (∀ slots input output finalSlots, ValidSlots slots →
          f slots input = .ok (output, finalSlots) →
          valueOf (stored output).1 = valueOf input)) := by
  intro f
  constructor
  · intro h
    constructor
    · intro slots input valid
      obtain ⟨out, next, run, nextValid, _, allowed⟩ := h slots input valid
      exact ⟨out, next, run, nextValid,
        (allowedResult_iff_signedValue input (stored out).2).mp allowed⟩
    · intro slots input out next valid run
      obtain ⟨actual, actualNext, actualRun, _, equal, _⟩ := h slots input valid
      have eq := Result.ok_injective (actualRun.symm.trans run)
      have same : actual = out := congrArg Prod.fst eq
      exact same ▸ equal
  · rintro ⟨h, values⟩ slots input valid
    obtain ⟨out, next, run, nextValid, allowed⟩ := h slots input valid
    exact ⟨out, next, run, nextValid, values slots input out next valid run,
      (allowedResult_iff_signedValue input (stored out).2).mpr allowed⟩

noncomputable def storeZero : Store := fun slots input =>
  let publishable := PublicClassificationSpecIndependent.Publishable (PublicClassificationSpecIndependent.signedValue input)
  let flags := @ite feelite.number.NarrowFlags publishable (Classical.propDecidable publishable)
    .Positive .PositiveOverflow
  .ok (.Narrow { flags, exponent := 0#i32, coefficient := Array.make 2#usize [0#u64, 0#u64] }, slots)

theorem storeZero_counterexample :
    PublicClassificationSpecIndependent.FromExactTarget storeZero ∧ ¬ FromExactTarget storeZero := by
  constructor
  · intro slots input valid
    classical
    by_cases isPublic : PublicClassificationSpecIndependent.Publishable (PublicClassificationSpecIndependent.signedValue input)
    · refine ⟨.Narrow ⟨.Positive, 0#i32, Array.make 2#usize [0#u64, 0#u64]⟩, slots,
        ?_, valid, isPublic⟩
      simp only [storeZero, ite_eq_left isPublic]
    · refine ⟨.Narrow ⟨.PositiveOverflow, 0#i32, Array.make 2#usize [0#u64, 0#u64]⟩, slots,
        ?_, valid, isPublic⟩
      simp only [storeZero, ite_eq_right isPublic]
  · intro h
    let slots : WideSlots := ⟨Array.repeat 8#usize none, 0#usize⟩
    let input : FixedExactDecimal :=
      ⟨Array.make 4#usize [1#u64, 0#u64, 0#u64, 0#u64], 0#i64, false⟩
    let output : Number := .Narrow ⟨.Positive, 0#i32, Array.make 2#usize [0#u64, 0#u64]⟩
    have isPublic : PublicClassificationSpecIndependent.Publishable (PublicClassificationSpecIndependent.signedValue input) :=
      (allowedResult_iff_signedValue input (.Ok ())).mp (by
        change PublicClassificationSpec.publishable (PublicClassificationSpec.decimalDigits 1 0)
        simp [PublicClassificationSpec.publishable, PublicClassificationSpec.decimalDigits, PublicClassificationSpec.rangeViolation,
          PublicClassificationSpec.fractionalViolation, PublicClassificationSpec.significantViolation])
    have run : storeZero slots input = .ok (output, slots) := by
      simp only [storeZero, ite_eq_left isPublic, output]
    have eq := ((fromExact_targets_equiv storeZero).mp h).2 slots input output slots (by change 0 < 8; decide) run
    have zero : valueOf (stored output).1 = 0 := by decide +kernel
    have one : valueOf input = 1 := by decide +kernel
    rw [zero, one] at eq
    exact (by decide : (0 : ℚ) ≠ 1) eq

theorem fromExact_unstrengthened_counterexample :
    ∃ f : Store, PublicClassificationSpecIndependent.FromExactTarget f ∧ ¬ FromExactTarget f :=
  ⟨storeZero, storeZero_counterexample⟩

end Feelite.PublicClassificationSpecEquivalence

export Feelite.PublicClassificationSpecEquivalence (fromExact_targets_equiv fromExact_unstrengthened_counterexample)
