import ArithmeticPrecision
import DecimalDivision

namespace Feelite.RemainderPrecision

open Aeneas Aeneas.Std
open BoundarySpec DecimalStorage DecimalDivision
open ArithmeticPrecision (Excess excess)
open private distinct from DecimalArithmetic
open feelite.Feelite

theorem pair :
  ∀ (d e : ℕ) (_left : d ≤ 76) (_right : e ≤ 76) (_wide : 76 < d + e),
    let x := -(10 : ℚ) ^ (-(d : ℤ))
    let y := (10 : ℚ) ^ (77 - d) - 1
    Fits d x ∧ Fits e y ∧ 0 < y ∧ Excess d (remainder x y) := by
  intro d e left right wide x y
  let t := 77 - d
  have pos : 1 ≤ d := by omega
  have ht : 1 ≤ t := by unfold t; omega
  have big : (10 : ℚ) ≤ 10 ^ t := le_self_pow₀ (by norm_num) (by omega)
  have small : (10 : ℚ) ^ (-(d : ℤ)) ≤ 1 := by
    rw [zpow_neg, zpow_natCast]
    exact inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
  have hy : 0 < y := by change (0 : ℚ) < 10 ^ t - 1; linarith
  have floor : ⌊x / y⌋ = -1 := by
    rw [Int.floor_eq_iff, le_div_iff₀ hy, div_lt_iff₀ hy]
    change ((-1 : ℤ) : ℚ) * (10 ^ t - 1) ≤ -(10 : ℚ) ^ (-(d : ℤ)) ∧ _
    norm_num at small ⊢
    constructor
    · linarith
    · unfold x; exact neg_neg_of_pos (by positivity)
  have top : (10 : ℤ) ^ d ≤ 10 ^ 76 := pow_le_pow_right₀ (by decide) left
  have bottom : 10 ≤ (10 : ℤ) ^ d := le_self_pow₀ (by decide) (by omega)
  have ten : (10 : ℤ) ∣ 10 ^ d := dvd_pow_self _ (by omega)
  refine ⟨neg ⟨1, d, ?_, le_rfl, by simp⟩, (nines (t := t) le_rfl).1.widen (by unfold t; omega), hy,
    10 ^ 77 - 10 ^ d - 1, by omega, by omega, by omega, ?_⟩
  · exact lt_of_lt_of_le (by decide : (1 : ℤ).natAbs < 10 ^ 1) (Nat.pow_le_pow_right (by decide) pos)
  · have factor : (10 : ℚ) ^ 77 = 10 ^ (77 - d) * 10 ^ d := by
      rw [← pow_add, Nat.sub_add_cancel (by omega)]
    have cancel : (10 : ℚ) ^ d * 10 ^ (-(d : ℤ)) = 1 := by
      rw [zpow_neg, zpow_natCast, mul_inv_cancel₀ (by positivity)]
    rw [remainder, floor, Int.cast_neg, Int.cast_one, Int.cast_sub, Int.cast_sub,
      Int.cast_pow, Int.cast_pow, Int.cast_ofNat, Int.cast_one, factor]
    conv_rhs => rw [sub_mul, sub_mul, mul_assoc _ ((10 : ℚ) ^ d), cancel]
    unfold x y
    ring

theorem all_iff :
  ∀ (d e : ℕ) (_left : d ≤ 76) (_right : e ≤ 76),
    (∀ x y, Fits d x → Fits e y → y ≠ 0 → Fits 76 (remainder x y)) ↔ d + e ≤ 76 := by
  intro d e left right
  refine ⟨?_, fun space x y hx hy nz => remainder_bounded d e space x y hx hy nz⟩
  intro all
  by_contra! wide
  obtain ⟨hx, hy, pos, large⟩ := pair d e left right wide
  exact (excess (by omega) left large).2.1 (all _ _ hx hy pos.ne')

open RestatementView (WideReads stored IsNarrow ValidSlots)
open feelite.number (WideSlots)

private theorem narrow_counterexample (d e : ℕ) (left : d ≤ 76) (right : e ≤ 76)
    (wide : 76 < d + e) :
    ∃ a b : Number, Holds (stored a) (value (stored a)) ∧ Holds (stored b) (value (stored b)) ∧
      IsNarrow a ∧ IsNarrow b ∧ Fits d (value (stored a)) ∧ Fits e (value (stored b)) ∧
      value (stored b) ≠ 0 ∧ Excess d (remainder (value (stored a)) (value (stored b))) := by
  let t := 76 - d
  have td : t + d = 76 := by dsimp [t]; omega
  obtain ⟨a, ⟨ax, ac⟩, na⟩ := ArithmeticPrecision.narrow_at 1#u64 (-(d : ℤ)) (by omega) true
  obtain ⟨b, ⟨by', bc⟩, nb⟩ := ArithmeticPrecision.narrow_at 9#u64 t (by dsimp [t]; omega) false
  have ax' : value (stored a) = -(10 : ℚ) ^ (-(d : ℤ)) := by simpa using ax
  have by'' : value (stored b) = 9 * (10 : ℚ) ^ t := by simpa using by'
  refine ⟨a, b, ⟨rfl, ac⟩, ⟨rfl, bc⟩, na, nb, ?_, ?_, ?_, ?_⟩
  · rw [ax']
    apply neg
    refine ⟨1, d, ?_, le_rfl, by simp⟩
    exact one_lt_pow₀ (by decide) (by omega)
  · rw [by'']
    refine ⟨9 * 10 ^ t, 0, ?_, Nat.zero_le _, by simp⟩
    rw [Int.natAbs_mul, Int.natAbs_pow]
    change 9 * 10 ^ t < 10 ^ e
    calc
      _ < 10 ^ (t + 1) := by
        rw [pow_succ, mul_comm 9]
        exact Nat.mul_lt_mul_of_pos_left (by decide) (by positivity)
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)
  · rw [by'']
    positivity
  · rw [ax', by'']
    have pos : (0 : ℚ) < 9 * 10 ^ t := by positivity
    have small : (10 : ℚ) ^ (-(d : ℤ)) ≤ 1 := by
      rw [zpow_neg, zpow_natCast]
      exact inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
    have big : (1 : ℚ) ≤ 10 ^ t := one_le_pow₀ (by norm_num)
    have floor : ⌊-(10 : ℚ) ^ (-(d : ℤ)) / (9 * 10 ^ t)⌋ = -1 := by
      rw [Int.floor_eq_iff, le_div_iff₀ pos, div_lt_iff₀ pos]
      constructor
      · norm_num at small ⊢
        linarith
      · norm_num
    refine ⟨9 * 10 ^ 76 - 1, by decide, by decide, by decide, ?_⟩
    have power : (10 : ℚ) ^ 76 * 10 ^ (-(d : ℤ)) = 10 ^ t := by
      rw [← td, pow_add, mul_assoc, zpow_neg, zpow_natCast, mul_inv_cancel₀ (by positivity), mul_one]
    rw [remainder, floor]
    rw [Int.cast_sub, Int.cast_mul, Int.cast_pow]
    simp only [Int.cast_ofNat, Int.cast_one, Int.cast_neg]
    rw [sub_mul, mul_assoc _ ((10 : ℚ) ^ 76), power]
    ring

theorem overflow :
  ∀ (_contract : feelite.Feelite.DecimalModuloPremises.Contracts)
    (_option : BoundaryCallerPremises.OkOrElsePremise BoundaryCallerPremises.extractedOkOrElse)
    (_storage : PublicClassificationPremises.StorageContracts PublicClassificationPremises.Contracts False)
    (d e : ℕ) (_left : d ≤ 76) (_right : e ≤ 76) (_wide : 76 < d + e) (slots : WideSlots) (span : Span) (label : Str),
    ∃ a b : Number, Classified (stored a) ∧ Classified (stored b) ∧ Fits d (value (stored a)) ∧ Fits e (value (stored b)) ∧
      value (stored b) ≠ 0 ∧
      let q := remainder (value (stored a)) (value (stored b))
      let run := feelite.eval.builtin_scalar.modulo slots span label a b
      Excess d q ∧ ¬ Fits 76 q ∧ CoefficientFits q ∧
        run = (do let out ← failed (feelite.eval.numeric.range_overflow span label); pure (out, slots)) := by
  intro contract option storage d e left right wide slots span label
  obtain ⟨a, b, ha, hb, na, nb, hx, hy, nz, extra⟩ := narrow_counterexample d e left right wide
  obtain ⟨store, bad, _⟩ := excess (by omega) left extra
  have coeff := coefficient_of_storable _ store
  exact ⟨a, b, ha.2, hb.2, hx, hy, nz, extra, bad, coeff,
    modulo_rejected contract option storage slots span label a b (Or.inl ⟨na, nb⟩) nz bad⟩

theorem calls_iff :
  feelite.Feelite.DecimalModuloPremises.Contracts →
  ∀ (d e : ℕ), d ≤ 76 → e ≤ 76 →
  ∀ slots span label,
    (BoundaryCallerPremises.OkOrElsePremise BoundaryCallerPremises.extractedOkOrElse →
      PublicClassificationPremises.StorageContracts PublicClassificationPremises.Contracts True →
      ((∀ a b : Number, Fits d (value (stored a)) → Fits e (value (stored b)) →
          let y := value (stored b)
          let run := feelite.eval.builtin_scalar.modulo slots span label a b
          (y = 0 → (∃ outcome, ZeroDivisor outcome span label ∧ run = (do let out ← outcome; pure (out, slots)))) ∧
          (y ≠ 0 → ∃ n next, run = .ok (.Ok n, next) ∧ Holds (stored n) (remainder (value (stored a)) y))) → d + e ≤ 76)) ∧
    (d + e ≤ 76 →
      ∀ a b : Number, Fits d (value (stored a)) → Fits e (value (stored b)) →
        let y := value (stored b)
        let run := feelite.eval.builtin_scalar.modulo slots span label a b
        (IsNarrow a ∧ IsNarrow b ∨ WideReads) →
        (y = 0 → (∃ outcome, ZeroDivisor outcome span label ∧ run = (do let out ← outcome; pure (out, slots)))) ∧
        (y ≠ 0 → BoundaryCallerPremises.OkOrElsePremise BoundaryCallerPremises.extractedOkOrElse →
          PublicClassificationPremises.StorageContracts PublicClassificationPremises.Contracts True → ValidSlots slots → moduloSuccess slots span label a b (remainder (value (stored a)) y))) := by
  intro contract d e left right slots span label
  constructor
  · intro option storage all
    by_contra! wide
    have domain := storage.classification
    have relaxed : PublicClassificationPremises.StorageContracts PublicClassificationPremises.Contracts False :=
      ⟨domain, False.elim, storage.branch, storage.fromResidual⟩
    obtain ⟨a, b, _, _, hx, hy, nz, _, _, _, failure⟩ :=
      overflow contract option relaxed d e left right wide slots span label
    obtain ⟨n, next, call, _⟩ := (all a b hx hy).2 nz
    have rejected : feelite.eval.builtin_scalar.modulo slots span label a b =
        failedWithSlots slots (feelite.eval.numeric.range_overflow span label) := by
      simpa only [failed, failedWithSlots, bind_tc_eq, pure_tc_eq, Std.bind_assoc, Std.bind_ok] using failure
    exact distinct slots n next _ (call.symm.trans rejected)
  · intro space a b hx hy
    dsimp only
    intro reads
    obtain ⟨zero, done⟩ := modulo contract slots span label a b reads
    exact ⟨zero, fun nz option storage => (done nz option storage).1
      (remainder_bounded d e space _ _ hx hy nz)⟩

end Feelite.RemainderPrecision

#print axioms Feelite.DecimalDivision.coefficient_of_storable
#print axioms Feelite.DecimalDivision.remainder_bounded
#print axioms Feelite.ArithmeticPrecision.Excess.storage
#print axioms Feelite.RemainderPrecision.pair
#print axioms Feelite.RemainderPrecision.all_iff
#print axioms Feelite.RemainderPrecision.overflow
#print axioms Feelite.RemainderPrecision.calls_iff
