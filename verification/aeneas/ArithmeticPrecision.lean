import DecimalArithmetic
import BoundaryDivisionProof

namespace Feelite.ArithmeticPrecision

open Aeneas Aeneas.Std
open BoundarySpec DecimalStorage DecimalArithmetic
open feelite.Feelite

def Excess (s : ℕ) (q : ℚ) : Prop :=
  ∃ c : ℤ, 10 ^ 76 ≤ c ∧ c < 10 ^ 77 ∧ ¬ (10 : ℤ) ∣ c ∧ q = (c : ℚ) * 10 ^ (-(s : ℤ))

theorem Excess.storage {q : ℚ} {s : ℕ} (h : Excess s q) (le : s ≤ 76) :
    Storable q ∧ ¬ Fits 76 q := by
  obtain ⟨c, lo, hi, last, rfl⟩ := h
  have cap : c.natAbs < 10 ^ 77 := by omega
  refine ⟨⟨c, -(s : ℤ), cap.trans (by decide), by omega, by omega, rfl⟩, ?_⟩
  rw [normalized last]
  omega

theorem excess {q : ℚ} {s : ℕ} (pos : 1 ≤ s) (le : s ≤ 76) (h : Excess s q) :
    Storable q ∧ ¬ Fits 76 q ∧ |q| < 10 ^ 76 := by
  obtain ⟨store, bad⟩ := h.storage le
  refine ⟨store, bad, ?_⟩
  obtain ⟨c, lo, hi, _, rfl⟩ := h
  have nonneg : 0 ≤ c := by omega
  rw [abs_mul, abs_of_nonneg (by exact_mod_cast nonneg : (0 : ℚ) ≤ c),
    zpow_neg, zpow_natCast, abs_of_pos (by positivity), ← div_eq_mul_inv,
    div_lt_iff₀ (by positivity), ← pow_add]
  have bound : (10 : ℚ) ^ 77 ≤ 10 ^ (76 + s) :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  exact lt_of_lt_of_le (by exact_mod_cast hi) bound

theorem simultaneous {d e : ℕ} (left : d ≤ 76) (right : e ≤ 76) (wide : 76 < d + e) :
    let t := 77 - d
    let x := (10 : ℚ) ^ d - 1
    let y := 1 - (10 : ℚ) ^ (-(t : ℤ))
    Fits d x ∧ Fits e y ∧ ∀ op, Excess t (combined op x y) := by
  intro t x y
  have hd : 1 ≤ d := by omega
  have ht : 1 ≤ t := by unfold t; omega
  have sum : d + t = 77 := by unfold t; omega
  have limit : ∀ n : ℕ, 1 ≤ n → n ≤ 76 → 10 ≤ (10 : ℤ) ^ n ∧
      (10 : ℤ) ^ n ≤ 10 ^ 76 ∧ (10 : ℤ) ∣ 10 ^ n := by
    intro n pos small
    exact ⟨le_self_pow₀ (by decide) (by omega), pow_le_pow_right₀ (by decide) small,
      dvd_pow_self _ (by omega)⟩
  obtain ⟨lo, hi, div⟩ := limit d hd left
  obtain ⟨lo', hi', div'⟩ := limit t ht (by omega)
  have id : (10 : ℚ) ^ d * 10 ^ t = 10 ^ 77 := by rw [← pow_add, sum]
  have invert : (10 : ℚ) ^ t * 10 ^ (-(t : ℤ)) = 1 := by
    rw [zpow_neg, zpow_natCast, mul_inv_cancel₀ (by positivity)]
  have expand : (10 : ℚ) ^ 77 * 10 ^ (-(t : ℤ)) = 10 ^ d := by
    rw [← id, mul_assoc, invert, mul_one]
  refine ⟨(nines (t := d) le_rfl).1, (nines (by omega : t ≤ e)).2, ?_⟩
  intro op
  cases op with
  | Add =>
    refine ⟨10 ^ 77 - 1, by decide, by decide, by decide, ?_⟩
    simp only [combined, x, y, Int.cast_sub, Int.cast_pow, Int.cast_ofNat, Int.cast_one,
      sub_mul, expand]
    ring
  | Subtract =>
    refine ⟨10 ^ 77 - 2 * 10 ^ t + 1, by omega, by omega, by omega, ?_⟩
    simp only [combined, x, y, Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_pow,
      Int.cast_ofNat, Int.cast_one, add_mul, sub_mul, expand, mul_assoc, invert]
    ring
  | Multiply =>
    refine ⟨10 ^ 77 - 10 ^ d - 10 ^ t + 1, by omega, by omega, by omega, ?_⟩
    simp only [combined, x, y, Int.cast_add, Int.cast_sub, Int.cast_pow, Int.cast_ofNat,
      Int.cast_one, add_mul, sub_mul, expand, invert]
    ring

theorem all_iff {d e : ℕ} (left : d ≤ 76) (right : e ≤ 76) (op : Operation) :
    (∀ x y, Fits d x → Fits e y → Fits 76 (combined op x y)) ↔ d + e ≤ 76 := by
  constructor
  · intro safe
    by_contra! wide
    obtain ⟨hx, hy, large⟩ := simultaneous left right wide
    exact (excess (by omega) (by omega) (large op)).2.1 (safe _ _ hx hy)
  · intro space x y hx hy
    cases op with
    | Add => exact add_bounded space hx hy
    | Subtract =>
      rw [combined, sub_eq_add_neg]
      exact add_bounded space hx (neg hy)
    | Multiply => exact mul_bounded space hx hy

open RestatementView (ValidSlots WideReads IsNarrow StoreValue)
open feelite.number (WideSlots)

theorem represent (domain : PublicClassificationSpec.FixedExactDecimal → PublicClassificationPremises.Contracts)
    {q : ℚ} (fit : Fits 76 q) : ∃ n : Number, Holds (RestatementView.stored n) q := by
  obtain ⟨x, hx⟩ := (DivisionProof.stored_iff_fits q).mpr
    ((BoundaryDivisionProof.storable_iff q).mpr (capacity fit))
  obtain ⟨tag, classified, _⟩ := classifyNumber_holds (domain x) x.coefficient x.exponent
  refine ⟨.Wide ⟨⟨x, tag⟩⟩, ?_, classified⟩
  exact (BoundaryDivisionProof.value_eq x).symm.trans hx

theorem overflows_for {f input} (target : BoundaryResults.ArithmeticExecutionTarget (Fits 76) f input)
    (domain : PublicClassificationSpec.FixedExactDecimal → PublicClassificationPremises.Contracts)
    {d e : ℕ} (left : d ≤ 76) (right : e ≤ 76) (wide : 76 < d + e) :
    ∃ a b : Number, Classified (RestatementView.stored a) ∧ Classified (RestatementView.stored b) ∧
      Fits d (value (RestatementView.stored a)) ∧ Fits e (value (RestatementView.stored b)) ∧
      ∀ slots (op : Operation) (span : Span) (label : Str),
        let q := combined op (value (RestatementView.stored a)) (value (RestatementView.stored b))
        let run := f slots span label op a b
        Excess (77 - d) q ∧ ¬ Fits 76 q ∧ Storable q ∧
          ((IsNarrow a ∧ IsNarrow b ∨ WideReads) →
            run = failedWithSlots slots (feelite.eval.numeric.range_overflow span label)) := by
  obtain ⟨hx, hy, large⟩ := simultaneous left right wide
  obtain ⟨a, eqx, ax⟩ := represent domain (hx.widen left)
  obtain ⟨b, eqy, by'⟩ := represent domain (hy.widen right)
  refine ⟨a, b, ax, by', eqx.symm ▸ hx, eqy.symm ▸ hy, ?_⟩
  intro slots op span label q run
  have extra : Excess (77 - d) q := by
    unfold q
    rw [eqx, eqy]
    exact large op
  obtain ⟨machine, outside, _⟩ := excess (by omega) (by omega) extra
  exact ⟨extra, outside, machine, fun reads => (target slots span label op a b reads).2 outside⟩

theorem overflows (arithmetic : ExactDecimalArithmeticPremises.Contracts)
    (domain : NumberStorageSpec.ExactStoreContracts PublicClassificationPremises.Contracts)
    (search : BoundaryFinalStatementTypes.OperandSearch)
    {d e : ℕ} (left : d ≤ 76) (right : e ≤ 76) (wide : 76 < d + e) :
    ∃ a b : Number, Classified (RestatementView.stored a) ∧ Classified (RestatementView.stored b) ∧
      Fits d (value (RestatementView.stored a)) ∧ Fits e (value (RestatementView.stored b)) ∧
      ∀ slots (op : Operation) (span : Span) (label : Str),
        let q := combined op (value (RestatementView.stored a)) (value (RestatementView.stored b))
        let run := feelite.eval.numeric.fixed_stored_operation slots span label op a b
        Excess (77 - d) q ∧ ¬ Fits 76 q ∧ Storable q ∧
          ((IsNarrow a ∧ IsNarrow b ∨ WideReads) →
            run = failedWithSlots slots (feelite.eval.numeric.range_overflow span label)) :=
  overflows_for (DecimalArithmetic.correct domain arithmetic search) (fun d => (domain.1 d).classification) left right wide

theorem narrow_words_at (lo hi : U64) (e : ℤ) (bounds : -(2 ^ 31 : ℤ) ≤ e ∧ e < 2 ^ 31)
    (negative : Bool) :
    ∃ n : Number, Holds (RestatementView.stored n)
      (if negative then -(((lo.val + 2 ^ 64 * hi.val) : ℚ) * 10 ^ e) else ((lo.val + 2 ^ 64 * hi.val) : ℚ) * 10 ^ e) ∧ IsNarrow n := by
  classical
  let exponent := I32.ofIntCore e bounds
  let classification : RestatementView.Classification :=
    if PublicClassificationSpec.publishable (PublicClassificationSpec.decimalDigits (lo.val + 2 ^ 64 * hi.val) e) then .Ok () else .Err .Overflow
  let n : Number := .Narrow ⟨RestatementView.narrowFlags negative classification,
    exponent, Array.make 2#usize [lo, hi]⟩
  have exponentVal : (⟨BitVec.ofInt 64 exponent.val⟩ : I64).val = e := by
    have small : exponent.val = e := I32.ofInt_val_eq bounds
    have bound : -(2 ^ 63 : Int) ≤ exponent.val ∧ exponent.val < 2 ^ 63 := by
      rw [small]
      omega
    exact (I64.ofInt_val_eq (x := exponent.val) bound).trans small
  have sign : RestatementView.narrowNegative (RestatementView.narrowFlags negative classification) =
      negative := by
    unfold classification
    split <;> cases negative <;> rfl
  have classified : RestatementView.narrowDomain (RestatementView.narrowFlags negative classification) =
      classification := by
    unfold classification
    split <;> cases negative <;> rfl
  refine ⟨n, ⟨?_, ?_⟩, trivial⟩
  · change PublicClassificationSpec.exactValue (lo.val + 2 ^ 64 * hi.val) (⟨BitVec.ofInt 64 exponent.val⟩ : I64).val
      (RestatementView.narrowNegative (RestatementView.narrowFlags negative classification)) = _
    rw [exponentVal, sign, PublicClassificationSpec.exactValue, BoundaryCommon.scaled]
    cases negative <;> push_cast <;> norm_num
    case true => ring
  · change PublicClassificationSpec.allowedResult (lo.val + 2 ^ 64 * hi.val) (⟨BitVec.ofInt 64 exponent.val⟩ : I64).val
      (RestatementView.narrowDomain (RestatementView.narrowFlags negative classification))
    rw [exponentVal, classified]
    unfold classification
    split <;> assumption

theorem narrow_at (c : U64) (e : ℤ) (bounds : -(2 ^ 31 : ℤ) ≤ e ∧ e < 2 ^ 31)
    (negative : Bool) :
    ∃ n : Number, Holds (RestatementView.stored n)
      (if negative then -((c.val : ℚ) * 10 ^ e) else (c.val : ℚ) * 10 ^ e) ∧ IsNarrow n := by
  simpa using narrow_words_at c 0#u64 e bounds negative

theorem narrow_witness {d e : ℕ} (left : d ≤ 76) (right : e ≤ 76)
    (wide : 76 < d + e) (op : Operation) :
    ∃ a b : Number, IsNarrow a ∧ IsNarrow b ∧ Fits d (value (RestatementView.stored a)) ∧
      Fits e (value (RestatementView.stored b)) ∧
      ¬ Fits 76 (combined op (value (RestatementView.stored a)) (value (RestatementView.stored b))) := by
  let t := 77 - d
  let u := d - 1
  have dt : u + t = 76 := by dsimp [u, t]; omega
  have ht : 1 ≤ t := by dsimp [t]; omega
  have te : t ≤ e := by dsimp [t]; omega
  have powfit (k c : ℕ) (hc : c < 10) :
      Fits (k + 1) ((c : ℚ) * 10 ^ k) := by
    refine ⟨(c : ℤ) * 10 ^ k, 0, ?_, by omega, ?_⟩
    · rw [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast, pow_succ, Nat.mul_comm (10 ^ k) 10]
      exact Nat.mul_lt_mul_of_pos_right hc (Nat.pow_pos (by decide : 0 < (10 : ℕ)))
    · simp
  have additive : ¬ Fits 76 ((10 : ℚ) ^ u + 10 ^ (-(t : ℤ))) := by
    have eq : (10 : ℚ) ^ u + 10 ^ (-(t : ℤ)) =
        ((10 ^ 76 + 1 : ℤ) : ℚ) * 10 ^ (-(t : ℤ)) := by
      rw [Int.cast_add, Int.cast_pow, Int.cast_ofNat, Int.cast_one, add_mul, one_mul, ← dt, pow_add, mul_assoc, zpow_neg, zpow_natCast,
        mul_inv_cancel₀ (by positivity), mul_one]
    rw [eq, normalized (by decide : ¬ (10 : ℤ) ∣ 10 ^ 76 + 1) 76]
    exact fun h => (by decide : ¬ (10 ^ 76 + 1 : ℤ).natAbs < 10 ^ 76) h.1
  have addInputs (negative : Bool) :
      ∃ a b : Number, IsNarrow a ∧ IsNarrow b ∧ Fits d (value (RestatementView.stored a)) ∧
        Fits e (value (RestatementView.stored b)) ∧
        value (RestatementView.stored a) = (10 : ℚ) ^ u ∧
        value (RestatementView.stored b) = if negative then -(10 ^ (-(t : ℤ))) else 10 ^ (-(t : ℤ)) := by
    obtain ⟨a, ha, na⟩ := narrow_at 1#u64 u (by dsimp [u]; omega) false
    obtain ⟨b, hb, nb⟩ := narrow_at 1#u64 (-(t : ℤ)) (by dsimp [t]; omega) negative
    have ax : value (RestatementView.stored a) = (10 : ℚ) ^ u := by
      simpa only [show (1#u64).val = 1 from rfl, Nat.cast_one, one_mul, zpow_natCast, Bool.false_eq_true,
        ite_false] using ha.1
    have by' : value (RestatementView.stored b) = if negative then -(10 ^ (-(t : ℤ))) else 10 ^ (-(t : ℤ)) := by
      simpa only [show (1#u64).val = 1 from rfl, Nat.cast_one, one_mul] using hb.1
    have fit : Fits e ((10 : ℚ) ^ (-(t : ℤ))) :=
      ⟨1, t, by simpa using (one_lt_pow₀ (by decide : 1 < (10 : ℕ)) (by omega : e ≠ 0)),
        te, by simp⟩
    refine ⟨a, b, na, nb, ax.symm ▸ ?_, by'.symm ▸ ?_, ax, by'⟩
    · simpa using (powfit u 1 (by decide)).widen (by dsimp [u]; omega : u + 1 ≤ d)
    · cases negative
      · exact fit
      · exact DecimalStorage.neg fit
  cases op with
  | Add =>
    obtain ⟨a, b, na, nb, ha, hb, ax, by'⟩ := addInputs false
    exact ⟨a, b, na, nb, ha, hb, by simpa [combined, ax, by'] using additive⟩
  | Subtract =>
    obtain ⟨a, b, na, nb, ha, hb, ax, by'⟩ := addInputs true
    exact ⟨a, b, na, nb, ha, hb, by simpa [combined, ax, by'] using additive⟩
  | Multiply =>
    let v := t - 1
    have uv : u + v = 75 := by dsimp [v]; omega
    obtain ⟨a, ha, na⟩ := narrow_at 4#u64 u (by dsimp [u]; omega) false
    obtain ⟨b, hb, nb⟩ := narrow_at 4#u64 v (by dsimp [v, t]; omega) false
    have ax : value (RestatementView.stored a) = 4 * 10 ^ u := by
      simpa only [show (4#u64).val = 4 from rfl, Nat.cast_ofNat, zpow_natCast, Bool.false_eq_true,
        ite_false] using ha.1
    have by' : value (RestatementView.stored b) = 4 * 10 ^ v := by
      simpa only [show (4#u64).val = 4 from rfl, Nat.cast_ofNat, zpow_natCast, Bool.false_eq_true,
        ite_false] using hb.1
    refine ⟨a, b, na, nb, ax.symm ▸ (powfit u 4 (by decide)).widen
      (by dsimp [u]; omega), by'.symm ▸ (powfit v 4 (by decide)).widen (by omega), ?_⟩
    intro fit
    have bound := magnitude_lt fit
    rw [combined, ax, by', mul_mul_mul_comm, ← pow_add, uv] at bound
    norm_num at bound

theorem calls_iff_for {f input} (target : BoundaryResults.ArithmeticExecutionTarget (Fits 76) f input)
    {d e : ℕ} (left : d ≤ 76) (right : e ≤ 76)
    (op : Operation) (slots : WideSlots) (span : Span) (label : Str) :
    let success := fun a b => Successful (f slots span label op a b)
      (combined op (value (RestatementView.stored a)) (value (RestatementView.stored b)))
    ((∀ a b, Fits d (value (RestatementView.stored a)) → Fits e (value (RestatementView.stored b)) →
      success a b) → d + e ≤ 76) ∧
    (d + e ≤ 76 → ValidSlots slots → ∀ a b, Fits d (value (RestatementView.stored a)) →
      Fits e (value (RestatementView.stored b)) → (WideReads ∨ IsNarrow a ∧ IsNarrow b) →
      BoundaryResults.StorageContent (input op a b) →
      (BoundaryResults.StorageReturnCondition slots (input op a b) → success a b) ∧
      ∀ out next, f slots span label op a b = .ok (out, next) → ValidSlots next) := by
  constructor
  · intro safe
    by_contra! wide
    obtain ⟨a, b, na, nb, ha, hb, outside⟩ := narrow_witness left right wide op
    exact outside ((success_iff_for target slots span label op a b).1 (safe a b ha hb) (Or.inr ⟨na, nb⟩))
  · intro space valid a b ha hb reads content
    exact (success_iff_for target slots span label op a b).2
      ((all_iff left right op).mpr space _ _ ha hb) valid reads content

noncomputable def arithmeticRun (slots : WideSlots) := fun span label op a b =>
  feelite.eval.numeric.fixed_stored_operation slots span label op a b

theorem calls_iff :
  NumberStorageSpec.ExactStoreContracts PublicClassificationPremises.Contracts →
  ExactDecimalArithmeticPremises.Contracts →
  BoundaryFinalStatementTypes.OperandSearch →
  ∀ (d e : ℕ), d ≤ 76 → e ≤ 76 →
    ∀ (op : Operation) (span : Span) (label : Str) (slots : WideSlots),
      let success := fun a b =>
        Successful (arithmeticRun slots span label op a b)
          (combined op (value (RestatementView.stored a)) (value (RestatementView.stored b)))
      ((∀ a b, Fits d (value (RestatementView.stored a)) → Fits e (value (RestatementView.stored b)) →
        success a b) → d + e ≤ 76) ∧
      (d + e ≤ 76 → ValidSlots slots → ∀ a b, Fits d (value (RestatementView.stored a)) →
        Fits e (value (RestatementView.stored b)) →
        (IsNarrow a ∨ WideReads) → (IsNarrow b ∨ WideReads) → ArithmeticContent op a b →
        (ArithmeticReturns slots op a b → success a b) ∧
        ∀ out next, arithmeticRun slots span label op a b = .ok (out, next) → ValidSlots next) := by
  intro library arithmetic search d e left right op span label slots
  refine ⟨(calls_iff_for (DecimalArithmetic.correct library arithmetic search) left right op slots span label).1, ?_⟩
  intro space valid a b ha hb ra rb content
  have reads : WideReads ∨ IsNarrow a ∧ IsNarrow b := by
    rcases ra with na | read
    · exact rb.elim (fun nb => Or.inr ⟨na, nb⟩) Or.inl
    · exact Or.inl read
  exact (DecimalArithmetic.success_iff library arithmetic search slots span label op a b).2
    ((all_iff left right op).mpr space _ _ ha hb) valid reads content

end Feelite.ArithmeticPrecision

#print axioms Feelite.DecimalStorage.Fits.widen
#print axioms Feelite.DecimalStorage.add_bounded
#print axioms Feelite.DecimalStorage.mul_bounded
#print axioms Feelite.ArithmeticPrecision.excess
#print axioms Feelite.ArithmeticPrecision.simultaneous
#print axioms Feelite.ArithmeticPrecision.all_iff
#print axioms Feelite.ArithmeticPrecision.overflows
#print axioms Feelite.ArithmeticPrecision.calls_iff
