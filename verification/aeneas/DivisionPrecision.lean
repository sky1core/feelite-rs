import ArithmeticPrecision
import DecimalDivision
import FinitePrecision
import DivisionRounding

namespace Feelite.DivisionPrecision

open Aeneas Aeneas.Std
open BoundarySpec DecimalStorage DecimalDivision
open ArithmeticPrecision (Excess)
open private distinct from DecimalArithmetic
open feelite.Feelite
open RestatementView (stored IsNarrow WideReads ValidSlots)
open feelite.number (WideSlots)

def DigitCondition (d e : ℕ) : DivisionKind → Prop
  | .Exact => d = 0 ∨ 10 ^ e ≤ 2 ^ (77 - d)
  | .Floor | .Ceil => d + e ≤ 76
  | .HalfEven s => d = 0 ∨ e = 0 ∨ d + e + s.val ≤ 76

private theorem only_zero {q : ℚ} (h : Fits 0 q) : q = 0 := by
  have small := magnitude_le h
  simpa using small

theorem fits {d e : ℕ} (digits : d ≤ 76) {kind : DivisionKind} (valid : KindValid kind)
    (space : DigitCondition d e kind) {x y r : ℚ} (hx : Fits d x) (hy : Fits e y) (nz : y ≠ 0)
    (quotient : Quotient kind (x / y) r) : DecimalDivision.fitsQuotient kind (x / y) r := by
  cases kind with
  | Exact =>
    refine ⟨?_, trivial⟩
    obtain ⟨finite, rfl⟩ := quotient
    rcases space with eq | safe
    · rw [only_zero (q := x) (eq ▸ hx), zero_div]
      exact zero _
    · exact FinitePrecision.bounded digits safe hx hy nz finite
  | Floor | Ceil =>
    refine ⟨?_, trivial⟩
    have bound : |x / y| ≤ 10 ^ 76 - 1 := by
      simpa only [pow_zero, mul_one] using scaled_bound d e 0 space x y hx hy nz
    rw [quotient]
    first | exact (directed_fits _ bound).1 | exact (directed_fits _ bound).2
  | HalfEven s =>
    obtain ⟨n, near, rfl⟩ := quotient
    suffices bound : |x / y * 10 ^ s.val| ≤ 10 ^ 76 - 1 from
      ⟨rounded_fits (x / y) s.val n (le_trans valid (by decide : 38 ≤ 76)) bound near,
        Or.inr (rounded_bound (x / y) s.val n bound near)⟩
    rcases space with hd | he | enough
    · rw [only_zero (q := x) (hd ▸ hx), zero_div]
      norm_num
    · exact False.elim (nz (only_zero (q := y) (he ▸ hy)))
    · exact scaled_bound d e s.val enough x y hx hy nz

theorem bounded {d e : ℕ} (digits : d ≤ 76) {kind : DivisionKind} (valid : KindValid kind)
    (space : DigitCondition d e kind) {x y r : ℚ} (hx : Fits d x) (hy : Fits e y) (nz : y ≠ 0)
    (quotient : Quotient kind (x / y) r) : Fits 76 r :=
  (fits digits valid space hx hy nz quotient).1

private theorem decimal_mod_three (n : ℕ) : (10 : ℤ) ^ n % 3 = 1 := by
  induction n with
  | zero => decide
  | succ n ih => rw [pow_succ]; omega

private theorem round_third (t : ℕ) (ht : 1 ≤ t) (limit : t ≤ 76) :
    ∃ k : ℤ, 3 * k = 10 ^ 77 - 2 * 10 ^ t + 1 ∧
      10 ^ 76 ≤ k ∧ k < 10 ^ 77 ∧ ¬ (10 : ℤ) ∣ k := by
  let k : ℤ := (10 ^ 77 - 2 * 10 ^ t + 1) / 3
  have corr : 3 * k = 10 ^ 77 - 2 * 10 ^ t + 1 := by
    have mod := decimal_mod_three t
    unfold k
    omega
  have low : 10 ≤ (10 : ℤ) ^ t := le_self_pow₀ (by decide) (by omega)
  have top : (10 : ℤ) ^ t ≤ 10 ^ 76 := pow_le_pow_right₀ (by decide) limit
  have div : (10 : ℤ) ∣ 10 ^ t := dvd_pow_self _ (by omega)
  exact ⟨k, corr, by omega, by omega, by omega⟩

private theorem third_near {t : ℕ} {k : ℤ} (round : 3 * k = 10 ^ 77 - 2 * 10 ^ t + 1) :
    |((10 : ℚ) ^ 77 - 2 * 10 ^ t) / 3 - k| < 1 / 2 := by
  have third : 3 * (k : ℚ) = 10 ^ 77 - 2 * 10 ^ t + 1 := by
    simpa only [Int.cast_mul, Int.cast_ofNat, Int.cast_add, Int.cast_sub, Int.cast_pow,
      Int.cast_one] using congrArg (Int.cast : ℤ → ℚ) round
  rw [show (10 : ℚ) ^ 77 - 2 * 10 ^ t = 3 * k - 1 from (eq_sub_of_add_eq third.symm),
    show (3 * (k : ℚ) - 1) / 3 - k = -(1 / 3 : ℚ) by ring]
  norm_num

private theorem shift_third {d e s : ℕ} (size : d + (e + s) = 77) :
    ((10 : ℚ) ^ d - 2) / (3 * 10 ^ (-(e : ℤ))) * 10 ^ s =
      ((10 : ℚ) ^ 77 - 2 * 10 ^ (e + s)) / 3 := by
  rw [show (10 : ℚ) ^ 77 = 10 ^ d * 10 ^ (e + s) by rw [← pow_add, size],
    zpow_neg, zpow_natCast, pow_add]
  field_simp

theorem rounded_pair {d e : ℕ} (hd : 1 ≤ d) (he : 1 ≤ e) (s : U8) (size : d + e + s.val = 77) :
    let x := (10 : ℚ) ^ d - 2
    let y := 3 * (10 : ℚ) ^ (-(e : ℤ))
    Fits d x ∧ Fits e y ∧ y ≠ 0 ∧ ∃ r, Quotient (.HalfEven s) (x / y) r ∧ Excess s.val r := by
  intro x y
  let t := e + s.val
  have sum : d + t = 77 := by unfold t; omega
  have big : 10 ≤ (10 : ℤ) ^ d := le_self_pow₀ (by decide) (by omega)
  have small : ((10 : ℤ) ^ d - 2).natAbs < 10 ^ d := by
    have cast : ((10 ^ d : ℕ) : ℤ) = (10 : ℤ) ^ d := by norm_cast
    omega
  obtain ⟨k, round, lower, upper, last⟩ := round_third t (by unfold t; omega) (by omega)
  refine ⟨⟨10 ^ d - 2, 0, small, Nat.zero_le _, by simp [x]⟩,
    ⟨3, e, ?_, le_rfl, by simp [y]⟩, by unfold y; positivity,
    (k : ℚ) / 10 ^ s.val, ⟨k, Or.inl ?_, rfl⟩, k, lower, upper, last, ?_⟩
  · exact lt_of_lt_of_le (by decide : (3 : ℤ).natAbs < 10 ^ 1) (Nat.pow_le_pow_right (by decide) he)
  · unfold x y
    rw [shift_third sum]
    exact third_near round
  · rw [zpow_neg, zpow_natCast, div_eq_mul_inv]

theorem directed_pair {d e : ℕ} (left : d ≤ 76) (right : e ≤ 76) (wide : 76 < d + e) :
    let x := (10 : ℚ) ^ (d - 1)
    let y := (10 : ℚ) ^ (-((77 - d : ℕ) : ℤ))
    Fits d x ∧ Fits e y ∧ y ≠ 0 ∧ Quotient .Floor (x / y) (10 ^ 76) ∧
      Quotient .Ceil (x / y) (10 ^ 76) := by
  intro x y
  have eq : x / y = (10 : ℚ) ^ 76 := by
    unfold x y
    rw [zpow_neg, zpow_natCast, div_inv_eq_mul, ← pow_add,
      show d - 1 + (77 - d) = 76 by omega]
  refine ⟨⟨10 ^ (d - 1), 0, ?_, Nat.zero_le _, by simp [x]⟩,
    ⟨1, 77 - d, ?_, by omega, by simp [y]⟩, by unfold y; positivity, ?_, ?_⟩
  · rw [Int.natAbs_pow]
    exact Nat.pow_lt_pow_right (by decide : 1 < 10) (by omega)
  · exact lt_of_lt_of_le (by decide : (1 : ℤ).natAbs < 10 ^ 1)
      (Nat.pow_le_pow_right (by decide) (by omega))
  · rw [eq]; norm_num [BoundarySpec.Quotient]
  · rw [eq]; norm_num [BoundarySpec.Quotient]

theorem counterexample {d e : ℕ} (left : d ≤ 76) (right : e ≤ 76) {kind : DivisionKind}
    (valid : KindValid kind) (tooWide : ¬ DigitCondition d e kind) :
    ∃ x y r, Fits d x ∧ Fits e y ∧ y ≠ 0 ∧ Quotient kind (x / y) r ∧ Storable r ∧ ¬ Fits 76 r := by
  cases kind with
  | Exact =>
    obtain ⟨nonzero, large⟩ := not_or.mp tooWide
    obtain ⟨hx, hy, nz, eq, finite, store, bad⟩ :=
      FinitePrecision.power_of_two (by omega : 1 ≤ d) left (lt_of_not_ge large)
    exact ⟨_, _, _, hx, hy, nz, ⟨eq ▸ finite, eq.symm⟩, store, bad⟩
  | Floor | Ceil =>
    obtain ⟨hx, hy, nz, floor, ceil⟩ := directed_pair left right (lt_of_not_ge tooWide)
    have machine : Storable ((10 : ℚ) ^ 76) := ⟨1, 76, by decide, by decide, by decide, by norm_num⟩
    refine ⟨_, _, _, hx, hy, nz, ?_, machine, outside.1⟩
    first | exact floor | exact ceil
  | HalfEven s =>
    change s.val ≤ 38 at valid
    change ¬ (d = 0 ∨ e = 0 ∨ d + e + s.val ≤ 76) at tooWide
    let a := min d (76 - s.val)
    let b := 77 - (a + s.val)
    have pos : 1 ≤ a := by unfold a; omega
    have size : a + b + s.val = 77 := by unfold b a; omega
    obtain ⟨hx, hy, nz, r, qr, extra⟩ := rounded_pair pos (show 1 ≤ b by unfold b a; omega) s size
    obtain ⟨store, bad⟩ := extra.storage (by omega)
    exact ⟨_, _, r, hx.widen (min_le_left _ _), hy.widen (by unfold b a; omega), nz, qr, store, bad⟩

theorem all_iff {d e : ℕ} (left : d ≤ 76) (right : e ≤ 76) {kind : DivisionKind}
    (valid : KindValid kind) :
    (∀ x y r, Fits d x → Fits e y → y ≠ 0 → Quotient kind (x / y) r → Fits 76 r) ↔
      DigitCondition d e kind := by
  refine ⟨?_, fun safe _ _ _ hx hy nz qr => bounded left valid safe hx hy nz qr⟩
  intro holds
  by_contra tooWide
  obtain ⟨x, y, r, hx, hy, nz, qr, _, bad⟩ := counterexample left right valid tooWide
  exact bad (holds x y r hx hy nz qr)

private theorem narrow_counterexample {d e : ℕ} (left : d ≤ 76) (right : e ≤ 76)
    {kind : DivisionKind} (valid : KindValid kind) (tooWide : ¬ DigitCondition d e kind) :
    ∃ a b : Number, ∃ r : ℚ, IsNarrow a ∧ IsNarrow b ∧ Classified (stored a) ∧ Classified (stored b) ∧
      Fits d (value (stored a)) ∧ Fits e (value (stored b)) ∧ value (stored b) ≠ 0 ∧
      Quotient kind (value (stored a) / value (stored b)) r ∧ Storable r ∧ ¬ Fits 76 r := by
  cases kind with
  | Exact =>
    obtain ⟨nonzero, large⟩ := not_or.mp tooWide
    let k := 77 - d
    obtain ⟨hx, hy, nz, eq, finite, store, bad⟩ :=
      FinitePrecision.power_of_two (by omega : 1 ≤ d) left (lt_of_not_ge large)
    obtain ⟨a, ha, na⟩ := ArithmeticPrecision.narrow_at 1#u64 (-(d : ℤ)) (by omega) false
    let m := (2 : ℕ) ^ k
    have bounded : m < 2 ^ 128 := by
      exact Nat.pow_lt_pow_right (by decide) (by dsimp [k]; omega)
    let lo := U64.ofNatCore (m % 2 ^ 64) (Nat.mod_lt _ (by decide))
    let hi := U64.ofNatCore (m / 2 ^ 64) ((Nat.div_lt_iff_lt_mul (by decide)).mpr bounded)
    obtain ⟨b, hb, nb⟩ := ArithmeticPrecision.narrow_words_at lo hi 0 (by decide) false
    have ax : value (stored a) = (10 : ℚ) ^ (-(d : ℤ)) := by simpa using ha.1
    have by' : value (stored b) = (2 : ℚ) ^ k := by
      have sum : lo.val + 2 ^ 64 * hi.val = m := by
        rw [show lo.val = m % 2 ^ 64 from U64.ofNatCore_val_eq _,
          show hi.val = m / 2 ^ 64 from U64.ofNatCore_val_eq _]
        exact Nat.mod_add_div _ _
      have observed := hb.1
      simp only [Bool.false_eq_true, ite_false, zpow_zero, mul_one] at observed
      have castSum : (lo.val : ℚ) + (2 : ℚ) ^ 64 * (hi.val : ℚ) = (2 : ℚ) ^ k := by
        exact_mod_cast (show lo.val + 2 ^ 64 * hi.val = 2 ^ k from sum)
      exact observed.trans castSum
    refine ⟨a, b, _, na, nb, ha.2, hb.2, ax.symm ▸ hx, by'.symm ▸ hy, by'.symm ▸ nz, ?_, store, bad⟩
    rw [ax, by']
    exact ⟨eq ▸ finite, eq.symm⟩
  | Floor | Ceil =>
    let k := d - 1
    let t := 77 - d
    obtain ⟨hx, hy, nz, floor, ceil⟩ := directed_pair left right (lt_of_not_ge tooWide)
    obtain ⟨a, ha, na⟩ := ArithmeticPrecision.narrow_at 1#u64 k (by dsimp [k]; omega) false
    obtain ⟨b, hb, nb⟩ := ArithmeticPrecision.narrow_at 1#u64 (-(t : ℤ)) (by dsimp [t]; omega) false
    have ax : value (stored a) = (10 : ℚ) ^ k := by simpa using ha.1
    have by' : value (stored b) = (10 : ℚ) ^ (-(t : ℤ)) := by simpa using hb.1
    refine ⟨a, b, 10 ^ 76, na, nb, ha.2, hb.2, ax.symm ▸ hx, by'.symm ▸ hy, by'.symm ▸ nz,
      ?_, ⟨1, 76, by decide, by decide, by decide, by norm_num⟩, outside.1⟩
    rw [ax, by']
    first | exact floor | exact ceil
  | HalfEven s =>
    change s.val ≤ 38 at valid
    change ¬ (d = 0 ∨ e = 0 ∨ d + e + s.val ≤ 76) at tooWide
    let k := min d (76 - s.val) - 1
    let t := 76 - (k + s.val)
    have kt : k + (t + s.val) = 76 := by dsimp [t, k]; omega
    have te : t ≤ e := by dsimp [t, k]; omega
    have tp : 1 ≤ t := by dsimp [t, k]; omega
    have kd : k + 1 ≤ d := by dsimp [k]; omega
    obtain ⟨a, ha, na⟩ := ArithmeticPrecision.narrow_at 4#u64 k (by dsimp [k]; omega) false
    obtain ⟨b, hb, nb⟩ := ArithmeticPrecision.narrow_at 3#u64 (-(t : ℤ)) (by dsimp [t]; omega) false
    have ax : value (stored a) = 4 * (10 : ℚ) ^ k := by simpa using ha.1
    have by' : value (stored b) = 3 * (10 : ℚ) ^ (-(t : ℤ)) := by simpa using hb.1
    have hx : Fits d (value (stored a)) := by
      rw [ax]
      refine ⟨4 * 10 ^ k, 0, ?_, by omega, by simp⟩
      rw [Int.natAbs_mul, Int.natAbs_pow]
      change 4 * 10 ^ k < 10 ^ d
      refine lt_of_lt_of_le ?_ (Nat.pow_le_pow_right (by decide) kd)
      rw [pow_succ, mul_comm 4]
      exact Nat.mul_lt_mul_of_pos_left (by decide) (by positivity)
    have hy : Fits e (value (stored b)) := by
      rw [by']
      exact ⟨3, t, lt_of_lt_of_le (by decide : (3 : ℤ).natAbs < 10 ^ 1)
        (Nat.pow_le_pow_right (by decide) (by omega)), te, by simp⟩
    let n : ℤ := (4 * 10 ^ 76 - 1) / 3
    let r : ℚ := (n : ℚ) / 10 ^ s.val
    have scaled : value (stored a) / value (stored b) * 10 ^ s.val = (4 * (10 : ℚ) ^ 76) / 3 := by
      rw [ax, by', zpow_neg, zpow_natCast, ← kt, pow_add, pow_add]
      field_simp
    have rounded : Quotient (.HalfEven s) (value (stored a) / value (stored b)) r := by
      refine ⟨n, Or.inl ?_, rfl⟩
      rw [scaled]
      norm_num [n]
    have extra : Excess s.val r :=
      ⟨n, by decide, by decide, by decide, by simp [r, zpow_neg, zpow_natCast, div_eq_mul_inv]⟩
    have ⟨machine, bad⟩ := extra.storage (by omega)
    refine ⟨a, b, r, na, nb, ha.2, hb.2, hx, hy, ?_, rounded, machine, bad⟩
    rw [by']
    positivity

theorem returns :
  ∀ (_contract : feelite.Feelite.DivisionCorePremises.Contracts)
    (_option : BoundaryCallerPremises.OkOrElsePremise BoundaryCallerPremises.extractedOkOrElse)
    (_storage : PublicClassificationPremises.StorageContracts PublicClassificationPremises.Contracts True)
    (d e : ℕ) (_digits : d ≤ 76) (kind : DivisionKind) (_valid : KindValid kind)
    (_safe : DigitCondition d e kind) (slots : WideSlots) (span : Span) (label : Str) (a b : Number)
    (_left : Fits d (value (stored a))) (_right : Fits e (value (stored b))) (_nz : value (stored b) ≠ 0)
    (_finite : kind = .Exact → Terminating (value (stored a) / value (stored b))),
    ∃ r : ℚ, Quotient kind (value (stored a) / value (stored b)) r ∧ Fits 76 r ∧
      ((IsNarrow a ∧ IsNarrow b ∨ WideReads) → BoundaryFinalStatementTypes.OperandSearch → ValidSlots slots → divisionSuccess slots (divisionRun slots span label a b kind) a b kind r) := by
  intro contract option storage d e digits kind valid safe slots span label a b left right nz finite
  obtain ⟨r, qr⟩ := quotient_exists kind (value (stored a) / value (stored b)) finite
  have fit := fits digits valid safe left right nz qr
  exact ⟨r, qr, fit.1, fun read search =>
    ((division contract search slots span label a b kind valid read).2.2 r nz qr option storage).1 fit⟩

theorem overflow :
  ∀ (_contract : feelite.Feelite.DivisionCorePremises.Contracts) (_search : BoundaryFinalStatementTypes.OperandSearch)
    (_option : BoundaryCallerPremises.OkOrElsePremise BoundaryCallerPremises.extractedOkOrElse)
    (_storage : PublicClassificationPremises.StorageContracts PublicClassificationPremises.Contracts False)
    (d e : ℕ) (_left : d ≤ 76) (_right : e ≤ 76) (kind : DivisionKind) (_valid : KindValid kind)
    (_tooWide : ¬ DigitCondition d e kind) (slots : WideSlots) (span : Span) (label : Str),
    ∃ (a b : Number) (r : ℚ), Classified (stored a) ∧ Classified (stored b) ∧ Fits d (value (stored a)) ∧ Fits e (value (stored b)) ∧
      value (stored b) ≠ 0 ∧ Quotient kind (value (stored a) / value (stored b)) r ∧
      let run := divisionRun slots span label a b kind
      ¬ Fits 76 r ∧ Storable r ∧ run = (do let out ← failed (feelite.eval.numeric.range_overflow span label); pure (out, slots)) := by
  intro contract search option storage d e left right kind valid tooWide slots span label
  obtain ⟨a, b, r, na, nb, ca, cb, ha, hb, nz, qr, machine, bad⟩ :=
    narrow_counterexample left right valid tooWide
  exact ⟨a, b, r, ca, cb, ha, hb, nz, qr, bad, machine,
    division_rejected contract search option storage slots span label a b kind r valid (Or.inl ⟨na, nb⟩) nz qr bad⟩

theorem calls_iff :
  feelite.Feelite.DivisionCorePremises.Contracts → BoundaryFinalStatementTypes.OperandSearch →
  ∀ (d e : ℕ), d ≤ 76 → e ≤ 76 →
  ∀ slots span label kind, KindValid kind →
    (BoundaryCallerPremises.OkOrElsePremise BoundaryCallerPremises.extractedOkOrElse →
      PublicClassificationPremises.StorageContracts PublicClassificationPremises.Contracts True →
      ((∀ a b : Number, Fits d (value (stored a)) → Fits e (value (stored b)) →
          let y := value (stored b)
          let run := divisionRun slots span label a b kind
          (y = 0 → (∃ outcome, ZeroDivisor outcome span label ∧ run = (do let out ← outcome; pure (out, slots)))) ∧
          (y ≠ 0 → kind = .Exact → ¬ Terminating (value (stored a) / y) →
            (∃ outcome, NoFiniteQuotient outcome span label ∧ run = (do let out ← outcome; pure (out, slots)))) ∧
          (∀ r, y ≠ 0 → Quotient kind (value (stored a) / y) r →
            ∃ n next, run = .ok (.Ok n, next) ∧ Holds (stored n) r)) → DigitCondition d e kind)) ∧
    (DigitCondition d e kind →
      ∀ a b : Number, Fits d (value (stored a)) → Fits e (value (stored b)) →
        let y := value (stored b)
        let run := divisionRun slots span label a b kind
        (IsNarrow a ∧ IsNarrow b ∨ WideReads) →
        (y = 0 → (∃ outcome, ZeroDivisor outcome span label ∧ run = (do let out ← outcome; pure (out, slots)))) ∧
        (y ≠ 0 → kind = .Exact → ¬ Terminating (value (stored a) / y) →
          (∃ outcome, NoFiniteQuotient outcome span label ∧ run = (do let out ← outcome; pure (out, slots)))) ∧
        (∀ r, y ≠ 0 → Quotient kind (value (stored a) / y) r →
          BoundaryCallerPremises.OkOrElsePremise BoundaryCallerPremises.extractedOkOrElse →
          PublicClassificationPremises.StorageContracts PublicClassificationPremises.Contracts True →
          ValidSlots slots → divisionSuccess slots run a b kind r)) := by
  intro contract search d e left right slots span label kind valid
  constructor
  · intro option storage all
    by_contra tooWide
    obtain ⟨a, b, r, _, _, hx, hy, nz, qr, _, _, failure⟩ :=
      overflow contract search option
        ⟨storage.classification, False.elim, storage.branch, storage.fromResidual⟩
        d e left right kind valid tooWide slots span label
    obtain ⟨n, next, call, _⟩ := (all a b hx hy).2.2 r nz qr
    have rejected : divisionRun slots span label a b kind =
        failedWithSlots slots (feelite.eval.numeric.range_overflow span label) := by
      simpa only [failed, failedWithSlots, bind_tc_eq, pure_tc_eq, Std.bind_assoc, Std.bind_ok] using failure
    exact distinct slots n next _ (call.symm.trans rejected)
  · intro space a b hx hy
    dsimp only
    intro read
    obtain ⟨zero, infinite, ok⟩ := division contract search slots span label a b kind valid read
    exact ⟨zero, infinite, fun r nz qr option storage =>
      (ok r nz qr option storage).1 (fits left valid space hx hy nz qr)⟩

end Feelite.DivisionPrecision

#print axioms Feelite.DecimalDivision.scaled_bound
#print axioms Feelite.DecimalDivision.directed_fits
#print axioms Feelite.DivisionPrecision.quotient_exists
#print axioms Feelite.DivisionPrecision.bounded
#print axioms Feelite.DivisionPrecision.rounded_pair
#print axioms Feelite.DivisionPrecision.directed_pair
#print axioms Feelite.DivisionPrecision.counterexample
#print axioms Feelite.DivisionPrecision.all_iff
#print axioms Feelite.DivisionPrecision.returns
#print axioms Feelite.DivisionPrecision.overflow
#print axioms Feelite.DivisionPrecision.calls_iff
