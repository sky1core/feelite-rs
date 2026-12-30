import ArithmeticPrecision
import DecimalQuantize

namespace Feelite.QuantizePrecision

open Aeneas Aeneas.Std
open BoundarySpec DecimalStorage
open feelite.Feelite
open DecimalQuantize (roundSuccess)
open private aligned from DecimalQuantize
open RestatementView (WideReads ValidSlots IsNarrow stored toFixed)
open feelite.number (WideSlots)
open private kernel_rounds required_rounds rejected_round from DecimalQuantize

def DigitCondition (d : ℕ) (t : ℤ) : RoundingMode → Prop
  | .TowardZero => True
  | .HalfUp | .HalfDown | .HalfEven => d < 76 ∨ t ≤ 0 ∨ 76 < t
  | .Ceil | .Floor | .AwayFromZero => d = 0 ∨ t ≤ 0 ∨ (d < 76 ∧ t < 76)

private theorem gap {q l u : ℚ} (pos : 0 < q) (hl : OnGrid q l) (hu : OnGrid q u)
    (lt : l < u) : l + q ≤ u := by
  obtain ⟨i, rfl⟩ := hl
  obtain ⟨j, rfl⟩ := hu
  have hij : i < j := by exact_mod_cast (mul_lt_mul_iff_left₀ pos).mp lt
  have step : (i : ℚ) + 1 ≤ j := by exact_mod_cast Int.add_one_le_iff.mpr hij
  simpa only [add_mul, one_mul] using mul_le_mul_of_nonneg_right step pos.le

private theorem unique_near {q x y : ℚ} (pos : 0 < q) (grid : OnGrid q y)
    (close : 2 * |x - y| < q) : Nearest q x y ∧ ∀ r, Nearest q x r → r = y := by
  have same : ∀ g, OnGrid q g → |x - g| ≤ |x - y| → g = y := by
    intro g hg le
    have a := le_abs_self (x - g)
    have b := neg_le_abs (x - g)
    have c := le_abs_self (x - y)
    have d := neg_le_abs (x - y)
    rcases lt_trichotomy g y with lt | eq | gt
    · linarith [gap pos hg grid lt]
    · exact eq
    · linarith [gap pos grid hg gt]
  refine ⟨⟨grid, fun g hg => ?_⟩, fun r hr => same r hr.1 (hr.2 y grid)⟩
  by_contra! lt
  exact lt.ne (by rw [same g hg lt.le])

private theorem nearest_zero {d : ℕ} {x r : ℚ} {t : ℤ} (hx : Fits d x)
    (ht : (d : ℤ) < t) (h : Nearest (10 ^ t) x r) : Fits 76 r := by
  have small : 2 * |x - 0| < (10 : ℚ) ^ t := by
    rw [sub_zero]
    calc
      _ < (10 : ℚ) ^ (d + 1) := by rw [pow_succ]; linarith [magnitude_lt hx, abs_nonneg x]
      _ ≤ (10 : ℚ) ^ t := by
        rw [← zpow_natCast]
        exact zpow_le_zpow_right₀ (by norm_num) (by omega)
  rw [(unique_near (by positivity) ⟨0, by simp⟩ small).2 r h]
  exact zero _

theorem bounded {d : ℕ} {t : ℤ} {mode : RoundingMode} {x r : ℚ} (digits : d ≤ 76)
    (cond : DigitCondition d t mode) (hx : Fits d x) (h : RoundsTo mode (10 ^ t) x r) :
    Fits 76 r := by
  have input := hx.widen digits
  by_cases z : d = 0
  · subst d
    have eq : x = 0 := abs_nonpos_iff.mp (by simpa using magnitude_le hx)
    rw [DecimalQuantize.no_change h ⟨0, by simp [eq]⟩]
    exact input
  by_cases nonpos : t ≤ 0
  · exact DecimalQuantize.nonpositive h input nonpos
  by_cases small : d < 76 ∧ t < 76
  · exact DecimalQuantize.small_input (by omega) h hx small.2
  cases mode with
  | TowardZero =>
    have le : |r| ≤ |x| := abs_le.mpr
      ⟨(le_min (neg_nonpos.mpr (abs_nonneg _)) (neg_abs_le _)).trans h.2.1.1,
        h.2.1.2.trans (max_le (abs_nonneg _) (le_abs_self _))⟩
    exact (DecimalQuantize.storage_iff h input).mpr (le.trans_lt (magnitude_lt input))
  | HalfUp | HalfDown | HalfEven =>
    simp only [DigitCondition] at cond
    exact nearest_zero hx (by omega) h.1
  | Floor | Ceil | AwayFromZero =>
    simp only [DigitCondition] at cond
    omega

def Counterexample (d : ℕ) (t : ℤ) (mode : RoundingMode) : Prop :=
  ∃ x y : ℚ, Fits d x ∧ (∀ r, RoundsTo mode (10 ^ t) x r ↔ r = y) ∧ ¬ Fits 76 y

private theorem neg_grid {q g : ℚ} (h : OnGrid q g) : OnGrid q (-g) := by
  obtain ⟨i, rfl⟩ := h
  exact ⟨-i, by rw [Int.cast_neg, neg_mul]⟩

private theorem directed {d : ℕ} {t : ℤ} {p g : ℚ}
    (hp : Fits d p) (pos : 0 < p) (lt : p < g) (hu : g < p + 10 ^ t)
    (grid : OnGrid (10 ^ t) g) (big : 10 ^ 76 ≤ g) :
    Counterexample d t .Floor ∧ Counterexample d t .Ceil ∧
      Counterexample d t .AwayFromZero := by
  have best : ∀ r, OnGrid (10 ^ t) r → p ≤ r → g ≤ r := by
    intro r hr le
    by_contra! bad
    exact hu.not_ge ((add_le_add_left le _).trans (gap (by positivity) hr grid bad))
  have upper : ∀ r, RoundsTo .Ceil (10 ^ t) p r ↔ r = g := by
    intro r
    constructor
    · intro h
      exact le_antisymm (h.2.2 _ grid lt.le) (best r h.1 h.2.1)
    · rintro rfl
      exact ⟨grid, lt.le, best⟩
  have lower : ∀ r, RoundsTo .Floor (10 ^ t) (-p) r ↔ r = -g := by
    have least : ∀ r, OnGrid (10 ^ t) r → r ≤ -p → r ≤ -g := by
      intro r hr le
      linarith [best (-r) (neg_grid hr) (by linarith)]
    intro r
    constructor
    · intro h
      exact le_antisymm (least r h.1 h.2.1) (h.2.2 _ (neg_grid grid) (neg_le_neg lt.le))
    · rintro rfl
      exact ⟨neg_grid grid, neg_le_neg lt.le, least⟩
  have nonneg := (pos.trans lt).le
  have side : ∀ r, Between 0 p r → p ≤ r :=
    fun _ h => (le_max_iff.mp h.2).resolve_left pos.not_ge
  have between : Between 0 p g :=
    ⟨(min_le_left _ _).trans pos.le, lt.le.trans (le_max_right _ _)⟩
  have away : ∀ r, RoundsTo .AwayFromZero (10 ^ t) p r ↔ r = g := by
    intro r
    constructor
    · intro h
      have le := side r h.2.1
      have bound := h.2.2 _ grid between
      rw [abs_of_nonneg (pos.le.trans le), abs_of_nonneg nonneg] at bound
      exact le_antisymm bound (best r h.1 le)
    · rintro rfl
      refine ⟨grid, between, fun u gu bu => ?_⟩
      rw [abs_of_nonneg nonneg]
      exact (best u gu (side u bu)).trans (le_abs_self _)
  have overflow : ¬ Fits 76 g :=
    fun fit => (big.trans (le_abs_self _)).not_gt (magnitude_lt fit)
  exact ⟨⟨-p, -g, neg hp, lower, fun fit => overflow (by simpa using neg fit)⟩,
    ⟨p, g, hp, upper, overflow⟩, ⟨p, g, hp, away, overflow⟩⟩

private theorem aligned_limit {t : ℤ} (hi : t ≤ 76) : OnGrid (10 ^ t) ((10 : ℚ) ^ 76) := by
  simpa using (aligned (e := 76) hi 1)

private theorem step {t : ℤ} (lo : 0 < t) : 10 ≤ (10 : ℚ) ^ t := by
  simpa using (zpow_le_zpow_right₀ (show (1 : ℚ) ≤ 10 by norm_num)
    (show (1 : ℤ) ≤ t by omega))

private theorem directed_bad {d : ℕ} {t : ℤ} (digits : d ≤ 76) (nz : d ≠ 0) (lo : 0 < t)
    (bad : ¬ (d < 76 ∧ t < 76)) :
    Counterexample d t .Floor ∧ Counterexample d t .Ceil ∧
      Counterexample d t .AwayFromZero := by
  rcases lt_or_ge t 76 with small | coarse
  · have eq : d = 76 := by omega
    subst d
    exact directed (nines (d := 76) le_rfl).1 (by norm_num) (by norm_num)
      (by linarith [step lo]) (aligned_limit small.le) le_rfl
  · have one : Fits d 1 := Fits.widen (d := 1) ⟨1, 0, by decide, by decide, by norm_num⟩ (by omega)
    have large : (10 : ℚ) ^ 76 ≤ (10 : ℚ) ^ t := by
      simpa using zpow_le_zpow_right₀ (show (1 : ℚ) ≤ 10 by norm_num) coarse
    exact directed one (by norm_num) (by linarith [step lo]) (by linarith) ⟨1, by simp⟩ large

private theorem nearest_bad {t : ℤ} (lo : 0 < t) (hi : t ≤ 76) :
    Counterexample 76 t .HalfUp ∧ Counterexample 76 t .HalfDown ∧
      Counterexample 76 t .HalfEven := by
  have close : 2 * |((10 : ℚ) ^ 76 - 1) - 10 ^ 76| < 10 ^ t := by
    rw [sub_right_comm, sub_self]
    exact lt_of_lt_of_le (by norm_num) (step lo)
  obtain ⟨near, same⟩ := unique_near (by positivity) (aligned_limit hi) close
  have overflow : ¬ Fits 76 ((10 : ℚ) ^ 76) := by
    intro fit
    exact (le_abs_self _).not_gt (magnitude_lt fit)
  have hp := (nines (d := 76) le_rfl).1
  refine ⟨⟨_, _, hp, ?_, overflow⟩, ⟨_, _, hp, ?_, overflow⟩, ⟨_, _, hp, ?_, overflow⟩⟩
  all_goals
    intro r
    constructor
    · exact fun h => same _ h.1
    · rintro rfl
      exact ⟨near, fun g h ne => (ne (same g h)).elim⟩

theorem outside {d : ℕ} {t : ℤ} {mode : RoundingMode} (digits : d ≤ 76)
    (bad : ¬ DigitCondition d t mode) : Counterexample d t mode := by
  cases mode with
  | TowardZero => exact (bad trivial).elim
  | HalfUp | HalfDown | HalfEven =>
    simp only [DigitCondition] at bad
    have eq : d = 76 := by omega
    subst d
    obtain ⟨a, b, c⟩ := nearest_bad (t := t) (by omega) (by omega)
    assumption
  | Floor | Ceil | AwayFromZero =>
    simp only [DigitCondition] at bad
    obtain ⟨a, b, c⟩ := directed_bad (t := t) digits (by omega) (by omega) (by omega)
    assumption

theorem all_iff (d : ℕ) (t : ℤ) (mode : RoundingMode) (digits : d ≤ 76) :
    (∀ x r, Fits d x → RoundsTo mode (10 ^ t) x r → Fits 76 r) ↔
      DigitCondition d t mode := by
  refine ⟨fun all => ?_, fun cond _ _ => bounded digits cond⟩
  by_contra bad
  obtain ⟨x, y, fit, same, overflow⟩ := outside digits bad
  exact overflow (all x y fit ((same y).mpr rfl))

theorem overflow :
  ∀ (_quantize : feelite.Feelite.DecimalQuantizationPremises.Contracts)
    (_domain : PublicClassificationPremises.Contracts)
    (_option : BoundaryCallerPremises.OkOrElsePremise BoundaryCallerPremises.extractedOkOrElse)
    (_storage : PublicClassificationPremises.StorageContracts PublicClassificationPremises.Contracts False) (_read : WideReads) (slots : WideSlots) (span : Span) (label : Str) (d : ℕ) (_digits : d ≤ 76)
    (mode : RoundingMode) (target : I64) (_lo : -6176 ≤ target.val) (_hi : target.val ≤ 6111)
    (_bad : ¬ DigitCondition d target.val mode),
    ∃ (a : Number) (q : ℚ), Classified (stored a) ∧ Fits d (value (stored a)) ∧
      feelite.eval.builtin_scalar.round slots span label mode a target =
        (do let out ← failed (feelite.eval.numeric.range_overflow span label); pure (out, slots)) ∧
      RoundsTo mode (10 ^ target.val) (value (stored a)) q ∧ ¬ Fits 76 q := by
  intro quantize domain option storage read slots span label d digits mode target lo hi bad
  obtain ⟨x, y, fit, same, outside⟩ := QuantizePrecision.outside digits bad
  obtain ⟨a, eq, classified⟩ := ArithmeticPrecision.represent (fun _ => domain) (fit.widen digits)
  subst x
  obtain ⟨raw, _, valueEq, run⟩ := kernel_rounds quantize slots span label mode a target (Or.inr read)
  have rounded := required_rounds a target mode
  have badRaw : ¬ Fits 76 (PublicClassificationSpec.valueOf (toFixed raw)) := by rwa [valueEq, (same _).mp rounded]
  exact ⟨a, _, classified, fit, rejected_round option storage slots span label mode a target raw run badRaw,
    rounded, fun h => badRaw (valueEq.symm ▸ h)⟩

theorem calls_iff :
  feelite.Feelite.DecimalQuantizationPremises.Contracts →
  BoundaryCallerPremises.OkOrElsePremise BoundaryCallerPremises.extractedOkOrElse →
  PublicClassificationPremises.StorageContracts PublicClassificationPremises.Contracts True →
  ∀ (d : ℕ), d ≤ 76 →
  ∀ slots span label mode (target : I64), -6176 ≤ target.val → target.val ≤ 6111 →
    ((∀ a : Number, Classified (stored a) → Fits d (value (stored a)) →
        ∃ n next, feelite.eval.builtin_scalar.round slots span label mode a target = .ok (.Ok n, next) ∧
          Classified (stored n) ∧ RoundsTo mode (10 ^ target.val) (value (stored a)) (value (stored n)) ∧
          Fits 76 (value (stored n))) → DigitCondition d target.val mode) ∧
    (DigitCondition d target.val mode →
      ∀ a : Number, Classified (stored a) → Fits d (value (stored a)) →
        ∃ q, RoundsTo mode (10 ^ target.val) (value (stored a)) q ∧ Fits 76 q ∧
          ((IsNarrow a ∨ WideReads) → ValidSlots slots → roundSuccess slots span label mode a target q)) := by
  intro quantize option storage d digits slots span label mode target lo hi
  constructor
  · intro all
    by_contra bad
    obtain ⟨x, y, fit, same, outside⟩ := QuantizePrecision.outside digits bad
    obtain ⟨a, eq, classified⟩ := ArithmeticPrecision.represent (fun _ => storage.classification) (fit.widen digits)
    subst x
    obtain ⟨n, _, _, _, rounds, fits⟩ := all a classified fit
    exact outside ((same _).mp rounds ▸ fits)
  · intro cond a _ fit
    obtain ⟨q, rounded, yes, _⟩ := DecimalQuantize.round quantize option
      storage slots span label mode a target lo hi (fit.widen digits)
    have ok := bounded digits cond fit rounded
    exact ⟨q, rounded, ok, yes ok⟩

end Feelite.QuantizePrecision

#print axioms Feelite.DecimalQuantize.small_input
#print axioms Feelite.QuantizePrecision.bounded
#print axioms Feelite.QuantizePrecision.outside
#print axioms Feelite.QuantizePrecision.all_iff
#print axioms Feelite.QuantizePrecision.overflow
#print axioms Feelite.QuantizePrecision.calls_iff
