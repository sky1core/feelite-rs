import VarianceCaller

namespace Feelite.DeviationPrecision

open Aeneas Aeneas.Std Result
open DivisionSpec (FixedExactDecimal exactValue decimalValue)
open DivisionCorePremises (wordsValue)
open SampleVarianceMomentSpec (squares total variance)
open DecimalStorage (Fits)
open SquareRootScaleGridSpec (Within)
open VarianceWords (Combine)
open VarianceCalculate (Iteration each)
open VarianceCaller (Prepared)
open DecimalRootCaller (Classified)
open RootCall.eval.builtin_aggregate.variance (VarianceNumerator)
open RootCall.eval.builtin_aggregate (stddev)
open RootCall.feelite_decnum.wide.mean.limb_workspace (combine_ordered)
open RootCall.diagnostic (Span)
open SampleRatioScalingSpec (numerator denominator shift)
open feelite_decnum
open feelite.number (WideSlots NumberStorage)
open RestatementView (ValidSlots SelectsNarrow StoreValue StoreReturns StoreReturnsAt stored)

private theorem second {d : ℕ} {xs : List FixedExactDecimal}
    (valid : ∀ x ∈ xs, Fits d (exactValue x)) :
    squares xs ≤ (xs.length : ℚ) * (10 ^ d) ^ 2 := by
  induction xs with
  | nil => simp [squares]
  | cons x xs ih =>
    have lim := DecimalStorage.magnitude_lt (valid x List.mem_cons_self)
    have sq := pow_le_pow_left₀ (abs_nonneg _) lim.le 2
    rw [sq_abs] at sq
    have rest := ih fun y hy => valid y (List.mem_cons_of_mem _ hy)
    simp only [squares, List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add,
      Nat.cast_one, add_mul, one_mul] at rest ⊢
    rw [add_comm]
    exact add_le_add rest sq

theorem bounded {d : ℕ} {xs : List FixedExactDecimal} (two : 2 ≤ xs.length)
    (valid : ∀ x ∈ xs, Fits d (exactValue x)) :
    variance xs ≤ 2 * (10 ^ d) ^ 2 := by
  have pos : 0 < xs.length * (xs.length - 1) := by
    exact Nat.mul_pos (by omega) (by omega)
  have count : (xs.length : ℚ) ≤ 2 * ((xs.length - 1 : ℕ) : ℚ) := by
    exact_mod_cast (show xs.length ≤ 2 * (xs.length - 1) by omega)
  rw [variance, div_le_iff₀ (by exact_mod_cast pos), Nat.cast_mul]
  calc
    _ ≤ (xs.length : ℚ) * squares xs := sub_le_self _ (sq_nonneg _)
    _ ≤ (xs.length : ℚ) * (2 * ((xs.length - 1 : ℕ) : ℚ) * (10 ^ d) ^ 2) :=
      mul_le_mul_of_nonneg_left ((second valid).trans
        (mul_le_mul_of_nonneg_right count (by positivity))) (by positivity)
    _ = _ := by ring

theorem high {xs : List FixedExactDecimal} {a b d s : ℕ} (pos : 0 < b)
    (cap : variance xs ≤ 2 * (10 ^ d) ^ 2)
    (eq : (a : ℚ) / b * ((10 : ℚ) ^ (-(s : ℤ))) ^ 2 = variance xs) :
    a < b * (2 * 10 ^ (d + s)) ^ 2 := by
  have h : variance xs < (2 * 10 ^ d) ^ 2 := cap.trans_lt (by
    rw [mul_pow]
    exact mul_lt_mul_of_pos_right (by norm_num) (by positivity))
  rw [← eq, zpow_neg, zpow_natCast, inv_pow, ← div_eq_mul_inv,
    div_lt_iff₀ (by positivity), div_lt_iff₀ (by positivity)] at h
  rw [pow_add, ← mul_assoc, mul_pow (2 * 10 ^ d), Nat.mul_comm b]
  exact_mod_cast h

private theorem within {a b k : ℕ} (near : SquareRootMidpointSpec.Nearest a b k) :
    Within a b k := by
  constructor
  · by_cases z : k = 0
    · simp [z]
    have h := (Nat.mul_le_mul_left b (Nat.pow_le_pow_left
      (show 2 * (k - 2) ≤ 2 * k - 1 by omega) 2)).trans (near.2.1 (by omega))
    rw [mul_pow, ← mul_assoc, Nat.mul_comm b, mul_assoc] at h
    exact Nat.le_of_mul_le_mul_left h (by decide)
  · have h := near.1.trans (Nat.mul_le_mul_left b (Nat.pow_le_pow_left
      (show 2 * k + 1 ≤ 2 * (k + 2) by omega) 2))
    rw [mul_pow, ← mul_assoc, Nat.mul_comm b, mul_assoc] at h
    exact Nat.le_of_mul_le_mul_left h (by decide)

theorem criterion {s k : ℕ} (hs : s ≤ 38) (bound : k ≤ 2 * 10 ^ 76 + 1) :
    Fits 76 (decimalValue k (-(s : ℤ))) ↔ k < 10 ^ 76 ∨ 0 < s ∧ 10 ∣ k := by
  rw [DivisionProof.decimalValue_eq]
  constructor
  · intro h
    by_cases z : s = 0
    · subst s
      have mag := DecimalStorage.magnitude_lt h
      simp only [Nat.cast_zero, neg_zero, zpow_zero, mul_one, Int.cast_natCast,
        abs_of_nonneg (Nat.cast_nonneg k : (0 : ℚ) ≤ k)] at mag
      exact .inl (by exact_mod_cast mag)
    by_cases div : 10 ∣ k
    · exact .inr ⟨by omega, div⟩
    have irreducible : ¬ (10 : ℤ) ∣ (k : ℤ) := by exact_mod_cast div
    exact .inl (by simpa using ((DecimalStorage.normalized irreducible 76).mp h).1)
  · rintro (small | ⟨pos, j, rfl⟩)
    · exact ⟨k, s, by simpa using small, by omega, rfl⟩
    refine ⟨j, s - 1, by rw [Int.natAbs_natCast]; omega, by omega, ?_⟩
    rw [show -((s - 1 : ℕ) : ℤ) = -(s : ℤ) + 1 by omega,
      zpow_add₀ (by norm_num : (10 : ℚ) ≠ 0)]
    push_cast
    ring

theorem candidate_bound {a b d s k : ℕ} (limit : a < b * (2 * 10 ^ (d + s)) ^ 2)
    (close : Within a b k) : k ≤ 2 * 10 ^ (d + s) + 1 := by
  by_contra! gt
  have lf := Nat.mul_le_mul_left b (Nat.pow_le_pow_left
    (show 2 * 10 ^ (d + s) ≤ k - 2 by omega) 2)
  exact limit.not_ge (lf.trans close.1)

theorem safe {d s k : ℕ} (hs : s ≤ 38) (space : d + s ≤ 75)
    (bound : k ≤ 2 * 10 ^ (d + s) + 1) : Fits 76 (decimalValue k (-(s : ℤ))) := by
  have cap := Nat.pow_le_pow_right (by decide : 0 < 10) space
  exact (criterion hs (by omega)).mpr (.inl (by omega))

theorem candidates {a b d s : ℕ} {out : RootOutcome.Outcome} (hs : s ≤ 38)
    (space : d + s ≤ 76)
    (limit : a < b * (2 * 10 ^ (d + s)) ^ 2)
    (correct : SampleRatioSpec.Correct a b (-(s : ℤ)) out) :
    ∃ y k, out = .Ok y ∧ Within a b k ∧ exactValue y = decimalValue k (-(s : ℤ)) ∧
      k ≤ 2 * 10 ^ (d + s) + 1 := by
  have room : ∀ k : ℕ, k ≤ 2 * 10 ^ (d + s) → DivisionSpec.FitsStorage (decimalValue k (-(s : ℤ))) := by
    intro k le
    have cap := Nat.pow_le_pow_right (by decide : 0 < 10) space
    exact ⟨k, -(s : ℤ), by rw [Int.natAbs_natCast]; omega, by unfold DivisionSpec.FitsI64; omega, rfl⟩
  obtain ⟨y, rfl, _⟩ := DecimalRoot.success_below limit room correct
  have existsK : ∃ k, Within a b k ∧ exactValue y = decimalValue k (-(s : ℤ)) := by
    by_cases finite : SquareRootStorageDecisionSpec.FiniteRoot a b
    · obtain ⟨k, nearest, eq⟩ := correct.1 finite
      exact ⟨k, within nearest, eq⟩
    exact correct.2 finite
  obtain ⟨k, close, eq⟩ := existsK
  exact ⟨y, k, rfl, close, eq, candidate_bound limit close⟩

theorem sample (a : SampleRatioLeaves.Arithmetic)
    (domain : PublicClassificationPremises.StorageContracts PublicClassificationPremises.Contracts True) (mac : MulCarryContract)
    (combine : Combine combine_ordered) (iter : Iteration each) (span : Span)
    (scale : DecimalScale) (hs : scale.val ≤ 38) {digits : ℕ} (space : digits + scale.val ≤ 76)
    (xs : List FixedExactDecimal) (two : 2 ≤ xs.length) (size : xs.length ≤ Usize.max)
    (valid : ∀ x ∈ xs, Fits digits (exactValue x))
    (slots : WideSlots) (slotsValid : ValidSlots slots) :
    (∃ p d, Prepared xs p d) ∧
    ∀ p d, Prepared xs p d →
      ∃ v : VarianceNumerator, p.calculate = .ok (v, p.denominator) ∧
        let x := numerator (wordsValue v.words.slice.val) (shift v.exponent scale)
        let y := denominator d.val (shift v.exponent scale)
        0 < y ∧ (x : ℚ) / y * ((10 : ℚ) ^ (-(scale.val : ℤ))) ^ 2 = variance xs ∧
        (digits + scale.val ≤ 75 → ¬ SampleRatioCompose.outsideRange x y) ∧
        (SampleRatioCompose.outsideRange x y →
          stddev slots v p.denominator scale (toStr "stddev") span =
            DecimalRootCaller.overflow slots span (toStr "stddev")) ∧
        (¬ SampleRatioCompose.outsideRange x y →
          ∃ (result : FixedExactDecimal) (k : ℕ),
            DecimalRootCaller.Checked result span (toStr "stddev") slots
              (stddev slots v p.denominator scale (toStr "stddev") span) ∧
            exactValue result = decimalValue k (-(scale.val : ℤ)) ∧
            k ≤ 2 * 10 ^ (digits + scale.val) + 1 ∧
            (Fits 76 (exactValue result) ↔ k < 10 ^ 76 ∨ 0 < scale.val ∧ 10 ∣ k) ∧
            Within x y k) := by
  obtain ⟨possible, all⟩ := VarianceCaller.sample a domain mac combine iter span scale hs
    xs two size (fun x h => (valid x h).widen (by omega)) slots slotsValid
  refine ⟨possible, ?_⟩
  intro p d ready
  obtain ⟨v, run, pos, eq, out, mapped, correct⟩ := all p d ready
  have limit := high pos (bounded two valid) eq
  refine ⟨v, run, pos, eq, ?_, ?_, ?_⟩
  · intro small
    have low : 2 * 10 ^ (digits + scale.val) ≤ 10 ^ 76 - 1 :=
      (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right (by decide) small)).trans (by decide)
    exact SampleRatioCompose.below_range
      (limit.le.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left low 2))) pos
  · intro large
    rw [correct.1 large] at mapped
    exact mapped.1
  · intro below
    obtain ⟨y, k, rfl, close, value, bound⟩ := candidates hs space limit (correct.2 below)
    have cap := Nat.pow_le_pow_right (by decide : 0 < 10) space
    exact ⟨y, k, mapped, value, bound, by rw [value]; exact criterion hs (by omega), close⟩

theorem forced {a b k s : ℕ} (hs : s ≤ 38) (pos : 0 < b) (eq : a = b * (2 * (8 * 10 ^ 75) ^ 2))
    (close : Within a b k) : ¬ Fits 76 (decimalValue k (-(s : ℤ))) := by
  let j : ℕ := 11313708498984760390413509793677584628557375003015584585413437903925859827696
  have low : j ^ 2 < 2 * (8 * 10 ^ 75) ^ 2 := by decide
  have high : 2 * (8 * 10 ^ 75) ^ 2 < (j + 1) ^ 2 := by decide
  rw [eq] at close
  have lo : j < k + 2 := by
    by_contra! h
    exact (Nat.mul_lt_mul_of_pos_left low pos).not_ge
      (close.2.trans (Nat.mul_le_mul_left b (Nat.pow_le_pow_left h 2)))
  have hi : k - 2 < j + 1 := by
    by_contra! h
    exact (Nat.mul_lt_mul_of_pos_left high pos).not_ge
      ((Nat.mul_le_mul_left b (Nat.pow_le_pow_left h 2)).trans close.1)
  have window : j - 1 ≤ k ∧ k ≤ j + 2 := by omega
  unfold j at window
  intro fit
  have split := (criterion hs (k := k) (by omega)).mp fit
  omega

def endpoint (s : ℕ) : ℚ := 8 * 10 ^ (75 - s)

def Opposite (xs : List FixedExactDecimal) (s : ℕ) : Prop :=
  (xs.map exactValue).Perm [endpoint s, -endpoint s]

private theorem endpoint_fits {s : ℕ} (hs : s ≤ 38) : Fits (76 - s) (endpoint s) := by
  refine ⟨8 * 10 ^ (75 - s), 0, ?_, Nat.zero_le _, by simp [endpoint]⟩
  rw [Int.natAbs_mul, Int.natAbs_pow, show 76 - s = 75 - s + 1 by omega, pow_succ']
  exact Nat.mul_lt_mul_of_pos_right (by decide : (8 : ℤ).natAbs < 10) (by positivity : 0 < 10 ^ (75 - s))

theorem inputs {s : ℕ} (hs : s ≤ 38) :
    ∃ x y : FixedExactDecimal, exactValue x = endpoint s ∧ exactValue y = -endpoint s ∧
      Opposite [x, y] s ∧ Opposite [y, x] s := by
  have fit := (endpoint_fits hs).widen (Nat.sub_le 76 s)
  obtain ⟨x, hx⟩ := (DivisionProof.stored_iff_fits _).mpr (DecimalSum.machine_fits fit)
  obtain ⟨y, hy⟩ := (DivisionProof.stored_iff_fits _).mpr (DecimalSum.machine_fits (DecimalStorage.neg fit))
  refine ⟨x, y, hx, hy, ?_, ?_⟩
  · simp [Opposite, hx, hy]
  · simpa only [Opposite, List.map_cons, List.map_nil, hx, hy] using
      List.Perm.swap (endpoint s) (-endpoint s) []

theorem fits_pair {s : ℕ} (hs : s ≤ 38) {xs : List FixedExactDecimal}
    (pair : Opposite xs s) : ∀ x ∈ xs, Fits (76 - s) (exactValue x) := by
  intro x hx
  have mem : exactValue x ∈ [endpoint s, -endpoint s] :=
    List.Perm.mem_iff pair |>.mp (List.mem_map_of_mem hx)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with pos | neg
  · rw [pos]; exact endpoint_fits hs
  · rw [neg]; exact DecimalStorage.neg (endpoint_fits hs)

theorem scaled_pair {s : ℕ} (hs : s ≤ 38) {xs : List FixedExactDecimal} (pair : Opposite xs s) :
    variance xs = ((2 * (8 * 10 ^ 75) ^ 2 : ℕ) : ℚ) * ((10 : ℚ) ^ (-(s : ℤ))) ^ 2 := by
  unfold Opposite at pair
  have len : xs.length = 2 := by simpa using pair.length_eq
  have sum : total xs = 0 := by rw [total, pair.sum_eq]; simp
  have square : squares xs = (endpoint s) ^ 2 + (-endpoint s) ^ 2 := by
    simpa only [squares, List.map_map, Function.comp_def, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, add_zero] using (pair.map fun x => x ^ 2).sum_eq
  have eq : endpoint s = 8 * (10 : ℚ) ^ 75 * 10 ^ (-(s : ℤ)) := by
    have split : (10 : ℚ) ^ 75 = 10 ^ (75 - s) * 10 ^ s := by
      rw [← pow_add, Nat.sub_add_cancel (by omega)]
    rw [endpoint, split, zpow_neg, zpow_natCast, ← mul_assoc, mul_inv_cancel_right₀ (by positivity)]
  rw [variance, square, sum, len, eq]
  norm_num
  ring

open private candidate from DecimalRoot

theorem window_iff {d s : ℕ} (hs : s ≤ 38) :
    (∀ xs : List FixedExactDecimal, 2 ≤ xs.length → (∀ x ∈ xs, Fits d (exactValue x)) →
      ∀ a b k : ℕ, 0 < b → (a : ℚ) / b * ((10 : ℚ) ^ (-(s : ℤ))) ^ 2 = variance xs →
        Within a b k → Fits 76 (decimalValue k (-(s : ℤ)))) ↔ d + s ≤ 75 := by
  constructor
  · intro all
    by_contra! wide
    obtain ⟨x, y, _, _, pair, _⟩ := inputs hs
    let n : ℕ := 2 * (8 * 10 ^ 75) ^ 2
    obtain ⟨k, _, close⟩ := candidate
      (show n < 1 * (2 * 10 ^ 76) ^ 2 by unfold n; decide)
    have fits := all [x, y] (by simp) (fun z hz =>
      (fits_pair hs pair z hz).widen (by omega)) n 1 k (by decide)
      (by rw [Nat.cast_one, div_one]; exact (scaled_pair hs pair).symm) close
    exact forced hs (by decide : 0 < 1) (by rw [one_mul]) close fits
  · intro space xs two valid a b k pos eq close
    exact safe hs space (candidate_bound (high pos (bounded two valid) eq) close)

private theorem pair_outside {a b : ℕ} (pos : 0 < b)
    (eq : a = b * (2 * (8 * 10 ^ 75) ^ 2)) : SampleRatioCompose.outsideRange a b := by
  let j : ℕ := 11313708498984760390413509793677584628557375003015584585413437903925859827696
  have lo : j ^ 2 < 2 * (8 * 10 ^ 75) ^ 2 := by decide
  have hi : 2 * (8 * 10 ^ 75) ^ 2 < (j + 1) ^ 2 := by decide
  rw [eq]
  constructor
  · rintro ⟨k, square⟩
    have same := Nat.eq_of_mul_eq_mul_left pos square
    by_cases h : k ≤ j
    · exact lo.not_ge (same.trans_le (Nat.pow_le_pow_left h 2))
    · exact hi.not_ge ((Nat.pow_le_pow_left (show j + 1 ≤ k by omega) 2).trans_eq same.symm)
  · rw [← Nat.mul_assoc, Nat.mul_comm 4 b, Nat.mul_assoc]
    exact Nat.mul_le_mul_left b (by decide)

open private stddev_error_eq from DecimalRootCaller

private theorem overflow_for_slots (a : SampleRatioLeaves.Arithmetic)
    (mac : MulCarryContract)
    (combine : Combine combine_ordered) (iter : Iteration each) (span : Span)
    (scale : DecimalScale) (hs : scale.val ≤ 38)
    {xs : List FixedExactDecimal} (pair : Opposite xs scale.val)
    (slots : WideSlots) :
    (∃ p d, Prepared xs p d) ∧
    ∀ p d, Prepared xs p d →
      ∃ v : VarianceNumerator, p.calculate = .ok (v, p.denominator) ∧
        stddev slots v p.denominator scale (toStr "stddev") span =
          DecimalRootCaller.overflow slots span (toStr "stddev") := by
  have len : xs.length = 2 := by simpa using List.Perm.length_eq pair
  have fit : ∀ x ∈ xs, Fits 76 (exactValue x) :=
    fun x hx => (fits_pair hs pair x hx).widen (Nat.sub_le ..)
  refine ⟨VarianceCaller.possible a xs len.ge (by have := Usize.cMax_bound_concrete.1; omega) fit, ?_⟩
  intro p d ready
  obtain ⟨v, run, encoded⟩ := VarianceCaller.encoded a mac combine iter fit ready
  obtain ⟨pos, ratio, out, call, correct⟩ := DecimalVariance.sample a encoded scale hs
  let lo := numerator (wordsValue v.words.slice.val) (shift v.exponent scale)
  let hi := denominator d.val (shift v.exponent scale)
  have div : (lo : ℚ) / hi = ((2 * (8 * 10 ^ 75) ^ 2 : ℕ) : ℚ) :=
    mul_right_cancel₀ (show ((10 : ℚ) ^ (-(scale.val : ℤ))) ^ 2 ≠ 0 by positivity)
      (ratio.trans (scaled_pair hs pair))
  have eq : lo = hi * (2 * (8 * 10 ^ 75) ^ 2) := by
    have h := (div_eq_iff (show (hi : ℚ) ≠ 0 by exact_mod_cast pos.ne')).mp div
    rw [mul_comm] at h
    exact_mod_cast h
  rw [correct.1 (pair_outside pos eq)] at call
  exact ⟨v, run, stddev_error_eq slots span _ v p.denominator scale call⟩

theorem overflow (a : SampleRatioLeaves.Arithmetic)
    (mac : MulCarryContract)
    (combine : Combine combine_ordered) (iter : Iteration each) (span : Span)
    (scale : DecimalScale) (hs : scale.val ≤ 38)
    {xs : List FixedExactDecimal} (pair : Opposite xs scale.val)
    (slots : WideSlots) (_slotsValid : ValidSlots slots) :
    (∃ p d, Prepared xs p d) ∧
    ∀ p d, Prepared xs p d →
      ∃ v : VarianceNumerator, p.calculate = .ok (v, p.denominator) ∧
        stddev slots v p.denominator scale (toStr "stddev") span =
          DecimalRootCaller.overflow slots span (toStr "stddev") :=
  overflow_for_slots a mac combine iter span scale hs pair slots

private theorem publication_returns
    (domain : PublicClassificationPremises.StorageContracts PublicClassificationPremises.Contracts True)
    (returns : StoreReturns) (slots : WideSlots) {v : FixedExactDecimal}
    (fit : Fits 76 (PublicClassificationSpec.valueOf v)) : DecimalRootCaller.PublicationReturns slots v := by
  by_cases narrow : SelectsNarrow v
  · exact Or.inl narrow
  have contract : PublicClassificationPremises.StorageContracts PublicClassificationPremises.Contracts (Fits 76 (PublicClassificationSpec.valueOf v)) :=
    ⟨domain.classification, fun _ => domain.exponent trivial, domain.branch, domain.fromResidual⟩
  rw [BoundaryCommon.valueOf_eq] at contract fit
  obtain ⟨r, _, _, selected, _⟩ := DecimalStoredNumber.storage_selected v contract
  obtain ⟨n, call, _, select⟩ := selected fit
  obtain ⟨other, otherCall, _, _, width⟩ := NumberStorageProof.selected (domain.exponent trivial) v r
  have same := Result.ok_injective (select.symm.trans otherCall)
  subst other
  cases n with
  | Narrow n => exact (narrow (width.mpr ⟨n, rfl⟩)).elim
  | Wide w => exact Or.inr ⟨w, call, StoreReturnsAt.of_for ⟨returns.1 w, returns.2 ⟨w⟩⟩⟩

theorem calls_iff (a : SampleRatioLeaves.Arithmetic)
    (domain : PublicClassificationPremises.StorageContracts PublicClassificationPremises.Contracts True) (mac : MulCarryContract)
    (combine : Combine combine_ordered) (iter : Iteration each) (span : Span)
    (scale : DecimalScale) (hs : scale.val ≤ 38) (digits : ℕ)
    (content : StoreValue) (returns : StoreReturns) :
    (∀ slots : WideSlots, ValidSlots slots →
      ∀ xs : List FixedExactDecimal, 2 ≤ xs.length → xs.length ≤ Usize.max →
      (∀ x ∈ xs, Fits digits (exactValue x)) →
      (∃ p d, Prepared xs p d) ∧
      ∀ p d, Prepared xs p d →
        ∃ (v : VarianceNumerator) (result : RootCall.number.Number) (out : WideSlots),
          p.calculate = .ok (v, p.denominator) ∧
          stddev slots v p.denominator scale (toStr "stddev") span = .ok (.Ok (.Number result), out) ∧
          Classified (stored result) ∧ Fits 76 (exactValue (stored result).1)) ↔ digits + scale.val ≤ 75 := by
  constructor
  · clear domain content returns
    intro all
    by_contra! wide
    obtain ⟨x, y, _, _, pair, _⟩ := inputs hs
    let slots : WideSlots :=
      ⟨Array.make 8#usize [none, none, none, none, none, none, none, none], 0#usize⟩
    have slotsValid : ValidSlots slots := by
      change (0 : Nat) < 8
      decide
    obtain ⟨⟨p, d, ready⟩, large⟩ := overflow_for_slots a mac combine iter span scale hs pair slots
    obtain ⟨v, run, call⟩ := large p d ready
    obtain ⟨w, n, out, other, value, _, _⟩ := (all slots slotsValid [x, y] (by simp)
      (by have := Usize.cMax_bound_concrete.1; simp; omega)
      (fun z hz => (fits_pair hs pair z hz).widen (by omega))).2 p d ready
    have same := Result.ok_injective (run.symm.trans other)
    obtain ⟨rfl, _⟩ := Prod.mk.inj same
    exact DecimalRootCaller.overflow_ne slots span _ n out (call.symm.trans value)
  · intro space slots slotsValid xs two size valid
    obtain ⟨possible, all⟩ := sample a domain mac combine iter span scale hs
      (digits := digits) (by omega) xs two size valid slots slotsValid
    refine ⟨possible, ?_⟩
    intro p d ready
    obtain ⟨v, run, _, _, small, _, accepted⟩ := all p d ready
    obtain ⟨r, k, checked, value, bound, _⟩ := accepted (small space)
    have fit : Fits 76 (exactValue r) := by rw [value]; exact safe hs space bound
    have fitV : Fits 76 (PublicClassificationSpec.valueOf r) := by
      rw [BoundaryCommon.valueOf_eq]
      rw [exactValue, DivisionProof.decimalValue_eq] at fit
      exact fit
    have h := checked.1 fitV (fun _ => content)
    obtain ⟨⟨reply, out⟩, call⟩ := h.2 (publication_returns domain returns slots fitV)
    obtain ⟨n, rfl, raw, classified⟩ := (h.1 _ call).2.2 (Or.inr content)
    exact ⟨v, n, out, run, call, classified, by rwa [raw]⟩

end Feelite.DeviationPrecision

#print axioms Feelite.DeviationPrecision.bounded
#print axioms Feelite.DeviationPrecision.criterion
#print axioms Feelite.DeviationPrecision.candidate_bound
#print axioms Feelite.DeviationPrecision.safe
#print axioms Feelite.DeviationPrecision.candidates
#print axioms Feelite.DeviationPrecision.sample
#print axioms Feelite.DeviationPrecision.forced
#print axioms Feelite.DeviationPrecision.inputs
#print axioms Feelite.DeviationPrecision.fits_pair
#print axioms Feelite.DeviationPrecision.scaled_pair
#print axioms Feelite.DeviationPrecision.window_iff
#print axioms Feelite.DeviationPrecision.overflow
#print axioms Feelite.DeviationPrecision.calls_iff
