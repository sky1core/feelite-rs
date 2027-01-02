import DecimalRootCaller
import DecimalSumSpan
import BoundaryStore

namespace Feelite.NearestRoot

open SquareRootMidpointSpec (Nearest)

private theorem nearest_scale {a b i k : Nat} (hk : 0 < k) :
    Nearest (a * k) (b * k) i ↔ Nearest a b i := by
  have hn : 4 * (a * k) = (4 * a) * k := by ac_rfl
  have hd (x : Nat) : (b * k) * x = (b * x) * k := by ac_rfl
  simp only [Nearest, hn, hd, Nat.mul_le_mul_right_iff hk, Nat.mul_right_cancel_iff hk]

private theorem no_ordered_pair {a b i j : Nat} (hb : 0 < b)
    (hi : Nearest a b i) (hj : Nearest a b j) (lt : i < j) : False := by
  obtain ⟨upper, _, even_i⟩ := hi
  obtain ⟨_, lower, even_j⟩ := hj
  have jpos : 0 < j := by omega
  let l := 2 * i + 1
  let u := 2 * j - 1
  have lu : l ≤ u := by dsimp [l, u]; omega
  have left : 4 * a ≤ b * l ^ 2 := upper
  have right : b * u ^ 2 ≤ 4 * a := lower jpos
  have hsq : b * l ^ 2 ≤ b * u ^ 2 :=
    Nat.mul_le_mul_left b (Nat.pow_le_pow_left lu 2)
  have same : b * l ^ 2 = b * u ^ 2 := Nat.le_antisymm hsq (Nat.le_trans right left)
  have ticks : l = u := by
    by_cases e : l = u
    · exact e
    · have strict : l < u := by omega
      exact (Nat.ne_of_lt (Nat.mul_lt_mul_of_pos_left
        (Nat.pow_lt_pow_left strict (by decide : 2 ≠ 0)) hb) same).elim
  have aeq : 4 * a = b * l ^ 2 :=
    Nat.le_antisymm left (by rw [same]; exact right)
  have e₁ : i % 2 = 0 := even_i (Or.inl aeq)
  have e₂ : j % 2 = 0 := even_j (Or.inr ⟨jpos, same.symm.trans aeq.symm⟩)
  dsimp [l, u] at ticks
  omega

theorem nearest_same_rational {a b a' b' i j : Nat}
    (hb : 0 < b) (hb' : 0 < b') (cross : a * b' = a' * b)
    (hi : Nearest a b i) (hj : Nearest a' b' j) : i = j := by
  have h₁ := (nearest_scale hb').mpr hi
  have h₂ : Nearest (a * b') (b * b') j := by
    simpa only [← cross, Nat.mul_comm b' b] using (nearest_scale hb).mpr hj
  have hpos : 0 < b * b' := Nat.mul_pos hb hb'
  by_cases hij : i < j
  · exact False.elim (no_ordered_pair hpos h₁ h₂ hij)
  · by_cases hji : j < i
    · exact False.elim (no_ordered_pair hpos h₂ h₁ hji)
    · omega

open Aeneas Aeneas.Std Result
open DivisionSpec (decimalValue exactValue FixedExactDecimal)
open SquareRootStorageDecisionSpec (FiniteRoot)
open RootOutcome (Outcome)
open SampleVarianceMomentSpec (variance)
open SampleRatioCompose (Divisor)
open DecimalStorage (Fits)
open DecimalRootCaller (Returned overflow Classified)
open SampleRatioCompose (onGrid)
open RootCall.diagnostic (Span)
open RootCall.eval.builtin_aggregate (stddev)
open RootCall.eval.builtin_aggregate.variance (VarianceNumerator)
open feelite_decnum

theorem exists_nearest (a b : ℕ) (hb : 0 < b) : ∃ k, Nearest a b k := by
  classical
  let upper := fun k : ℕ => b * (2 * k + 1) ^ 2
  let p := fun k : ℕ => 4 * a ≤ upper k ∧ (4 * a = upper k → k % 2 = 0)
  have ex : ∃ k, p k := by
    have strictly : 4 * a < upper (4 * a) := by
      let v := 2 * (4 * a) + 1
      have big : v ≤ v ^ 2 := by
        rw [pow_two]
        exact Nat.le_mul_of_pos_right v (by dsimp [v]; omega)
      exact lt_of_lt_of_le (by dsimp [v]; omega : 4 * a < v)
        (big.trans (Nat.le_mul_of_pos_left _ hb))
    exact ⟨_, strictly.le, fun eq => (strictly.ne eq).elim⟩
  let k := Nat.find ex
  have hit : p k := Nat.find_spec ex
  have prev (pos : 0 < k) :
      b * (2 * k - 1) ^ 2 ≤ 4 * a ∧ (b * (2 * k - 1) ^ 2 = 4 * a → k % 2 = 0) := by
    have miss : ¬ p (k - 1) := Nat.find_min ex (show k - 1 < k by omega)
    unfold p upper at miss
    rw [show 2 * (k - 1) + 1 = 2 * k - 1 by omega] at miss
    omega
  refine ⟨k, hit.1, fun h => (prev h).1, ?_⟩
  rintro (eq | ⟨pos, eq⟩)
  · exact hit.2 eq
  · exact (prev pos).2 eq

private theorem nearest_of_exact {a b k : ℕ} (pos : 0 < b) (h : a = b * k ^ 2) : Nearest a b k := by
  have next : b * k ^ 2 < b * (k + 1) ^ 2 :=
    Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left (Nat.lt_succ_self k) (by decide)) pos
  exact SquareRootMidpoint.choice.1 a b k ⟨h.ge, h.trans_lt next⟩ h

private theorem change_ratio {a b c d s k : ℕ} {q : ℚ}
    (hb : 0 < b) (hd : 0 < d)
    (left : (a : ℚ) / b * ((10 : ℚ) ^ (-(s : ℤ))) ^ 2 = q)
    (right : (c : ℚ) / d * ((10 : ℚ) ^ (-(s : ℤ))) ^ 2 = q)
    (fin : FiniteRoot a b) (near : Nearest a b k) :
    FiniteRoot c d ∧ Nearest c d k ∧ (onGrid c d ↔ a = b * k ^ 2) := by
  have rat : (a : ℚ) / b = (c : ℚ) / d :=
    mul_right_cancel₀ (by positivity : ((10 : ℚ) ^ (-(s : ℤ))) ^ 2 ≠ 0) (left.trans right.symm)
  have cross : a * d = c * b := by
    exact_mod_cast (div_eq_div_iff (by positivity) (by positivity)).mp rat
  have same : Nearest c d k := by
    obtain ⟨j, nj⟩ := exists_nearest c d hd
    rwa [nearest_same_rational hb hd cross near nj]
  have eq (n m : ℕ) : a * n = b * m ↔ c * n = d * m := by
    conv_lhs => rw [← Nat.mul_right_cancel_iff hd]
    conv_rhs => rw [← Nat.mul_right_cancel_iff hb]
    rw [Nat.mul_right_comm a, cross, Nat.mul_right_comm c, Nat.mul_right_comm b,
      Nat.mul_right_comm d, Nat.mul_comm b d]
  refine ⟨?_, same, ?_⟩
  · obtain ⟨z, w, h⟩ := fin
    exact ⟨z, w, (eq _ _).mp h⟩
  · have one (i : ℕ) : a = b * i ^ 2 ↔ c = d * i ^ 2 := by
      simpa only [Nat.mul_one] using eq 1 (i ^ 2)
    constructor
    · rintro ⟨i, hi⟩
      have ki := nearest_same_rational hd hd rfl same (nearest_of_exact hd hi)
      exact (one _).mpr (by rwa [ki])
    · exact fun h => ⟨k, (one k).mp h⟩

private theorem finite_value {a b k s : ℕ} {out : Outcome} (hb : 0 < b)
    (fin : FiniteRoot a b) (near : Nearest a b k)
    (right : SampleRatioSpec.Correct a b (-(s : ℤ)) out) :
    match out with
    | .Ok v => exactValue v = decimalValue k (-(s : ℤ))
    | .Err .CoefficientOverflow => ¬ Fits 76 (decimalValue k (-(s : ℤ))) := by
  obtain ⟨j, nj, same⟩ := right.1 fin
  have eq := nearest_same_rational hb hb rfl near nj
  subst j
  cases out with
  | Ok v => exact same
  | Err err =>
    cases err
    exact fun h => same (DecimalSum.machine_fits h)

open feelite.number (WideSlots)
open RestatementView (ValidSlots SelectsNarrow StoreValue Run)
open DecimalRootCaller (RootStorageResult PublicationReturns Published)

private theorem kernelValue (d : FixedExactDecimal) : exactValue d = PublicClassificationSpec.valueOf d := by
  rw [BoundaryCommon.valueOf_eq, DivisionSpec.exactValue, DivisionProof.decimalValue_eq]
  rfl

theorem deviation (arithmetic : SampleRatioLeaves.Arithmetic)
    (domain : (PublicClassificationPremises.StorageContracts PublicClassificationPremises.Contracts True)) (span : Span) (op : Str)
    (scale : DecimalScale) (hs : scale.val ≤ 38)
    {xs : List FixedExactDecimal} (v : VarianceNumerator) {n : Divisor} {d : U128}
    (encoded : DecimalVariance.Encoded xs v.words.slice n d v.exponent)
    {a b : ℕ} (hb : 0 < b)
    (square : (a : ℚ) / b * ((10 : ℚ) ^ (-(scale.val : ℤ))) ^ 2 = variance xs)
    (fin : FiniteRoot a b) (slots : WideSlots) (slotsValid : ValidSlots slots) :
  ∃! k, Nearest a b k ∧
      let q := decimalValue k (-(scale.val : ℤ))
      let fits := Fits 76 q ∧ (a = b * k ^ 2 ∨ k < 10 ^ 76)
      let run := stddev slots v n scale op span
      (fits → ∃ y, exactValue y = q ∧
        fixed_sqrt.sample_ratio.sample_ratio v.words.slice n v.exponent scale = .ok (.Ok y) ∧
        ((¬ SelectsNarrow y → StoreValue) →
          Run (PublicationReturns slots y) run
            (fun out => ValidSlots out.2 ∧ ((SelectsNarrow y ∨ StoreValue) → Published y out)))) ∧
      (¬ fits → run = overflow slots span op ∧ ∀ out, run = .ok out → ValidSlots out.2) := by
  obtain ⟨k, near⟩ := exists_nearest a b hb
  refine ⟨k, ⟨near, ?_⟩, fun j hj => nearest_same_rational hb hb rfl hj.1 near⟩
  obtain ⟨pos, identity, out, execution, range, mapped⟩ :=
    DecimalRootCaller.stddev_of_contracts arithmetic domain slots span op scale slotsValid hs v encoded
  obtain ⟨finite, nearest, grid⟩ := change_ratio hb pos square identity fin near
  have outside := SampleRatioCompose.range_iff pos nearest
  rw [grid] at outside
  by_cases big : ¬ (a = b * k ^ 2 ∨ k < 10 ^ 76)
  · have error := range.1 (outside.mpr ⟨fun h => big (.inl h),
        Nat.le_of_not_gt (fun h => big (.inr h))⟩)
    rw [error] at mapped
    exact ⟨fun h => (big h.2).elim, fun _ => mapped⟩
  · have bound := not_not.mp big
    have ok := range.2 (fun h => by
      obtain ⟨off, wide⟩ := outside.mp h
      exact bound.elim off wide.not_gt)
    have eq := finite_value pos finite nearest ok
    cases out with
    | Ok y =>
      change exactValue y = _ at eq
      change DecimalRootCaller.Checked y span op slots _ at mapped
      refine ⟨fun h => ⟨y, eq, execution, fun content => ?_⟩,
        fun h => mapped.2 (fun fit => h ⟨by simpa only [← kernelValue, eq] using fit, bound⟩)⟩
      have fit : Fits 76 (PublicClassificationSpec.valueOf y) := by rw [← kernelValue, eq]; exact h.1
      have checked := mapped.1 fit content
      exact ⟨fun out run => by
        obtain ⟨_, slots, facts⟩ := checked.1 out run
        exact ⟨slots, fun content => ⟨slots, facts content⟩⟩, checked.2⟩
    | Err err =>
      cases err
      change ¬ Fits 76 _ at eq
      exact ⟨fun h => (eq h.1).elim, fun _ => mapped⟩

theorem sqrt (arithmetic : SampleRatioLeaves.Arithmetic)
    (someFn : ∀ (b : Bool) (v : FixedExactDecimal),
      core.bool.Bool.then_some b v = .ok (if b then some v else none))
    (domain : (PublicClassificationPremises.StorageContracts PublicClassificationPremises.Contracts True)) (span : Span) (op : Str)
    (x : FixedExactDecimal) (scale : DecimalScale) (hs : scale.val ≤ 38)
    (valid : Fits 76 (exactValue x)) (nonnegative : 0 ≤ exactValue x)
    {a b : ℕ} (hb : 0 < b)
    (square : (a : ℚ) / b * ((10 : ℚ) ^ (-(scale.val : ℤ))) ^ 2 = exactValue x)
    (fin : FiniteRoot a b) (slots : WideSlots) (slotsValid : ValidSlots slots) :
  ∃! k, Nearest a b k ∧ (a = b * k ^ 2 ∨ k < 10 ^ 76) ∧
      ∃ input v, fixed_sqrt.NonnegativeRadicand.new x = .ok (some input) ∧
        RootCall.eval.builtin_transcendental.sqrt span op input scale = .ok (.Ok v) ∧
        Fits 76 (exactValue v) ∧
        exactValue v = decimalValue k (-(scale.val : ℤ)) ∧
        RootStorageResult slots span op v := by
  obtain ⟨k, near⟩ := exists_nearest a b hb
  obtain ⟨input, v, make, run, fits, ⟨c, d, pos, identity, right⟩, storage⟩ :=
    DecimalRootCaller.sqrt_of_contracts arithmetic someFn domain slots span op x scale slotsValid hs
      (by rwa [← kernelValue]) (by rwa [← kernelValue])
  rw [← kernelValue] at fits identity
  obtain ⟨finite, nearest, grid⟩ := change_ratio hb pos square identity fin near
  refine ⟨k, ⟨near, ?_, input, v, make, run, fits,
    finite_value pos finite nearest right, storage⟩, fun j hj => nearest_same_rational hb hb rfl hj.1 near⟩
  have inside := DecimalRoot.fits_range hs pos valid identity
  rw [SampleRatioCompose.range_iff pos nearest, grid] at inside
  exact or_iff_not_imp_left.mpr (fun off => lt_of_not_ge (fun h => inside ⟨off, h⟩))

end Feelite.NearestRoot

#print axioms Feelite.NearestRoot.nearest_same_rational
#print axioms Feelite.NearestRoot.exists_nearest
#print axioms Feelite.NearestRoot.deviation
#print axioms Feelite.NearestRoot.sqrt
