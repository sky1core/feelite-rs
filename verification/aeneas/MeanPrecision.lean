import MedianPair
import PublicAggregates
import AggregateFields
import DecimalClassification
import PublicClassificationProof

namespace Feelite.MeanPrecision

open Aeneas Aeneas.Std
open SumGroupsSpec (Group)
open SumBandFoldSpec (total)
open DivisionSpec (decimalValue exactValue FixedExactDecimal FitsStorage)
open DecimalStorage (Fits)
open DecimalMean (Prepared Rounded)
open DivisionNormalizeCanonical (Canonical)
open RestatementView AggregateRestatement
open feelite.number (Number)
open RootCall.value (Value)
open RootCall.eval.builtin_aggregate (median_pair)
open feelite_decnum.fixed_division

def Safe (xs : Group) (s : ℕ) (t : I32) : Prop :=
  (∃ last n, Prepared xs last n) ∧
  ∀ last n, Prepared xs last n →
    ∃ k v, mean_quotient.calculate last t n = .ok (.Ok v) ∧
      Rounded (total xs) xs.length s k ∧ exactValue v = decimalValue k t.val ∧
      Canonical v ∧ Fits 76 (exactValue v)

def Outside (xs : Group) (t : I32) : Prop :=
  (∃ last n, Prepared xs last n) ∧
  ∀ last n, Prepared xs last n →
    ∃ v, mean_quotient.calculate last t n = .ok (.Ok v) ∧
      exactValue v = total xs / 2 ∧ Canonical v ∧ ¬ Fits 76 (exactValue v)

private theorem excludes {xs : Group} {s : ℕ} {t : I32} (failure : Outside xs t) :
    ¬ Safe xs s t := by
  intro safe
  obtain ⟨last, n, ready⟩ := failure.1
  obtain ⟨v, h, _, _, outside⟩ := failure.2 last n ready
  obtain ⟨_, w, h', _, _, _, fits⟩ := safe.2 last n ready
  rw [h] at h'
  cases Result.ok_injective h'
  exact outside fits

def whole (d : ℕ) : ℚ := 8 * 10 ^ (d - 1)
def fraction (d : ℕ) : ℚ := 10 ^ (-((76 - d : ℕ) : ℤ))

theorem pair {d s : ℕ} (digits : d ≤ 76) (scale : s ≤ 38) (wide : 76 < d + s) :
    let q := whole d + fraction d
    Fits d (whole d) ∧ Fits d (fraction d) ∧
      PublicAggregates.Normalized 77 (77 - d) (q / 2) ∧
      FitsStorage (q / 2) ∧ ¬ Fits 76 (q / 2) ∧
      ∃ z : ℤ, q * 10 ^ s = (z : ℚ) * 2 := by
  intro q
  let m : ℤ := 4 * 10 ^ 76 + 5
  let u := 76 - d
  have hd : 1 ≤ d := by omega
  have hp : 0 < (10 : ℕ) ^ (d - 1) := by positivity
  have hx : Fits d (whole d) := by
    refine ⟨((8 * 10 ^ (d - 1) : ℕ) : ℤ), 0, ?_, Nat.zero_le _, by simp [whole]⟩
    rw [Int.natAbs_natCast]
    have next : 10 ^ (d - 1) * 10 = (10 : ℕ) ^ d := by rw [← pow_succ, Nat.sub_add_cancel hd]
    omega
  have hy : Fits d (fraction d) :=
    ⟨1, u, by change 1 < 10 ^ d; exact one_lt_pow₀ (by decide) (by omega), by unfold u; omega,
      by simp [fraction, u]⟩
  have left : whole d * 10 ^ u = 8 * 10 ^ 75 := by
    rw [whole, mul_assoc, ← pow_add, show d - 1 + u = 75 by unfold u; omega]
  have right : fraction d * 10 ^ u = 1 := by
    unfold fraction
    rw [zpow_neg, zpow_natCast]
    exact inv_mul_cancel₀ (by positivity)
  have exactPair : q / 2 * 10 ^ (77 - d) = (m : ℚ) := by
    rw [show 77 - d = u + 1 by unfold u; omega, pow_succ, ← mul_assoc, div_mul_eq_mul_div]
    unfold q
    rw [add_mul, left, right]
    norm_num [m]
  have value : q / 2 = (m : ℚ) * 10 ^ (-((77 - d : ℕ) : ℤ)) := by
    rw [zpow_neg, zpow_natCast, ← div_eq_mul_inv, eq_div_iff (by positivity)]
    exact exactPair
  have last : ¬ (10 : ℤ) ∣ m := by decide
  refine ⟨hx, hy, ⟨m, by decide, by decide, last, value⟩,
    ⟨m, -((77 - d : ℕ) : ℤ), by decide, by unfold DivisionSpec.FitsI64; omega, ?_⟩, ?_, ?_⟩
  · rw [DivisionProof.decimalValue_eq, ← value]
  · rw [value, DecimalStorage.normalized last]
    exact fun h => (by decide : ¬ m.natAbs < 10 ^ 76) h.1
  · refine ⟨m * 10 ^ (s - (77 - d)), ?_⟩
    rw [Int.cast_mul, Int.cast_pow, Int.cast_ofNat, ← exactPair]
    conv_lhs => rw [← Nat.add_sub_of_le (show 77 - d ≤ s by omega), pow_add]
    ring

theorem rounded_exists (q : ℚ) {n : ℕ} (positive : 0 < n) (s : ℕ) :
    ∃ k, Rounded q n s k := by
  let r := q * 10 ^ s
  let m := r.num.natAbs
  let b := n * r.den
  let neg := decide (r.num < 0)
  have pos : 0 < b := Nat.mul_pos positive r.den_pos
  have nearest := AggregateDecimalDownshift.nearest (m / b) (m % b) b (Nat.mod_lt _ pos)
  rw [Nat.div_add_mod'] at nearest
  let y := AggregateDecimalDownshiftSpec.rounded (m / b) (AggregateDecimalDownshiftSpec.up (m / b) (m % b) b)
  have signed : AggregateDecimalDownshiftSpec.signed m neg = r.num := by
    simp only [AggregateDecimalDownshiftSpec.signed, m, neg, decide_eq_true_eq]
    split <;> omega
  have distance (z : ℤ) :
      |q * 10 ^ s - z * n| * (r.den : ℚ) = |((r.num - z * b : ℤ) : ℚ)| := by
    change |r - _| * _ = _
    rw [← abs_of_pos (by exact_mod_cast r.den_pos : (0 : ℚ) < r.den), ← abs_mul, sub_mul,
      Rat.mul_den_eq_num]
    simp only [b, Int.cast_sub, Int.cast_mul, Int.cast_natCast, Nat.cast_mul, mul_assoc]
  refine ⟨AggregateDecimalDownshiftSpec.signed y neg, ?_⟩
  intro z
  obtain ⟨near, tie⟩ := nearest neg z
  rw [signed] at near tie
  have step : (0 : ℚ) < r.den := by exact_mod_cast r.den_pos
  constructor
  · apply (mul_le_mul_iff_left₀ step).mp
    rw [distance, distance]
    exact_mod_cast near
  · intro diff eq
    apply tie diff
    have same := congrArg (· * (r.den : ℚ)) eq
    rw [distance, distance] at same
    exact_mod_cast same

private theorem exact_pair {q : ℚ} {s : ℕ} {k z : ℤ} (near : Rounded q 2 s k)
    (grid : q * 10 ^ s = (z : ℚ) * 2) : decimalValue k (-(s : ℤ)) = q / 2 := by
  apply (eq_div_iff (by norm_num)).mpr
  have h := DecimalMean.exact_grid near z (by simpa only [Nat.cast_ofNat] using grid)
  simpa only [Nat.cast_ofNat] using h.symm

theorem mathematical_iff {d s : ℕ} (digits : d ≤ 76) (hs : s ≤ 38) :
    (∀ xs : List ℚ, 0 < xs.length → (∀ q ∈ xs, Fits d q) →
      (∃ k, Rounded xs.sum xs.length s k) ∧
      ∀ k, Rounded xs.sum xs.length s k → Fits 76 (decimalValue k (-(s : ℤ)))) ↔ d + s ≤ 76 := by
  constructor
  · intro safe
    by_contra! wide
    obtain ⟨hx, hy, _, _, large, z, grid⟩ := pair digits hs wide
    have valid : ∀ q ∈ [whole d, fraction d], Fits d q := by
      simp only [List.forall_mem_cons]
      exact ⟨hx, hy, by simp⟩
    obtain ⟨⟨k, near⟩, all⟩ := safe _ (by simp) valid
    have stored := all k near
    simp only [List.sum_cons, List.sum_nil, add_zero, List.length_cons, List.length_nil] at near
    rw [exact_pair near grid] at stored
    exact large stored
  · intro space xs pos valid
    exact ⟨rounded_exists _ pos _, fun _ h =>
      DecimalMean.rounded_fits h pos space (DecimalMean.sum_bound valid)⟩

theorem outside (groups : SumGroupsSpec.Contracts) (p : MeanKernelSpec.Premises)
    (view : MeanFinish.Scratch) (cmp : DivisionLimbQuotientNarrow.IterCmpPremise)
    {d s : ℕ} (digits : d ≤ 76) (hs : s ≤ 38) (wide : 76 < d + s)
    (t : I32) (scale : t.val = -(s : ℤ)) (xs : Group)
    (values : (xs.map exactValue).Perm [whole d, fraction d]) : Outside xs t := by
  obtain ⟨hx, hy, _, fits, tooLong, z, grid⟩ := pair digits hs wide
  have two : xs.length = 2 := by simpa using values.length_eq
  have size : xs.length ≤ 2 ^ 20 := by omega
  have sum : total xs = whole d + fraction d := by simpa [total] using values.sum_eq
  have valid : ∀ x ∈ xs, Fits 76 (exactValue x) := by
    intro x mem
    have found := values.mem_iff.mp (List.mem_map_of_mem (f := exactValue) mem)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at found
    rcases found with h | h
    · exact h.symm ▸ hx.widen digits
    · exact h.symm ▸ hy.widen digits
  refine ⟨DecimalMean.possible groups p xs (by omega) size valid, ?_⟩
  intro last n ready
  obtain ⟨k, r, call, near, stored⟩ := DecimalMean.calculate groups p view cmp size valid ready t scale
  rw [two, sum] at near
  have result := stored.1 (DecimalMean.inside_of_exact (by
    rw [sum, two, exact_pair near grid, Nat.cast_ofNat, div_mul_cancel₀ _ (by norm_num)]))
  rw [exact_pair near grid] at result
  cases r with
  | Err e =>
    cases e
    exact False.elim (result fits)
  | Ok v =>
    obtain ⟨eq, canonical⟩ := result
    change exactValue v = _ at eq
    exact ⟨v, call, by rw [sum, eq], canonical, eq.symm ▸ tooLong⟩

private theorem inputs {d s : ℕ} (digits : d ≤ 76) (hs : s ≤ 38) (wide : 76 < d + s) :
    ∃ x y : FixedExactDecimal, exactValue x = whole d ∧ exactValue y = fraction d ∧
      ∀ z ∈ [x, y], Fits d (exactValue z) := by
  obtain ⟨hx, hy, _⟩ := pair digits hs wide
  obtain ⟨x, ex⟩ := (DivisionProof.stored_iff_fits _).mpr (DecimalSum.machine_fits (hx.widen digits))
  obtain ⟨y, ey⟩ := (DivisionProof.stored_iff_fits _).mpr (DecimalSum.machine_fits (hy.widen digits))
  refine ⟨x, y, ex, ey, ?_⟩
  simp only [List.forall_mem_cons, ex, ey]
  exact ⟨hx, hy, by simp⟩

theorem mean_iff (groups : SumGroupsSpec.Contracts) (p : MeanKernelSpec.Premises)
    (view : MeanFinish.Scratch) (cmp : DivisionLimbQuotientNarrow.IterCmpPremise)
    {d s : ℕ} (digits : d ≤ 76) (hs : s ≤ 38) (t : I32) (scale : t.val = -(s : ℤ)) :
    (∀ xs : Group, 0 < xs.length → xs.length ≤ 2 ^ 20 →
      (∀ x ∈ xs, Fits d (exactValue x)) → Safe xs s t) ↔ d + s ≤ 76 := by
  constructor
  · intro safe
    by_contra! wide
    obtain ⟨x, y, hx, hy, valid⟩ := inputs digits hs wide
    have fails := outside groups p view cmp digits hs wide t scale [x, y] (by simp [hx, hy])
    exact excludes fails (safe _ (by simp) (by simp) valid)
  · exact fun space => DecimalMean.bounded groups p view cmp space t scale

def MedianSafe (safe : SumGroupsSpec.Group → Nat → I32 → Prop) (d s : Nat) (t : I32) : Prop :=
  ∀ (xs : Slice Value) (ns : List Number) (vs : List StoredValue),
    NumericSlice xs ns → vs = ns.map stored → 0 < ns.length → ns.length ≤ 2 ^ 20 →
    ns.length % 2 = 0 → (vs.map toRational).Pairwise (· ≤ ·) →
    (∀ v ∈ vs, Fits d (toRational v)) →
    ∃ high low h l, median_pair xs = .ok (high, some low) ∧
      ReadPair high (some low) h (some l) ∧ Middle (vs.map toRational) h (some l) ∧
      safe [SumLink.decimal l.1, SumLink.decimal h.1] s t

private theorem narrow_input (domain : PublicClassificationPremises.Contracts) (word : U64) (e : I32) :
    ∃ n : Number, IsNarrow n ∧ FullyClassified (stored n) ∧
      toRational (stored n) = (word.val : ℚ) * (10 : ℚ) ^ e.val := by
  let fields : feelite.feelite_decnum.fixed_exact.normalized.FixedExactDecimal :=
    ⟨Array.make 4#usize [word, 0#u64, 0#u64, 0#u64],
      ⟨BitVec.ofInt 64 e.val⟩, false⟩
  obtain ⟨classification, allowed, _⟩ := classifyNumber_holds domain fields.coefficient fields.exponent
  let n : Number := .Narrow ⟨narrowFlags false classification, e, Array.make 2#usize [word, 0#u64]⟩
  have data : stored n = (fields, classification) := by
    rcases classification with _ | err
    · rfl
    · cases err <;> rfl
  have expEq : fields.exponent.val = e.val := by
    change (BitVec.ofInt 64 e.val).toInt = e.val
    exact BitVec.toInt_ofInt_eq_self (by decide) (by scalar_tac) (by scalar_tac)
  have valueEq : toRational (fields, classification) = (word.val : ℚ) * (10 : ℚ) ^ e.val := by
    simp [toRational, RestatementView.value, RestatementView.coefficientValue, fields, expEq]
  refine ⟨n, trivial, ?_, data.symm ▸ valueEq⟩
  rw [data]
  refine ⟨allowed, ?_⟩
  simpa [toRational, RestatementView.value, RestatementView.coefficientValue, PublicClassificationSpec.coefficientValue]
    using DecimalClassification.classification fields.coefficient fields.exponent false _ allowed

private theorem two_inputs (domain : PublicClassificationPremises.Contracts) {d : ℕ} (digits : d ≤ 76) :
    ∃ l h : Number, IsNarrow l ∧ IsNarrow h ∧ FullyClassified (stored l) ∧
      FullyClassified (stored h) ∧ toRational (stored l) = fraction d ∧
      toRational (stored h) = whole d ∧ toRational (stored l) ≤ toRational (stored h) := by
  let low := I32.ofIntCore (-((76 - d : ℕ) : ℤ))
    (by change -(2 ^ 31 : ℤ) ≤ _ ∧ _ < 2 ^ 31; omega)
  let high := I32.ofIntCore ((d - 1 : ℕ) : ℤ)
    (by change -(2 ^ 31 : ℤ) ≤ _ ∧ _ < 2 ^ 31; omega)
  obtain ⟨l, smallL, classL, valueL⟩ := narrow_input domain 1#u64 low
  obtain ⟨h, smallH, classH, valueH⟩ := narrow_input domain 8#u64 high
  have lowEq : toRational (stored l) = fraction d := by
    rw [valueL]
    simp [fraction, low]
  have highEq : toRational (stored h) = whole d := by
    rw [valueH]
    simp [whole, high, zpow_natCast]
  refine ⟨l, h, smallL, smallH, classL, classH, lowEq, highEq, ?_⟩
  rw [lowEq, highEq]
  unfold fraction whole
  rw [zpow_neg, zpow_natCast]
  have small : (1 : ℚ) ≤ 10 ^ (76 - d) := one_le_pow₀ (by norm_num)
  have big : (1 : ℚ) ≤ 10 ^ (d - 1) := one_le_pow₀ (by norm_num)
  exact le_trans (inv_le_one_of_one_le₀ small) (by linarith)

theorem median_outside (groups : SumGroupsSpec.Contracts) (p : MeanKernelSpec.Premises)
    (view : MeanFinish.Scratch) (cmp : DivisionLimbQuotientNarrow.IterCmpPremise)
    (domain : PublicClassificationPremises.Contracts) (selection : MedianPair.SelectionContracts) (left : MedianPair.LeftMax)
    {d s : ℕ} (digits : d ≤ 76) (hs : s ≤ 38) (wide : 76 < d + s)
    (t : I32) (scale : t.val = -(s : ℤ)) :
    ∃ (xs : Slice Value) (high low : Number) (h l : StoredValue),
      NumericSlice xs [low, high] ∧ IsNarrow low ∧ IsNarrow high ∧
      [toRational l, toRational h].Perm [whole d, fraction d] ∧
      [toRational l, toRational h].Perm [fraction d, whole d] ∧
      toRational l ≤ toRational h ∧ FullyClassified h ∧ FullyClassified l ∧
      toRational h = whole d ∧ toRational l = fraction d ∧
      ReadPair high (some low) h (some l) ∧ median_pair xs = .ok (high, some low) ∧
      Outside [SumLink.decimal l.1, SumLink.decimal h.1] t := by
  obtain ⟨l, h, narrowL, narrowH, classL, classH, eqL, eqH, order⟩ := two_inputs domain digits
  let xs := Slice.from ([Value.Number l, Value.Number h]) (by scalar_tac)
  have input : NumericSlice xs [l, h] := Slice.from_val _ _
  have selected := MedianPair.two selection left xs l h _ _ input rfl rfl
    (.inr ⟨narrowL, narrowH⟩)
  rw [ite_eq_left order] at selected
  refine ⟨xs, h, l, stored h, stored l, input, narrowL, narrowH, ?_, ?_, order,
    classH, classL, eqH, eqL, ⟨rfl, rfl⟩, selected, outside groups p view cmp digits hs wide t scale _ ?_⟩
  · rw [eqL, eqH]
    exact List.Perm.swap _ _ _
  · rw [eqL, eqH]
  · simp only [List.map_cons, List.map_nil, SumLink.decimal_value]
    change [toRational (stored l), toRational (stored h)].Perm _
    rw [eqL, eqH]
    exact List.Perm.swap _ _ _

theorem median_iff (groups : SumGroupsSpec.Contracts) (p : MeanKernelSpec.Premises)
    (view : MeanFinish.Scratch) (cmp : DivisionLimbQuotientNarrow.IterCmpPremise)
    (domain : PublicClassificationPremises.Contracts)
    {d s : ℕ} (digits : d ≤ 76) (hs : s ≤ 38) (t : I32) (scale : t.val = -(s : ℤ)) :
    (MedianSafe Safe d s t → d + s ≤ 76) ∧
    (MedianPair.SelectionContracts → MedianPair.LeftMax → d + s ≤ 76 →
      ∀ (xs : Slice Value) (ns : List Number) (vs : List StoredValue),
        NumericSlice xs ns → vs = ns.map stored → 0 < ns.length → ns.length ≤ 2 ^ 20 →
        ns.length % 2 = 0 → (∀ v ∈ vs, Fits d (toRational v)) →
        (∀ n ∈ ns, IsNarrow n ∨ WideReads) →
        ∃ high low h l, median_pair xs = .ok (high, some low) ∧ Selected ns vs high (some low) ∧
          ReadPair high (some low) h (some l) ∧ Middle (vs.map toRational) h (some l) ∧
          Safe [SumLink.decimal l.1, SumLink.decimal h.1] s t) := by
  constructor
  · intro safe
    by_contra! wide
    obtain ⟨l, h, _, _, _, _, eqL, eqH, le⟩ := two_inputs domain digits
    obtain ⟨highFit, lowFit, _⟩ := pair digits hs wide
    let xs := Slice.from [Value.Number l, Value.Number h] (by scalar_tac)
    let vs := [stored l, stored h]
    have order : (vs.map toRational).Pairwise (· ≤ ·) := by simp [vs, le]
    have inputsFit : ∀ v ∈ vs, Fits d (toRational v) := by simp [vs, eqL, eqH, lowFit, highFit]
    obtain ⟨_, _, upper, lower, _, _, middle, fit⟩ :=
      safe xs [l, h] vs (Slice.from_val _ _) rfl (by simp) (by simp) (by simp) order inputsFit
    obtain ⟨before, after, same, balance⟩ := middle _ (List.Perm.refl _) order
    have len := congrArg List.length balance
    have b : before = [] := by
      apply List.length_eq_zero_iff.mp
      simp [vs] at len
      omega
    have a : after = [] := by simpa [b] using same
    have pairValues : [fraction d, whole d] = [toRational lower, toRational upper] := by
      simpa [vs, a, b, eqL, eqH] using balance
    have perm : ([SumLink.decimal lower.1, SumLink.decimal upper.1].map exactValue).Perm
        [whole d, fraction d] := by
      rw [List.map_cons, List.map_cons, List.map_nil, SumLink.decimal_value,
        SumLink.decimal_value, ← toRational, ← toRational, ← pairValues]
      exact List.Perm.swap _ _ _
    exact excludes (outside groups p view cmp digits hs wide t scale _ perm) fit
  · intro selection left space xs ns vs numeric storedVs pos _ even valid reads
    have read : WideReads ∨ ∀ n ∈ ns, IsNarrow n := by
      by_cases h : WideReads
      · exact Or.inl h
      · exact Or.inr (fun n mem => (reads n mem).resolve_right h)
    obtain ⟨hi, lo, h, l, call, chosen, fields, middle, fits⟩ :=
      MedianPair.even selection left xs ns vs d numeric storedVs pos even valid read
    have fit : ∀ n ∈ [SumLink.decimal l.1, SumLink.decimal h.1], Fits d (exactValue n) := by
      intro n mem
      simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with rfl | rfl
      · exact (SumLink.decimal_value l.1).symm ▸ fits l (by simp)
      · exact (SumLink.decimal_value h.1).symm ▸ fits h (by simp)
    exact ⟨hi, lo, h, l, call, chosen, fields, middle,
      (mean_iff groups p view cmp digits hs t scale).mpr space _ (by simp) (by simp) fit⟩

end Feelite.MeanPrecision

#print axioms Feelite.DecimalMean.sum_bound
#print axioms Feelite.MeanPrecision.pair
#print axioms Feelite.MeanPrecision.rounded_exists
#print axioms Feelite.MeanPrecision.mathematical_iff
#print axioms Feelite.MeanPrecision.outside
#print axioms Feelite.MeanPrecision.mean_iff
#print axioms Feelite.MeanPrecision.median_outside
#print axioms Feelite.MeanPrecision.median_iff
