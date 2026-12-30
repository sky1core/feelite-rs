import DecimalAggregate

namespace Feelite.DecimalMean

open Aeneas Aeneas.Std
open DecimalStorage (Fits)
open SumGroupsSpec (Group kept)
open SumBandFoldSpec (total zero)
open DivisionSpec (decimalValue exactValue FitsStorage)
open DivisionCorePremises (wordsValue NormalizeResult)
open AggregateDecimalDownshiftSpec (signed)
open MeanQuotientSpec (extra Best)
open MeanQuotientRunSpec (Divisor word)
open feelite_decnum

def Rounded (q : ℚ) (n scale : ℕ) (k : ℤ) : Prop :=
  ∀ z : ℤ,
    |q * 10 ^ scale - k * n| ≤ |q * 10 ^ scale - z * n| ∧
    (z ≠ k → |q * 10 ^ scale - k * n| = |q * 10 ^ scale - z * n| → k % 2 = 0)

theorem rounded {m n scale y : ℕ} {e : ℤ} (negative : Bool)
    (best : Best m n e (-(scale : ℤ)) y) :
    Rounded (decimalValue (signed m negative) e) n scale (signed y negative) := by
  let a := (e - -(scale : ℤ)).toNat
  let b := (-(scale : ℤ) - e).toNat
  have power : (10 : ℚ) ^ e * 10 ^ scale * 10 ^ b = 10 ^ a := by
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_natCast,
      ← zpow_add₀ (by norm_num), ← zpow_add₀ (by norm_num)]
    congr 1
    dsimp [a, b]
    omega
  have distance (z : ℤ) :
      |decimalValue (signed m negative) e * 10 ^ scale - z * n| * (10 : ℚ) ^ b =
      |((signed (m * 10 ^ a) negative - z * ↑(n * 10 ^ b) : ℤ) : ℚ)| := by
    rw [← abs_of_pos (by positivity : (0 : ℚ) < 10 ^ b), ← abs_mul, DivisionProof.decimalValue_eq,
      sub_mul, mul_assoc (signed m negative : ℚ), mul_assoc (signed m negative : ℚ)]
    rw [power]
    cases negative <;> simp [signed, mul_assoc]
  intro z
  obtain ⟨nearest, tie⟩ := best negative z
  have pos : (0 : ℚ) < 10 ^ b := by positivity
  constructor
  · apply (mul_le_mul_iff_left₀ pos).mp
    rw [distance, distance]
    exact_mod_cast nearest
  · intro diff eq
    apply tie diff
    have same := congrArg (· * (10 : ℚ) ^ b) eq
    rw [distance, distance] at same
    exact_mod_cast same

theorem exact_grid {q : ℚ} {n s : ℕ} {k : ℤ} (h : Rounded q n s k)
    (z : ℤ) (eq : q * 10 ^ s = z * n) : q = decimalValue k (-(s : ℤ)) * n := by
  have near := (h z).1
  rw [eq, sub_self, abs_zero] at near
  have same := sub_eq_zero.mp (abs_nonpos_iff.mp near)
  rw [DivisionProof.decimalValue_eq, zpow_neg, zpow_natCast, mul_right_comm, ← div_eq_mul_inv,
    eq_div_iff (by positivity), eq, same]

theorem sum_bound {xs : List ℚ} {digits : ℕ} (fits : ∀ x ∈ xs, Fits digits x) :
    |xs.sum| ≤ (10 ^ digits - 1 : ℚ) * xs.length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one, mul_add, mul_one,
      add_comm (_ * _)]
    exact (abs_add_le ..).trans (add_le_add (DecimalStorage.magnitude_le (fits x (by simp)))
      (ih (fun y hy => fits y (List.mem_cons_of_mem x hy))))

theorem total_bound {xs : Group} {digits : ℕ} (fits : ∀ x ∈ xs, Fits digits (exactValue x)) :
    |total xs| ≤ (10 ^ digits - 1 : ℚ) * xs.length := by
  have valid : ∀ q ∈ xs.map exactValue, Fits digits q := by
    intro q hq
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hq
    exact fits x hx
  simpa only [total, List.length_map] using sum_bound valid

theorem rounded_magnitude {q : ℚ} {n d s : ℕ} {k : ℤ} (h : Rounded q n s k)
    (positive : 0 < n) (size : d + s ≤ 76) (bound : |q| ≤ (10 ^ d - 1 : ℚ) * n) :
    k.natAbs < 10 ^ 76 := by
  let cap : ℤ := (10 ^ d - 1) * 10 ^ s
  have lim : |q * 10 ^ s| ≤ (cap : ℚ) * n := by
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℚ) < 10 ^ s)]
    simp only [cap, Int.cast_mul, Int.cast_sub, Int.cast_pow, Int.cast_ofNat, Int.cast_one]
    rw [mul_right_comm (_ - 1 : ℚ) _ (n : ℚ)]
    exact mul_le_mul_of_nonneg_right bound (by positivity)
  have pos : (0 : ℚ) < n := by exact_mod_cast positive
  obtain ⟨lo, hi⟩ := abs_le.mp lim
  have le : |k| ≤ cap := by
    apply abs_le.mpr
    constructor
    · have near := (h (-cap)).1
      rw [Int.cast_neg, neg_mul, abs_of_nonneg (sub_nonneg.mpr lo)] at near
      have comp := (le_abs_self _).trans near
      have key : -(cap : ℚ) ≤ k := (mul_le_mul_iff_left₀ pos).mp (by linarith)
      exact_mod_cast key
    · have near := (h cap).1
      rw [abs_of_nonpos (sub_nonpos.mpr hi)] at near
      have comp := (neg_le_abs _).trans near
      have key : (k : ℚ) ≤ cap := (mul_le_mul_iff_left₀ pos).mp (by linarith)
      exact_mod_cast key
  have small : (k.natAbs : ℤ) < 10 ^ 76 := by
    rw [Int.natCast_natAbs]
    refine lt_of_le_of_lt le (lt_of_lt_of_le ?_ (pow_le_pow_right₀ (by decide) size))
    rw [pow_add]
    exact mul_lt_mul_of_pos_right (by omega) (by positivity)
  exact_mod_cast small

theorem rounded_fits {q : ℚ} {n d s : ℕ} {k : ℤ} (h : Rounded q n s k)
    (positive : 0 < n) (size : d + s ≤ 76) (bound : |q| ≤ (10 ^ d - 1 : ℚ) * n) :
    Fits 76 (decimalValue k (-(s : ℤ))) := by
  exact ⟨k, s, rounded_magnitude h positive size bound, by omega, DivisionProof.decimalValue_eq ..⟩

structure Prepared (xs : Group) (last : wide.Wide) (n : Divisor) : Prop where
  merged : ∃ ys zs gs os, SumSpanRejectionSpec.Ready xs ys zs gs os ∧
    SumAcrossBandsSpec.Run ((kept os).headD zero) (kept os).tail last
  count : ∃ d : U64, d.val = xs.length ∧ core.num.nonzero.NonZero.get word n = .ok d

theorem possible (groups : SumGroupsSpec.Contracts) (p : MeanKernelSpec.Premises)
    (xs : Group) (pos : 0 < xs.length) (size : xs.length ≤ 2 ^ 20)
    (valid : ∀ x ∈ xs, Fits 76 (exactValue x)) : ∃ last n, Prepared xs last n := by
  obtain ⟨⟨ys, zs, gs, os, ready⟩, runs⟩ := DecimalSum.grouped groups xs size valid
  obtain ⟨last, run⟩ := (runs ys zs gs os ready).2.2.2.1
  let d := U64.ofNatCore xs.length
    (size.trans_lt (by decide : 2 ^ 20 < 2 ^ UScalarTy.U64.numBits))
  have den : d.val = xs.length := U64.ofNatCore_val_eq _
  obtain ⟨n, _, get⟩ := p.contracts.nonzero.wrap d (by omega)
  exact ⟨last, n, ⟨ys, zs, gs, os, ready, run⟩, d, den, get⟩

private theorem room {w : wide.Wide} {len : ℕ} {q : ℚ} (size : len ≤ 2 ^ 20)
    (final : SumAcrossBandsSpec.Final len 151 q w) (d : U64) (t : I32) :
    (w.words.val.length + extra d w.exponent.val t.val) * 8 ≤ Isize.max := by
  have width := final.1.2.1
  unfold SumAcrossBandsSpec.width SumBandFoldSpec.cap SumDecimalAlignmentSpec.count at width
  have max := Isize.cMax_bound_concrete.1
  unfold extra AggregateDecimalExpansionSpec.blocks
  dsimp only
  split_ifs <;> omega

def withinRange (q : ℚ) (n s : ℕ) (k : ℤ) : Prop :=
  q * 10 ^ s = k * n ∨ k.natAbs < 10 ^ 76

def storedAt (q : ℚ) (n s : ℕ) (k : ℤ) (t : ℤ) (r : NormalizeResult) : Prop :=
  (withinRange q n s k → StoredResultSpec.Stored (decimalValue k t) r) ∧
  (¬ withinRange q n s k → r = .Err .Unrepresentable)

theorem range_iff (m n s y : ℕ) (e : ℤ) (negative : Bool) :
    MeanQuotientRun.withinRange (m * 10 ^ (e - -(s : ℤ)).toNat)
      (n * 10 ^ (-(s : ℤ) - e).toNat) y ↔
    withinRange (decimalValue (signed m negative) e) n s (signed y negative) := by
  let a := (e - -(s : ℤ)).toNat
  let b := (-(s : ℤ) - e).toNat
  have power : (10 : ℚ) ^ e * 10 ^ s * 10 ^ b = 10 ^ a := by
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_natCast,
      ← zpow_add₀ (by norm_num), ← zpow_add₀ (by norm_num)]
    congr 1
    dsimp [a, b]
    omega
  unfold MeanQuotientRun.withinRange withinRange
  apply or_congr
  · rw [DivisionProof.decimalValue_eq, ← mul_left_inj' (by positivity : (10 : ℚ) ^ b ≠ 0),
      mul_assoc (signed m negative : ℚ), mul_assoc (signed m negative : ℚ), power,
      mul_assoc (signed y negative : ℚ)]
    change m * 10 ^ a = y * (n * 10 ^ b) ↔ _
    cases negative <;> simp [signed] <;> norm_cast
  · cases negative <;> simp [signed]

theorem inside_of_exact {q : ℚ} {n s : ℕ} {k : ℤ}
    (h : decimalValue k (-(s : ℤ)) * n = q) : withinRange q n s k := by
  left
  rw [← h, DivisionProof.decimalValue_eq, zpow_neg, zpow_natCast, mul_right_comm,
    mul_assoc (k : ℚ), inv_mul_cancel₀ (by positivity), mul_one]

theorem calculate (groups : SumGroupsSpec.Contracts) (p : MeanKernelSpec.Premises)
    (view : MeanFinish.Scratch) (cmp : DivisionLimbQuotientNarrow.IterCmpPremise)
    {xs : Group} (size : xs.length ≤ 2 ^ 20) (valid : ∀ x ∈ xs, Fits 76 (exactValue x))
    {last n} (ready : Prepared xs last n) (t : I32) {s : ℕ} (scale : t.val = -(s : ℤ)) :
    ∃ k r, fixed_division.mean_quotient.calculate last t n = .ok r ∧
      Rounded (total xs) xs.length s k ∧
      storedAt (total xs) xs.length s k (-(s : ℤ))
        (match r with | .Ok d => .Ok (.Wide d) | .Err e => .Err e) := by
  obtain ⟨ys, zs, gs, os, input, run⟩ := ready.merged
  obtain ⟨d, den, get⟩ := ready.count
  have final := ((DecimalSum.grouped groups xs size valid).2 ys zs gs os input).2.2.2.2 last run
  obtain ⟨y, r, best, call, stored, failed⟩ := DecimalAggregate.mean_outcome p view cmp last.words last.exponent
    last.negative t n d get (room size final d t)
  rw [scale, den] at best stored failed
  have valueEq : SignedSumAccumulatorSpec.value last =
      decimalValue (signed (wordsValue last.words.val) last.negative) last.exponent.val := rfl
  refine ⟨signed y last.negative, r, call, ?_, ?_⟩
  · rw [← final.2.2.1, valueEq]
    exact rounded last.negative best
  · rw [← final.2.2.1, valueEq]
    unfold storedAt
    rw [← range_iff]
    exact ⟨fun h => (stored h).1, fun h => by rw [failed h]⟩

theorem bounded (groups : SumGroupsSpec.Contracts) (p : MeanKernelSpec.Premises)
    (view : MeanFinish.Scratch) (cmp : DivisionLimbQuotientNarrow.IterCmpPremise)
    {digits s : ℕ} (space : digits + s ≤ 76) (t : I32) (scale : t.val = -(s : ℤ))
    (xs : Group) (pos : 0 < xs.length) (size : xs.length ≤ 2 ^ 20)
    (fits : ∀ x ∈ xs, Fits digits (exactValue x)) :
    (∃ last n, Prepared xs last n) ∧
    ∀ last n, Prepared xs last n →
      ∃ k v, fixed_division.mean_quotient.calculate last t n = .ok (.Ok v) ∧
        Rounded (total xs) xs.length s k ∧ exactValue v = decimalValue k t.val ∧
        DivisionNormalizeCanonical.Canonical v ∧ Fits 76 (exactValue v) := by
  have valid : ∀ x ∈ xs, Fits 76 (exactValue x) := fun x hx => (fits x hx).widen (by omega)
  refine ⟨possible groups p xs pos size valid, ?_⟩
  intro last n ready
  obtain ⟨k, r, call, near, result⟩ := calculate groups p view cmp size valid ready t scale
  have allowed := rounded_fits near pos space (total_bound fits)
  have admitted := result.1 (Or.inr (rounded_magnitude near pos space (total_bound fits)))
  cases r with
  | Err e =>
    cases e
    exact False.elim (admitted (DecimalSum.machine_fits allowed))
  | Ok v =>
    obtain ⟨eq, normal⟩ := admitted
    change exactValue v = _ at eq
    exact ⟨k, v, call, near, by rw [scale, eq], normal, eq.symm ▸ allowed⟩

theorem half (m : ℤ) (odd : Odd m) (long : 10 ^ 76 ≤ (m * 5).natAbs)
    (words : (m * 5).natAbs < 2 ^ 256) :
    FitsStorage ((m : ℚ) / 2) ∧ ¬ Fits 76 ((m : ℚ) / 2) := by
  have eq : decimalValue (m * 5) (-1) = m / (2 : ℚ) := by
    rw [DivisionProof.decimalValue_eq]
    push_cast
    ring
  refine ⟨⟨m * 5, -1, words, by unfold DivisionSpec.FitsI64; omega, eq⟩, ?_⟩
  have last : ¬ (10 : ℤ) ∣ m * 5 := by
    obtain ⟨i, rfl⟩ := odd
    rintro ⟨j, eq'⟩
    omega
  rw [← eq, DivisionProof.decimalValue_eq, DecimalStorage.normalized last]
  exact fun h => long.not_gt h.1

def Excess (xs : Group) (m : ℤ) : Prop :=
  (∃ last n, Prepared xs last n) ∧
  ∀ last n, Prepared xs last n → ∀ (t : I32) (s : ℕ), t.val = -(s : ℤ) → 1 ≤ s →
      ∃ v, fixed_division.mean_quotient.calculate last t n = .ok (.Ok v) ∧
        exactValue v = m / (2 : ℚ) ∧ DivisionNormalizeCanonical.Canonical v ∧ ¬ Fits 76 (exactValue v)

theorem odd_pair (groups : SumGroupsSpec.Contracts) (p : MeanKernelSpec.Premises)
    (view : MeanFinish.Scratch) (cmp : DivisionLimbQuotientNarrow.IterCmpPremise)
    {xs : Group} (two : xs.length = 2) (valid : ∀ x ∈ xs, Fits 76 (exactValue x))
    (m : ℤ) (sum : total xs = (m : ℚ)) (odd : Odd m)
    (long : 10 ^ 76 ≤ (m * 5).natAbs) (words : (m * 5).natAbs < 2 ^ 256) :
    Excess xs m := by
  have size : xs.length ≤ 2 ^ 20 := by omega
  refine ⟨possible groups p xs (by omega) size valid, ?_⟩
  intro last n ready t s scale pos
  obtain ⟨k, r, call, near, result⟩ := calculate groups p view cmp size valid ready t scale
  rw [two, sum] at near
  have exactMean : decimalValue k (-(s : ℤ)) = m / (2 : ℚ) := by
    apply (eq_div_iff (by norm_num)).mpr
    have h := exact_grid near (m * 5 * (10 : ℤ) ^ (s - 1)) (by
      push_cast
      conv_lhs => rw [← Nat.sub_add_cancel pos, pow_succ]
      ring)
    simpa only [Nat.cast_ofNat] using h.symm
  obtain ⟨fit, outside⟩ := half m odd long words
  have admitted := result.1 (inside_of_exact (by
    rw [exactMean, sum, two, Nat.cast_ofNat, div_mul_cancel₀ _ (by norm_num)]))
  rw [exactMean] at admitted
  cases r with
  | Err e =>
    cases e
    exact False.elim (admitted fit)
  | Ok v =>
    obtain ⟨eq, canonical⟩ := admitted
    change exactValue v = _ at eq
    exact ⟨v, call, eq, canonical, eq.symm ▸ outside⟩

theorem counterexamples (groups : SumGroupsSpec.Contracts) (p : MeanKernelSpec.Premises)
    (view : MeanFinish.Scratch) (cmp : DivisionLimbQuotientNarrow.IterCmpPremise)
    (large unit : Bool) :
    ∃ x y : DivisionSpec.FixedExactDecimal,
      exactValue x = (signed (9 * 10 ^ 75) large : ℚ) ∧ exactValue y = (signed 1 unit : ℚ) ∧
      Fits 76 (exactValue x) ∧ Fits 76 (exactValue y) ∧
      ∀ xs : Group, xs.Perm [x, y] → Excess xs (signed (9 * 10 ^ 75) large + signed 1 unit) := by
  let b := signed (9 * 10 ^ 75) large
  let u := signed 1 unit
  have vb : Fits 76 (b : ℚ) := ⟨b, 0, by cases large <;> decide, by decide, by simp⟩
  have vu : Fits 76 (u : ℚ) := ⟨u, 0, by cases unit <;> decide, by decide, by simp⟩
  obtain ⟨x, eqx⟩ := (DivisionProof.stored_iff_fits _).mpr (DecimalSum.machine_fits vb)
  obtain ⟨y, eqy⟩ := (DivisionProof.stored_iff_fits _).mpr (DecimalSum.machine_fits vu)
  have valid : ∀ z ∈ [x, y], Fits 76 (exactValue z) := by
    simp [eqx, eqy, vb, vu]
  refine ⟨x, y, eqx, eqy, eqx.symm ▸ vb, eqy.symm ▸ vu, ?_⟩
  intro xs perm
  have sum : total xs = ((b + u : ℤ) : ℚ) := by
    unfold total
    rw [(perm.map exactValue).sum_eq]
    simp [eqx, eqy]
  have facts : Odd (b + u) ∧ 10 ^ 76 ≤ ((b + u) * 5).natAbs ∧
      ((b + u) * 5).natAbs < 2 ^ 256 := by
    unfold b u
    cases large <;> cases unit <;> decide
  exact odd_pair groups p view cmp (by rw [perm.length_eq]; rfl)
    (fun z mem => valid z (perm.mem_iff.mp mem)) (b + u) sum facts.1 facts.2.1 facts.2.2

end Feelite.DecimalMean

#print axioms Feelite.DecimalSum.grouped
#print axioms Feelite.DecimalMean.rounded
#print axioms Feelite.DecimalMean.exact_grid
#print axioms Feelite.DecimalMean.total_bound
#print axioms Feelite.DecimalMean.rounded_fits
#print axioms Feelite.DecimalMean.possible
#print axioms Feelite.DecimalMean.calculate
#print axioms Feelite.DecimalMean.bounded
#print axioms Feelite.DecimalMean.half
#print axioms Feelite.DecimalMean.odd_pair
#print axioms Feelite.DecimalMean.counterexamples
