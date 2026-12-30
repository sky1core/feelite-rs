import PublicAggregates

namespace Feelite.AggregatePrecision

open DecimalStorage (Fits)
open DivisionSpec (FitsStorage)
open PublicAggregates (AllOrders SumReturns ProductReturns)

def sumBound (d n : ℕ) : ℕ := (10 ^ d - 1) * ((n - 1) * 10 ^ d + 1)

private theorem rescale (a : ℤ) {s t : ℕ} (st : s ≤ t) :
    (a : ℚ) * 10 ^ (-(s : ℤ)) = ((a * 10 ^ (t - s) : ℤ) : ℚ) * 10 ^ (-(t : ℤ)) := by
  rw [Int.cast_mul, Int.cast_pow, Int.cast_ofNat, mul_assoc, ← zpow_natCast,
    ← zpow_add₀ (by norm_num : (10 : ℚ) ≠ 0)]
  congr 2
  omega

private theorem digits {d : ℕ} {xs : List ℚ} (valid : ∀ x ∈ xs, Fits d x) :
    ∃ (c : ℤ) (s : ℕ), s ≤ d ∧ xs.sum = (c : ℚ) * 10 ^ (-(s : ℤ)) ∧
      c.natAbs ≤ (10 ^ d - 1) * ((xs.length - 1) * 10 ^ s + 1) := by
  induction xs with
  | nil => exact ⟨0, 0, Nat.zero_le _, by simp, by simp⟩
  | cons x xs ih =>
    obtain ⟨first, rest⟩ := List.forall_mem_cons.mp valid
    obtain ⟨a, s, small, hs, eq⟩ := first
    have ha : a.natAbs ≤ 10 ^ d - 1 := by omega
    by_cases empty : xs = []
    · subst xs
      exact ⟨a, s, hs, by simpa using eq, by simpa using ha⟩
    obtain ⟨b, t, ht, sum, hb⟩ := ih rest
    rw [List.sum_cons, eq, sum, List.length_cons, Nat.add_sub_cancel]
    have length : xs.length - 1 + 1 = xs.length :=
      Nat.sub_add_cancel (List.length_pos_of_ne_nil empty)
    rcases le_total s t with st | ts
    · refine ⟨a * 10 ^ (t - s) + b, t, ht, ?_, ?_⟩
      · rw [rescale a st, Int.cast_add, add_mul]
      apply (Int.natAbs_add_le ..).trans
      rw [Int.natAbs_mul, Int.natAbs_pow]
      calc
        _ ≤ (10 ^ d - 1) * 10 ^ t + (10 ^ d - 1) * ((xs.length - 1) * 10 ^ t + 1) :=
          Nat.add_le_add (Nat.mul_le_mul ha (Nat.pow_le_pow_right (by decide) (Nat.sub_le t s))) hb
        _ = _ := by
          conv_rhs => rw [← length]
          ring
    · refine ⟨a + b * 10 ^ (s - t), s, hs, ?_, ?_⟩
      · rw [rescale b ts, Int.cast_add, add_mul]
      apply (Int.natAbs_add_le ..).trans
      rw [Int.natAbs_mul, Int.natAbs_pow]
      have shift : ((xs.length - 1) * 10 ^ t + 1) * 10 ^ (s - t) ≤ xs.length * 10 ^ s := by
        rw [add_mul, one_mul, mul_assoc, ← pow_add, Nat.add_sub_of_le ts]
        have le := Nat.pow_le_pow_right (by decide : 0 < 10) (Nat.sub_le s t)
        exact (Nat.add_le_add_left le _).trans_eq
          (by rw [← Nat.succ_mul, show (xs.length - 1).succ = xs.length from length])
      calc
        _ ≤ (10 ^ d - 1) + (10 ^ d - 1) * ((xs.length - 1) * 10 ^ t + 1) * 10 ^ (s - t) :=
          Nat.add_le_add ha (Nat.mul_le_mul_right _ hb)
        _ ≤ (10 ^ d - 1) + (10 ^ d - 1) * (xs.length * 10 ^ s) := by
          rw [mul_assoc]; exact Nat.add_le_add_left (Nat.mul_le_mul_left _ shift) _
        _ = _ := by ring

theorem sum_bounded {d : ℕ} {xs : List ℚ} (valid : ∀ x ∈ xs, Fits d x) :
    ∃ (c : ℤ) (s : ℕ), s ≤ d ∧ xs.sum = (c : ℚ) * 10 ^ (-(s : ℤ)) ∧ c.natAbs ≤ sumBound d xs.length := by
  obtain ⟨a, s, le, eq, size⟩ := digits valid
  exact ⟨a, s, le, eq, size.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) le)) _))⟩

theorem product_bounded {d : ℕ} {xs : List ℚ} (nonempty : xs ≠ [])
    (valid : ∀ x ∈ xs, Fits d x) :
    Fits (xs.length * d) xs.prod := by
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    obtain ⟨first, rest⟩ := List.forall_mem_cons.mp valid
    by_cases empty : xs = []
    · simpa [empty] using first
    rw [List.length_cons, Nat.succ_mul, add_comm, List.prod_cons]
    exact DecimalStorage.mul_digits first (ih empty rest)

private theorem sum_bound_succ (d k : ℕ) :
    sumBound d (k + 1) + 1 = ((10 ^ d - 1) * k + 1) * 10 ^ d := by
  have pow : 1 ≤ 10 ^ d := one_le_pow₀ (by decide)
  simp only [sumBound, Nat.add_sub_cancel]
  calc
    _ = (10 ^ d - 1) * k * 10 ^ d + (10 ^ d - 1 + 1) := by ring
    _ = _ := by rw [Nat.sub_add_cancel pow]; ring

private theorem crossing {d n : ℕ} (digits : d ≤ 76) (pos : 0 < n)
    (wide : 10 ^ 76 ≤ sumBound d n) :
    ∃ k t c : ℕ, k < n ∧ 1 ≤ t ∧ t ≤ d ∧ 10 ^ 76 ≤ c ∧ c < 10 ^ 77 ∧
      c + 1 = ((10 ^ d - 1) * k + 1) * 10 ^ t := by
  have nonzero : 1 ≤ d := by
    by_contra! h
    rw [show d = 0 by omega] at wide
    norm_num [sumBound] at wide
  have pow : 1 ≤ 10 ^ d := one_le_pow₀ (by decide)
  have one : sumBound d 1 < 10 ^ 76 := by
    have cap := Nat.pow_le_pow_right (by decide : 0 < 10) digits
    simp only [sumBound, Nat.sub_self, zero_mul, zero_add, mul_one]
    omega
  by_cases big : 38 < d
  · have two : 1 < n := by
      by_contra! h
      rw [show n = 1 by omega] at wide
      exact one.not_ge wide
    refine ⟨1, 77 - d, 10 ^ 77 - 1, two, by omega, by omega, by decide, by decide, ?_⟩
    rw [mul_one, Nat.sub_add_cancel pow, ← pow_add, Nat.add_sub_of_le (by omega)]
    decide
  have existsK : ∃ k, 10 ^ 76 ≤ sumBound d (k + 1) :=
    ⟨n - 1, by rw [Nat.sub_add_cancel pos]; exact wide⟩
  let k := Nat.find existsK
  have le : k ≤ n - 1 := Nat.find_min' existsK (by rw [Nat.sub_add_cancel pos]; exact wide)
  have low : 10 ^ 76 ≤ sumBound d (k + 1) := Nat.find_spec existsK
  have positive : 1 ≤ k := by
    by_contra! h
    rw [show k = 0 by omega] at low
    exact one.not_ge low
  have prior : sumBound d k < 10 ^ 76 := by
    have h := Nat.find_min existsK (show k - 1 < k by omega)
    rw [Nat.sub_add_cancel positive] at h
    exact lt_of_not_ge h
  have step : sumBound d (k + 1) = sumBound d k + (10 ^ d - 1) * 10 ^ d := by
    simp only [sumBound, Nat.add_sub_cancel]
    conv_lhs => rw [← Nat.sub_add_cancel positive]
    ring
  have cap : (10 ^ d - 1) * 10 ^ d ≤ 10 ^ 76 := by
    apply le_trans (Nat.mul_le_mul_right _ (Nat.sub_le (10 ^ d) 1))
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  refine ⟨k, d, sumBound d (k + 1), by omega, nonzero, le_rfl, low, by omega, ?_⟩
  exact sum_bound_succ d k

private theorem realize {d n k t c : ℕ} (copies : k < n) (le : t ≤ d)
    (eq : c + 1 = ((10 ^ d - 1) * k + 1) * 10 ^ t) :
    ∃ qs : List ℚ, qs.length = n ∧ (∀ q ∈ qs, Fits d q) ∧
      qs.sum = (c : ℚ) * 10 ^ (-(t : ℤ)) := by
  let q := 1 - (10 : ℚ) ^ (-(t : ℤ))
  let qs := q :: (List.replicate k ((10 : ℚ) ^ d - 1) ++ List.replicate (n - 1 - k) 0)
  obtain ⟨hx, hy⟩ := DecimalStorage.nines le
  have value : qs.sum = (c : ℚ) * 10 ^ (-(t : ℤ)) := by
    have cast : (c : ℚ) + 1 = ((10 ^ d - 1) * (k : ℚ) + 1) * 10 ^ t := by
      simpa only [Nat.cast_add, Nat.cast_one, Nat.cast_mul,
        Nat.cast_sub (one_le_pow₀ (by decide : (1 : ℕ) ≤ 10)), Nat.cast_pow, Nat.cast_ofNat]
        using congrArg (Nat.cast : ℕ → ℚ) eq
    simp only [qs, q, List.sum_cons, List.sum_append, List.sum_replicate, smul_zero,
      add_zero, nsmul_eq_mul, zpow_neg, zpow_natCast]
    rw [show (c : ℚ) = ((10 ^ d - 1) * (k : ℚ) + 1) * 10 ^ t - 1 from eq_sub_of_add_eq cast]
    field_simp
    ring
  refine ⟨qs, by simp only [qs, List.length_cons, List.length_append, List.length_replicate]; omega,
    ?_, value⟩
  intro r hr
  simp only [qs, List.mem_cons, List.mem_append, List.mem_replicate] at hr
  rcases hr with rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩
  · exact hy
  · exact hx
  · exact DecimalStorage.zero _

theorem attained (d : ℕ) {n : ℕ} (pos : 0 < n) :
    ∃ qs : List ℚ, qs.length = n ∧ (∀ q ∈ qs, Fits d q) ∧
      qs.sum = (sumBound d n : ℚ) * 10 ^ (-(d : ℤ)) ∧ (0 < d → ¬ 10 ∣ sumBound d n) := by
  have eq : sumBound d n + 1 = ((10 ^ d - 1) * (n - 1) + 1) * 10 ^ d := by
    simpa only [Nat.sub_add_cancel pos] using sum_bound_succ d (n - 1)
  obtain ⟨qs, len, valid, value⟩ := realize (by omega : n - 1 < n) le_rfl eq
  refine ⟨qs, len, valid, value, ?_⟩
  intro nonzero
  have tail : 10 ∣ sumBound d n + 1 := by
    rw [eq]
    exact dvd_mul_of_dvd_right (dvd_pow_self _ nonzero.ne') _
  omega

theorem sum_witness {d n : ℕ} (digits : d ≤ 76) (pos : 0 < n) (wide : 10 ^ 76 ≤ sumBound d n) :
    ∃ qs : List ℚ, qs.length = n ∧ (∀ q ∈ qs, Fits d q) ∧
      FitsStorage qs.sum ∧ ¬ Fits 76 qs.sum := by
  obtain ⟨k, t, c, copies, scale, le, low, high, eq⟩ := crossing digits pos wide
  obtain ⟨qs, len, valid, value⟩ := realize copies le eq
  have last : ¬ (10 : ℤ) ∣ (c : ℤ) := by
    have tail : 10 ∣ c + 1 := by rw [eq]; exact dvd_mul_of_dvd_right (dvd_pow_self _ (by omega)) _
    exact_mod_cast (show ¬ 10 ∣ c by omega)
  refine ⟨qs, len, valid, ⟨c, -(t : ℤ), by rw [Int.natAbs_natCast]; omega, by unfold DivisionSpec.FitsI64; omega,
      by rw [value, DivisionProof.decimalValue_eq, Int.cast_natCast]⟩, ?_⟩
  rw [value, ← Int.cast_natCast, DecimalStorage.normalized last]
  intro h
  exact low.not_gt (by simpa using h.1)

theorem sum_iff {d n : ℕ} (digits : d ≤ 76) (pos : 0 < n) :
    (∀ qs : List ℚ, qs.length = n → (∀ q ∈ qs, Fits d q) → Fits 76 qs.sum) ↔
      sumBound d n < 10 ^ 76 := by
  constructor
  · intro safe
    by_contra! wide
    obtain ⟨qs, len, valid, _, bad⟩ := sum_witness digits pos wide
    exact bad (safe qs len valid)
  · intro safe qs len valid
    obtain ⟨c, s, le, sum, small⟩ := sum_bounded valid
    rw [len] at small
    exact ⟨c, s, small.trans_lt safe, le.trans digits, sum⟩

theorem product_witness {d n : ℕ} (wide : 76 < n * d) :
    ∃ qs : List ℚ, qs.length = n ∧ (∀ q ∈ qs, Fits d q) ∧
      qs.prod = 10 ^ (-((n * d : ℕ) : ℤ)) ∧ ¬ Fits 76 qs.prod := by
  have pos : 1 ≤ d := by
    by_contra! h
    rw [show d = 0 by omega, mul_zero] at wide
    omega
  let u := (10 : ℚ) ^ (-(d : ℤ))
  have product : (List.replicate n u).prod = (10 : ℚ) ^ (-((n * d : ℕ) : ℤ)) := by
    rw [List.prod_replicate, ← zpow_natCast, show u = (10 : ℚ) ^ (-(d : ℤ)) by rfl,
      ← zpow_mul, Nat.cast_mul, neg_mul, mul_comm (d : ℤ)]
  refine ⟨List.replicate n u, List.length_replicate, ?_, product, ?_⟩
  · intro r hr
    obtain ⟨_, rfl⟩ := List.mem_replicate.mp hr
    exact ⟨1, d, lt_of_lt_of_le (by decide : (1 : ℤ).natAbs < 10 ^ 1)
      (Nat.pow_le_pow_right (by decide) pos), le_rfl, by simp [u]⟩
  · rw [product]
    intro fit
    have h := (DecimalStorage.normalized (m := 1) (t := -((n * d : ℕ) : ℤ)) (by decide) 76).mp
      (by simpa using fit)
    omega

theorem product_iff {d n : ℕ} (pos : 0 < n) :
    (∀ qs : List ℚ, qs.length = n → (∀ q ∈ qs, Fits d q) → Fits 76 qs.prod) ↔ n * d ≤ 76 := by
  constructor
  · intro safe
    by_contra! wide
    obtain ⟨qs, len, valid, _, bad⟩ := product_witness wide
    exact bad (safe qs len valid)
  · intro safe qs len valid
    have nonempty : qs ≠ [] := by intro h; simp [h] at len; omega
    exact (product_bounded nonempty valid).widen (by rwa [len])

theorem sum_orders {qs : List ℚ} (pos : 0 < qs.length) (size : qs.length ≤ 2 ^ 20)
    (valid : ∀ q ∈ qs, Fits 76 q) (machine : FitsStorage qs.sum) :
    AllOrders qs (SumReturns qs.sum) := by
  apply PublicAggregates.all_orders le_rfl (List.ne_nil_of_length_pos pos) valid
  intro x xs len values sum _
  rw [← sum] at machine ⊢
  exact PublicAggregates.sum_returns x xs (len.trans_le size) values machine

theorem product_orders {qs : List ℚ} (pos : 0 < qs.length) (size : qs.length ≤ 2 ^ 20)
    (valid : ∀ q ∈ qs, Fits 76 q) (machine : FitsStorage qs.prod) :
    AllOrders qs (ProductReturns qs.prod) := by
  apply PublicAggregates.all_orders le_rfl (List.ne_nil_of_length_pos pos) valid
  intro x xs len _ _ prod
  rw [← prod] at machine ⊢
  exact PublicAggregates.product_returns x xs (len.trans_le size) machine

theorem sum_violation {d n : ℕ} (digits : d ≤ 76) (pos : 0 < n) (size : n ≤ 2 ^ 20)
    (wide : 10 ^ 76 ≤ sumBound d n) :
    ∃ qs : List ℚ, qs.length = n ∧ (∀ q ∈ qs, Fits d q) ∧
      ¬ Fits 76 qs.sum ∧ AllOrders qs (SumReturns qs.sum) := by
  obtain ⟨qs, len, valid, machine, bad⟩ := sum_witness digits pos wide
  exact ⟨qs, len, valid, bad, sum_orders (by omega) (by omega)
    (fun q h => (valid q h).widen digits) machine⟩

theorem product_violation {d n : ℕ} (digits : d ≤ 76) (size : n ≤ 2 ^ 20) (wide : 76 < n * d) :
    ∃ qs : List ℚ, qs.length = n ∧ (∀ q ∈ qs, Fits d q) ∧
      ¬ Fits 76 qs.prod ∧ AllOrders qs (ProductReturns qs.prod) := by
  obtain ⟨qs, len, valid, prod, bad⟩ := product_witness wide
  have pos : 0 < n := Nat.pos_of_mul_pos_right (lt_trans (by decide : 0 < 76) wide)
  have room := Nat.mul_le_mul size digits
  refine ⟨qs, len, valid, bad, product_orders (by omega) (by omega)
    (fun q h => (valid q h).widen digits) ?_⟩
  exact ⟨1, -((n * d : ℕ) : ℤ), by decide, by unfold DivisionSpec.FitsI64; omega,
    by rw [prod, DivisionProof.decimalValue_eq, Int.cast_one, one_mul]⟩

theorem sum_calls_iff {d n : ℕ} (digits : d ≤ 76) (pos : 0 < n) (size : n ≤ 2 ^ 20) :
    (∀ qs : List ℚ, qs.length = n → (∀ q ∈ qs, Fits d q) →
      Fits 76 qs.sum ∧ AllOrders qs (SumReturns qs.sum)) ↔ sumBound d n < 10 ^ 76 := by
  constructor
  · exact fun ok => (sum_iff digits pos).mp (fun qs len valid => (ok qs len valid).1)
  · intro safe qs len valid
    have fit := (sum_iff digits pos).mpr safe qs len valid
    exact ⟨fit, sum_orders (by omega) (by omega) (fun q h => (valid q h).widen digits)
      (DecimalSum.machine_fits fit)⟩

theorem product_calls_iff {d n : ℕ} (digits : d ≤ 76) (pos : 0 < n) (size : n ≤ 2 ^ 20) :
    (∀ qs : List ℚ, qs.length = n → (∀ q ∈ qs, Fits d q) →
      Fits 76 qs.prod ∧ AllOrders qs (ProductReturns qs.prod)) ↔ n * d ≤ 76 := by
  constructor
  · exact fun ok => (product_iff pos).mp (fun qs len valid => (ok qs len valid).1)
  · intro safe qs len valid
    have fit := (product_iff pos).mpr safe qs len valid
    exact ⟨fit, product_orders (by omega) (by omega) (fun q h => (valid q h).widen digits)
      (DecimalSum.machine_fits fit)⟩

end Feelite.AggregatePrecision

#print axioms Feelite.DecimalStorage.nines
#print axioms Feelite.DecimalStorage.mul_digits
#print axioms Feelite.PublicAggregates.sum_returns
#print axioms Feelite.PublicAggregates.product_returns
#print axioms Feelite.PublicAggregates.all_orders
#print axioms Feelite.AggregatePrecision.sum_bounded
#print axioms Feelite.AggregatePrecision.product_bounded
#print axioms Feelite.AggregatePrecision.attained
#print axioms Feelite.AggregatePrecision.sum_witness
#print axioms Feelite.AggregatePrecision.sum_iff
#print axioms Feelite.AggregatePrecision.product_witness
#print axioms Feelite.AggregatePrecision.product_iff
#print axioms Feelite.AggregatePrecision.sum_orders
#print axioms Feelite.AggregatePrecision.product_orders
#print axioms Feelite.AggregatePrecision.sum_violation
#print axioms Feelite.AggregatePrecision.product_violation
#print axioms Feelite.AggregatePrecision.sum_calls_iff
#print axioms Feelite.AggregatePrecision.product_calls_iff
