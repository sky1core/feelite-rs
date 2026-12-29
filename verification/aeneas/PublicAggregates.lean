import DecimalAggregate

namespace Feelite.PublicAggregates

open Aeneas Aeneas.Std
open DecimalStorage (Fits)
open SumBandFoldSpec (total)
open SumGroupsSpec (Group kept)
open DivisionSpec (FixedExactDecimal exactValue FitsStorage)
open DivisionNormalizeCanonical (Canonical)

def SumReturns (q : ℚ) (x : FixedExactDecimal) (xs : Group) : Prop :=
  SumGroupsSpec.Contracts → MeanKernelSpec.Premises → MeanFinish.Scratch →
    (∃ ys zs gs os, SumSpanRejectionSpec.Ready (x :: xs) ys zs gs os) ∧
    ∀ ys zs gs os, SumSpanRejectionSpec.Ready (x :: xs) ys zs gs os →
      DecimalSum.Success q zs (kept os)

def ProductReturns (q : ℚ) (x : FixedExactDecimal) (xs : Group) : Prop :=
  ExactProductSpec.Premises →
    ∃ v, ExactProductControl.fixedProduct x xs = .ok (.Ok v) ∧ exactValue v = q ∧ Canonical v

def KernelResults (x : FixedExactDecimal) (xs : Group) : Prop :=
  SumReturns (total (x :: xs)) x xs ∧ ProductReturns ((x :: xs).map exactValue).prod x xs

theorem sum_returns (x : FixedExactDecimal) (xs : Group) (size : (x :: xs).length ≤ 2 ^ 20)
    (valid : ∀ a ∈ x :: xs, Fits 76 (exactValue a)) (sum : FitsStorage (total (x :: xs))) :
    SumReturns (total (x :: xs)) x xs := by
  intro groups mean view
  obtain ⟨ready, paths⟩ := DecimalSum.paths groups mean view (x :: xs) size valid
  exact ⟨ready, fun ys zs gs os h => DecimalSum.machine_success _ _ _ (paths ys zs gs os h) sum⟩

theorem product_returns (x : FixedExactDecimal) (xs : Group) (size : (x :: xs).length ≤ 2 ^ 20)
    (product : FitsStorage ((x :: xs).map exactValue).prod) :
    ProductReturns ((x :: xs).map exactValue).prod x xs := by
  intro mul
  have len : xs.length < 2 ^ 63 := by simp only [List.length_cons] at size; omega
  obtain ⟨r, call, ok⟩ := ExactProduct.statement mul x xs len
  cases r with
  | Err e =>
    cases e
    exact False.elim (ok product)
  | Ok v => exact ⟨v, call, ok⟩

private theorem results (x : FixedExactDecimal) (xs : Group)
    (size : (x :: xs).length ≤ 2 ^ 20)
    (valid : ∀ a ∈ x :: xs, Fits 38 (exactValue a))
    (sum : FitsStorage (total (x :: xs)))
    (product : FitsStorage ((x :: xs).map exactValue).prod) : KernelResults x xs :=
  ⟨sum_returns x xs size (fun a ha => (valid a ha).widen (by decide)) sum,
    product_returns x xs size product⟩

theorem at_most_two (x : FixedExactDecimal) (xs : Group) (size : (x :: xs).length ≤ 2)
    (valid : ∀ a ∈ x :: xs, Fits 38 (exactValue a)) :
    Fits 76 (total (x :: xs)) ∧ Fits 76 ((x :: xs).map exactValue).prod ∧
      KernelResults x xs := by
  have fits : Fits 76 (total (x :: xs)) ∧ Fits 76 ((x :: xs).map exactValue).prod := by
    have hx := valid x List.mem_cons_self
    rcases xs with _ | ⟨y, _ | ⟨z, zs⟩⟩
    · simpa [total] using And.intro (hx.widen (by decide : 38 ≤ 76)) (hx.widen (by decide : 38 ≤ 76))
    · have hy := valid y (by simp)
      simpa [total] using And.intro (DecimalStorage.add hx hy) (DecimalStorage.mul hx hy)
    · simp at size
  exact ⟨fits.1, fits.2, results x xs (by omega) valid
    (DecimalSum.machine_fits fits.1) (DecimalSum.machine_fits fits.2)⟩

private theorem represent (qs : List ℚ) (valid : ∀ q ∈ qs, Fits 76 q) :
    ∃ xs : Group, xs.map exactValue = qs := by
  induction qs with
  | nil => exact ⟨[], rfl⟩
  | cons q qs ih =>
    obtain ⟨h, rest⟩ := List.forall_mem_cons.mp valid
    obtain ⟨x, hx⟩ := (DivisionProof.stored_iff_fits q).mpr (DecimalSum.machine_fits h)
    obtain ⟨xs, eq⟩ := ih rest
    exact ⟨x :: xs, by rw [List.map_cons, hx, eq]⟩

def AllOrders (qs : List ℚ) (property : FixedExactDecimal → Group → Prop) : Prop :=
  (∃ x xs, (x :: xs).map exactValue = qs) ∧
  ∀ (x : FixedExactDecimal) (xs : Group), ((x :: xs).map exactValue).Perm qs → property x xs

theorem all_orders {d : ℕ} (digits : d ≤ 76) {qs : List ℚ} {property : FixedExactDecimal → Group → Prop}
    (pos : qs ≠ []) (valid : ∀ q ∈ qs, Fits d q)
    (each : ∀ (x : FixedExactDecimal) (xs : Group), (x :: xs).length = qs.length →
      (∀ a ∈ x :: xs, Fits d (exactValue a)) → total (x :: xs) = qs.sum →
      ((x :: xs).map exactValue).prod = qs.prod → property x xs) :
    AllOrders qs property := by
  constructor
  · obtain ⟨xs, eq⟩ := represent qs (fun q h => (valid q h).widen digits)
    cases xs with
    | nil => exact False.elim (pos eq.symm)
    | cons x xs => exact ⟨x, xs, eq⟩
  · intro x xs perm
    exact each x xs (by simpa using perm.length_eq)
      (fun t ht => valid _ (perm.mem_iff.mp (List.mem_map_of_mem ht))) perm.sum_eq perm.prod_eq

def operands (k : ℕ) : List ℚ :=
  (5 * 10 ^ 37 - 1) :: (5 * 10 ^ 37 + 1) :: (5 * 10 ^ (-38 : ℤ)) ::
    List.replicate k 1

private theorem inputs_public (k : ℕ) : ∀ q ∈ operands k, Fits 38 q := by
  intro q h
  simp only [operands, List.mem_cons, List.mem_replicate] at h
  rcases h with rfl | rfl | rfl | ⟨_, rfl⟩
  · exact ⟨5 * 10 ^ 37 - 1, 0, by decide, by decide, by norm_num⟩
  · exact ⟨5 * 10 ^ 37 + 1, 0, by decide, by decide, by norm_num⟩
  · exact ⟨5, 38, by decide, by decide, by norm_num⟩
  · exact ⟨1, 0, by decide, by decide, by norm_num⟩

private theorem add_copies (a b c : ℚ) (k : ℕ) :
    (a :: b :: c :: List.replicate k 1).sum = a + b + k + c := by
  simp only [List.sum_cons, List.sum_replicate, nsmul_eq_mul, mul_one]
  ring

private theorem sum_expanded (k : ℕ) :
    (operands k).sum = ((10 : ℚ) ^ 38 + k) + 5 * 10 ^ (-38 : ℤ) := by
  have pair : (5 * 10 ^ 37 - 1 : ℚ) + (5 * 10 ^ 37 + 1) = 10 ^ 38 := by norm_num
  rw [operands, add_copies, pair]

def Normalized (digits scale : ℕ) (q : ℚ) : Prop :=
  ∃ c : ℤ, 10 ^ (digits - 1) ≤ c.natAbs ∧ c.natAbs < 10 ^ digits ∧
    ¬ (10 : ℤ) ∣ c ∧ q = (c : ℚ) * 10 ^ (-(scale : ℤ))

private theorem sum_digits (k : ℕ) (hk : k ≤ 2 ^ 20) : Normalized 77 38 (operands k).sum := by
  let m : ℤ := 10 ^ 76 + k * 10 ^ 38 + 5
  have eq : (operands k).sum = (m : ℚ) * 10 ^ (-38 : ℤ) := by
    have scaled : (10 : ℚ) ^ 76 * 10 ^ (-38 : ℤ) = 10 ^ 38 := by norm_num
    have unit : (10 : ℚ) ^ 38 * 10 ^ (-38 : ℤ) = 1 := by norm_num
    rw [sum_expanded]
    simp only [m, Int.cast_add, Int.cast_pow, Int.cast_ofNat, Int.cast_mul, Int.cast_natCast]
    rw [add_mul, add_mul, scaled, mul_assoc, unit, mul_one]
  refine ⟨m, ?_, ?_, ?_, eq⟩ <;> unfold m <;> norm_num <;> omega

private theorem product_digits (k : ℕ) : Normalized 77 38 (operands k).prod := by
  let m : ℤ := 5 * (25 * 10 ^ 74 - 1)
  have eq : (operands k).prod = (m : ℚ) * 10 ^ (-38 : ℤ) := by
    simp only [operands, List.prod_cons, List.prod_replicate, one_pow, mul_one]
    norm_num [m]
  exact ⟨m, by decide, by decide, by decide, eq⟩

theorem significant_digits (k : ℕ) (size : k + 3 ≤ 2 ^ 20) :
    Normalized 77 38 (operands k).sum ∧ Normalized 77 38 (operands k).prod :=
  ⟨sum_digits k (by omega), product_digits k⟩

private theorem Normalized.excess {q : ℚ} (h : Normalized 77 38 q) :
    FitsStorage q ∧ ¬ Fits 76 q := by
  obtain ⟨m, long, small, last, rfl⟩ := h
  refine ⟨⟨m, -38, small.trans (by decide), by unfold DivisionSpec.FitsI64; decide,
    DivisionProof.decimalValue_eq _ _⟩, ?_⟩
  rw [DecimalStorage.normalized last]
  exact fun fits => Nat.not_lt.mpr long fits.1

theorem three_or_more (n : ℕ) (min : 3 ≤ n) (size : n ≤ 2 ^ 20) :
    let qs := operands (n - 3)
    qs.length = n ∧ (∀ q ∈ qs, Fits 38 q) ∧ ¬ Fits 76 qs.sum ∧ ¬ Fits 76 qs.prod ∧
      AllOrders qs KernelResults := by
  let k := n - 3
  let qs := operands k
  have len : qs.length = n := by simp [qs, operands, k]; omega
  have valid := inputs_public k
  obtain ⟨hsum, hprod⟩ := significant_digits k (by unfold k; omega)
  have sum := hsum.excess
  have product := hprod.excess
  refine ⟨len, valid, sum.2, product.2, all_orders (by decide : 38 ≤ 76) (by simp [operands]) valid ?_⟩
  intro x xs count allowed hs hp
  exact results x xs (count.le.trans (len.le.trans size)) allowed (hs.symm ▸ sum.1) (hp.symm ▸ product.1)

theorem restored (k : ℕ) (size : k + 4 ≤ 2 ^ 20) :
    let sums := -(5 * 10 ^ (-38 : ℤ)) :: operands k
    let products := 0 :: operands k
    let q : ℚ := 10 ^ 38 + k
    sums.sum = q ∧ Fits 76 q ∧ products.prod = 0 ∧
    AllOrders sums (SumReturns q) ∧ AllOrders products (ProductReturns 0) := by
  intro sums products q
  have valid := inputs_public k
  have eq : sums.sum = q := by
    unfold sums
    rw [List.sum_cons, sum_expanded, add_comm, add_neg_cancel_right]
  have fits : Fits 76 q := by
    refine ⟨10 ^ 38 + k, 0, by omega, by decide, ?_⟩
    norm_num [q]
  have zero : products.prod = 0 := by simp [products]
  refine ⟨eq, fits, zero, ?_, ?_⟩
  · have ok : ∀ t ∈ sums, Fits 38 t :=
      List.forall_mem_cons.mpr ⟨DecimalStorage.neg ⟨5, 38, by decide, by decide, by norm_num⟩, valid⟩
    refine all_orders (by decide : 38 ≤ 76) (List.cons_ne_nil _ _) ok ?_
    intro x xs count allowed value _ groups mean view
    have le : (x :: xs).length ≤ 2 ^ 20 := by
      rw [count]
      simpa only [sums, operands, List.length_cons, List.length_replicate] using size
    have sum := DecimalSum.sum groups mean view (x :: xs) (List.cons_ne_nil _ _) le
      (fun a ha => (allowed a ha).widen (by decide)) ((value.trans eq).symm ▸ fits)
    rw [value, eq] at sum
    exact sum
  · have ok : ∀ t ∈ products, Fits 38 t :=
      List.forall_mem_cons.mpr ⟨DecimalStorage.zero 38, valid⟩
    refine all_orders (by decide : 38 ≤ 76) (List.cons_ne_nil _ _) ok ?_
    intro x xs count _ _ value mul
    simp only [List.length_cons, products, operands, List.length_replicate] at count
    have prod := DecimalAggregate.product mul x xs (by omega)
      ((value.trans zero).symm ▸ DecimalStorage.zero 76)
    rwa [value, zero] at prod

#print axioms at_most_two
#print axioms significant_digits
#print axioms three_or_more
#print axioms restored

end Feelite.PublicAggregates
