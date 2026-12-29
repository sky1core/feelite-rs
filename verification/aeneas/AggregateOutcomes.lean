import PublicAggregates
import AggregatePublication
import MeanPrecision
import MedianSelection

namespace Feelite.AggregateOutcomes

open Aeneas Aeneas.Std RestatementView AggregateRestatement
open BoundarySpec (Span)
open DecimalStorage (Fits)
open MeanPrecision (whole fraction)
open DivisionSpec (exactValue)
open SumBandFoldSpec (total)
open RootCall.value (Value)
open RootCall.eval.builtin_aggregate (median_pair)
open feelite.number (Number WideSlots)
open feelite_decnum.fixed_division.mean_quotient (calculate)

def Rejected (span : Span) (op : Str) (xs : SumGroupsSpec.Group) (t : I32) : Prop :=
  (∃ last n, DecimalMean.Prepared xs last n) ∧
    ∀ last n, DecimalMean.Prepared xs last n →
      ∃ v r, calculate last t n = .ok (.Ok v) ∧
        exactValue v = total xs / 2 ∧ StackExtract.aggregate_from_fixed (SumLink.fixed v) = .ok r ∧
        ∀ slots : WideSlots,
          SumBoundary.publishSum slots span op (.Ok r) =
            SumBoundary.publishSum slots span op (.Err .Unrepresentable)

open DivisionSpec (FixedExactDecimal)
open SumGroupsSpec (Group kept)
open SumBandFoldSpec (zero)
open PublicAggregates (AllOrders operands SumReturns ProductReturns)
open feelite_decnum

def Value (q : ℚ) (r : BoundarySpec.SlotOutcome OperandCall.value.Value) : Prop :=
  withSlots r (fun out => ∃ n, out = .Ok (.Number n) ∧
    toRational (stored n) = q ∧
    DivisionNormalizeCanonical.Canonical (SumLink.decimal (stored n).1) ∧ BoundarySpec.Classified (stored n))

def Sum (post : feelite.feelite_decnum.fixed_exact.normalized.ExactDecimal → Prop)
    (x : FixedExactDecimal) (xs : Group) : Prop :=
  SumGroupsSpec.Contracts → MeanKernelSpec.Premises → MeanFinish.Scratch →
    (∃ ys zs gs os, SumSpanRejectionSpec.Ready (x :: xs) ys zs gs os) ∧
    ∀ ys zs gs os, SumSpanRejectionSpec.Ready (x :: xs) ys zs gs os →
      let live := kept os
      DecimalSum.Success (total (x :: xs)) zs live ∧
      ∀ last, SumAcrossBandsSpec.Run (live.headD zero) live.tail last →
        ∃ v, wide.mean.store_sum last = .ok (.Ok v) ∧
          ∃ d, StackExtract.aggregate_from_fixed (SumLink.fixed v) = .ok d ∧ post d

def Product (post : feelite.feelite_decnum.fixed_exact.normalized.ExactDecimal → Prop)
    (x : FixedExactDecimal) (xs : Group) : Prop :=
  ExactProductSpec.Premises →
    ∃ v, ExactProductControl.fixedProduct x xs = .ok (.Ok v) ∧
      ∃ d, StackExtract.aggregate_from_fixed (SumLink.fixed v) = .ok d ∧ post d

def Publishes (span : Span) (op : Str) (q : ℚ)
    (v : feelite.feelite_decnum.fixed_exact.normalized.ExactDecimal) : Prop :=
  ∀ slots, ValidSlots slots → (¬ SelectsNarrow (toFixed v) → StoreValue) →
    Run (NumberStorageSpec.StorageReturnsAt slots v) (SumBoundary.publishSum slots span op (.Ok v))
      (fun out => Value q (.ok out))

def PublishesNarrow (span : Span) (op : Str) (q : ℚ)
    (v : feelite.feelite_decnum.fixed_exact.normalized.ExactDecimal) : Prop :=
  ∀ slots, ValidSlots slots → Value q (SumBoundary.publishSum slots span op (.Ok v))

private theorem narrow_integer (v : feelite.feelite_decnum.fixed_exact.normalized.FixedExactDecimal)
    (n : ℕ) (size : n < 2 ^ 128) (valueEq : exactValue (SumLink.decimal v) = n)
    (canonical : DivisionNormalizeCanonical.Canonical (SumLink.decimal v)) : SelectsNarrow v := by
  let c := DivisionSpec.coefficientValue v.coefficient
  let m : ℤ := if v.negative then -(c : ℤ) else (c : ℤ)
  have valueForm : (m : ℚ) * (10 : ℚ) ^ v.exponent.val = n := by
    rw [← valueEq]
    exact (DivisionProof.decimalValue_eq _ _).symm
  obtain ⟨a, b, u, w, shape⟩ := List.length_eq_four.mp v.coefficient.property
  have coeff : c = a.val + 2 ^ 64 * (b.val + 2 ^ 64 * (u.val + 2 ^ 64 * w.val)) := by
    simp [c, DivisionSpec.coefficientValue, shape]
  have bounds (hc : c < 2 ^ 128) : u = 0#u64 ∧ w = 0#u64 := by
    rw [coeff] at hc
    exact ⟨UScalar.eq_of_val_eq (by change u.val = 0; omega),
      UScalar.eq_of_val_eq (by change w.val = 0; omega)⟩
  by_cases zero : c = 0
  · have ⟨u0, w0⟩ := bounds (by rw [zero]; decide)
    obtain ⟨e, _⟩ := canonical.zero zero
    change v.exponent.val = 0 at e
    simp [SelectsNarrow, shape, u0, w0, e]
  · have nonneg : 0 ≤ v.exponent.val := by
      by_contra! negative
      obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ -v.exponent.val by omega)
      have e : v.exponent.val = -(k : ℤ) := by omega
      have pos : 0 < k := by omega
      rw [e, zpow_neg, zpow_natCast, ← div_eq_mul_inv] at valueForm
      have qeq := (div_eq_iff (pow_ne_zero _ (by norm_num : (10 : ℚ) ≠ 0))).mp valueForm
      have eq : m = (n : ℤ) * 10 ^ k := by exact_mod_cast qeq
      have div : (10 : ℤ) ∣ m := by
        rw [eq, ← Nat.succ_pred_eq_of_pos pos, pow_succ, ← mul_assoc, mul_comm _ (10 : ℤ)]
        exact dvd_mul_right _ _
      exact canonical.reduced zero (by change v.exponent.val ≠ _; omega) div
    obtain ⟨k, exp⟩ := Int.eq_ofNat_of_zero_le nonneg
    rw [exp, zpow_natCast] at valueForm
    have powPos : (0 : ℚ) < 10 ^ k := by positivity
    have positive : 0 < m := by
      have notZero : m ≠ 0 := by unfold m; split <;> omega
      by_contra! impossible
      have neg := mul_neg_of_neg_of_pos (show (m : ℚ) < 0 by exact_mod_cast lt_of_le_of_ne impossible notZero) powPos
      rw [valueForm] at neg
      exact (not_lt_of_ge (by positivity : (0 : ℚ) ≤ n)) neg
    have mEq : m = c := by
      by_cases sign : v.negative = true
      · simp [m, sign] at positive
        omega
      · simp [m, sign]
    have mulEq : c * 10 ^ k = n := by rw [mEq] at valueForm; exact_mod_cast valueForm
    have cPos : 0 < c := Nat.pos_of_ne_zero zero
    have cSmall : c < 2 ^ 128 := by
      have le : c ≤ c * 10 ^ k := Nat.le_mul_of_pos_right _ (by positivity)
      omega
    have kSmall : k < 128 := by
      by_contra! large
      have a : 2 ^ 128 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) large
      have b : 2 ^ k ≤ 10 ^ k := Nat.pow_le_pow_left (by decide) _
      have d : 10 ^ k ≤ c * 10 ^ k := Nat.le_mul_of_pos_left _ cPos
      omega
    obtain ⟨u0, w0⟩ := bounds cSmall
    refine ⟨by simp [shape, u0], by simp [shape, w0], by omega, by omega⟩

private theorem sum {x : FixedExactDecimal} {xs : Group}
    {post : feelite.feelite_decnum.fixed_exact.normalized.ExactDecimal → Prop}
    (kernel : SumReturns (total (x :: xs)) x xs)
    (publish : ∀ d, SumBoundary.StoredView (total (x :: xs)) (.Ok d) → post d) : Sum post x xs := by
  intro groups p view
  obtain ⟨possible, all⟩ := kernel groups p view
  refine ⟨possible, ?_⟩
  intro ys zs gs os ready
  have successful := all ys zs gs os ready
  refine ⟨successful, ?_⟩
  intro last run
  obtain ⟨v, call, eq, canonical⟩ := successful.2.2.2 last run
  exact ⟨v, call, AggregatePublication.for_stored _
    (.Ok (.Wide v)) ⟨eq, canonical⟩
    (fun | .Ok d => post d | .Err _ => False)
    (fun
      | .Ok d, h => publish d h
      | .Err _, h => False.elim (h ((DivisionProof.stored_iff_fits _).mp ⟨v, eq⟩)))⟩

private theorem product {x : FixedExactDecimal} {xs : Group}
    {post : feelite.feelite_decnum.fixed_exact.normalized.ExactDecimal → Prop}
    (kernel : ProductReturns ((x :: xs).map exactValue).prod x xs)
    (publish : ∀ d, SumBoundary.StoredView ((x :: xs).map exactValue).prod (.Ok d) → post d) :
    Product post x xs := by
  intro p
  obtain ⟨v, call, eq, canonical⟩ := kernel p
  exact ⟨v, call, AggregatePublication.for_stored _
    (.Ok (.Wide v)) ⟨eq, canonical⟩
    (fun | .Ok d => post d | .Err _ => False)
    (fun
      | .Ok d, h => publish d h
      | .Err _, h => False.elim (h ((DivisionProof.stored_iff_fits _).mp ⟨v, eq⟩)))⟩

private theorem publishes (lib : NumberStorageSpec.ExactStoreContracts PublicClassificationPremises.Contracts)
    (span : Span) (op : Str) (q : ℚ) (d : feelite.feelite_decnum.fixed_exact.normalized.ExactDecimal)
    (h : SumBoundary.StoredView q (.Ok d)) (fit : Fits 76 q) : Publishes span op q d := by
  intro slots valid content
  obtain ⟨_, run⟩ := (AggregatePublication.stored lib slots span op q (.Ok d) h).2
    fit valid (fun x eq => by cases eq; exact content)
  refine ⟨?_, fun returns => run.2 (fun x eq => by cases eq; exact returns)⟩
  rintro ⟨result, next⟩ call
  obtain ⟨validNext, n, stored, value, classified, canonical⟩ := run.1 _ call
  exact ⟨result, next, rfl, validNext, n, stored, value, canonical, classified⟩

theorem at_most_two :
  NumberStorageSpec.ExactStoreContracts PublicClassificationPremises.Contracts →
  ∀ (span : Span) (x : FixedExactDecimal) (xs : Group), (x :: xs).length ≤ 2 →
    (∀ a ∈ x :: xs, Fits 38 (exactValue a)) →
    Sum (Publishes span (toStr "sum") (total (x :: xs))) x xs ∧
    Product (Publishes span (toStr "product") ((x :: xs).map exactValue).prod) x xs := by
  intro lib span x xs size valid
  obtain ⟨fits, fits', add, mul⟩ := PublicAggregates.at_most_two x xs size valid
  exact ⟨sum add (fun d h => publishes lib span (toStr "sum") _ d h fits),
    product mul (fun d h => publishes lib span (toStr "product") _ d h fits')⟩

theorem restored :
  NumberStorageSpec.ExactStoreContracts PublicClassificationPremises.Contracts →
  ∀ (span : Span) (k : ℕ), k + 4 ≤ 2 ^ 20 →
    AllOrders (-(5 * 10 ^ (-38 : ℤ)) :: operands k)
      (Sum (PublishesNarrow span (toStr "sum") (10 ^ 38 + k))) ∧
    AllOrders (0 :: operands k) (Product (PublishesNarrow span (toStr "product") 0)) := by
  intro lib span k size
  obtain ⟨eq, fits, _, ⟨existsSum, sums⟩, existsProduct, products⟩ :=
    PublicAggregates.restored k size
  have publish (q : ℕ) (small : q < 2 ^ 128) (fit : Fits 76 (q : ℚ))
      (op : Str) (d : feelite.feelite_decnum.fixed_exact.normalized.ExactDecimal)
      (stored : SumBoundary.StoredView (q : ℚ) (.Ok d)) : PublishesNarrow span op (q : ℚ) d := by
    intro slots valid
    have facts : exactValue (SumLink.decimal (toFixed d)) = q ∧
      DivisionNormalizeCanonical.Canonical (SumLink.decimal (toFixed d)) := stored
    have narrow := narrow_integer _ q small facts.1 facts.2
    have run := publishes lib span op (q : ℚ) d stored fit slots valid (fun impossible => False.elim (impossible narrow))
    obtain ⟨out, call⟩ := run.2 (.inl narrow)
    rw [call]
    exact run.1 out call
  refine ⟨⟨existsSum, ?_⟩, existsProduct, ?_⟩
  · intro x xs perm
    have same : total (x :: xs) = 10 ^ 38 + (k : ℚ) := perm.sum_eq.trans eq
    have add := sums x xs perm
    rw [← same] at add
    apply sum add
    intro d h
    rw [same] at h
    have casts : ((10 ^ 38 + k : ℕ) : ℚ) = 10 ^ 38 + k := by norm_num
    have fitsN : Fits 76 (((10 ^ 38 + k : ℕ) : ℚ)) := by rwa [casts]
    rw [← casts] at h ⊢
    exact publish _ (by omega) fitsN (toStr "sum") d h
  · intro x xs perm
    have same : ((x :: xs).map exactValue).prod = 0 := by rw [perm.prod_eq]; simp
    have mul := products x xs perm
    rw [← same] at mul
    apply product mul
    intro d h
    rw [same] at h
    exact publish 0 (by decide) (DecimalStorage.zero 76) (toStr "product") d h

theorem three_or_more :
  NumberStorageSpec.ExactStoreContracts PublicClassificationPremises.Contracts →
  ∀ (span : Span) (n : ℕ), 3 ≤ n → n ≤ 2 ^ 20 →
    let qs := operands (n - 3)
    let rejected := fun op v =>
      ∀ slots,
        SumBoundary.publishSum slots span op (.Ok v) =
          SumBoundary.publishSum slots span op (.Err .Unrepresentable)
    qs.length = n ∧ (∀ q ∈ qs, Fits 38 q) ∧
    AllOrders qs (fun x xs => Sum (rejected (toStr "sum")) x xs ∧ Product (rejected (toStr "product")) x xs) := by
  intro lib span n min size
  obtain ⟨len, valid, badSum, badProduct, existsInput, all⟩ :=
    PublicAggregates.three_or_more n min size
  refine ⟨len, valid, existsInput, ?_⟩
  intro x xs perm
  obtain ⟨add, mul⟩ := all x xs perm
  refine ⟨sum add ?_, product mul ?_⟩
  · intro d h slots
    exact (AggregatePublication.stored lib slots span (toStr "sum") _ (.Ok d) h).1
      (by rwa [total, perm.sum_eq])
  · intro d h slots
    exact (AggregatePublication.stored lib slots span (toStr "product") _ (.Ok d) h).1
      (by rwa [perm.prod_eq])

theorem mean_median :
  NumberStorageSpec.ExactStoreContracts PublicClassificationPremises.Contracts → SumGroupsSpec.Contracts → MeanKernelSpec.Premises → MeanFinish.Scratch →
  DivisionLimbQuotientNarrow.IterCmpPremise →
  ∀ (span : Span) {d s : ℕ}, d ≤ 76 → s ≤ 38 → 76 < d + s →
    ∀ (t : I32), t.val = -(s : ℤ) →
      (∃ group : SumGroupsSpec.Group, (group.map exactValue).Perm [whole d, fraction d] ∧
          ∀ xs : SumGroupsSpec.Group, (xs.map exactValue).Perm [whole d, fraction d] →
            Rejected span (toStr "mean") xs t) ∧
      (MedianPair.SelectionContracts → MedianPair.LeftMax →
        ∃ (xs : Slice RootCall.value.Value) (high low : Number) (h l : StoredValue),
          NumericSlice xs [low, high] ∧ IsNarrow low ∧ IsNarrow high ∧
          [toRational l, toRational h].Perm [whole d, fraction d] ∧
          [toRational l, toRational h].Perm [fraction d, whole d] ∧ toRational l ≤ toRational h ∧
          FullyClassified h ∧ FullyClassified l ∧ toRational h = whole d ∧ toRational l = fraction d ∧
          ReadPair high (some low) h (some l) ∧ median_pair xs = .ok (high, some low) ∧
          Rejected span (toStr "median") [SumLink.decimal l.1, SumLink.decimal h.1] t) := by
  intro lib groups p view cmp span d s digits hs wide t scale
  have rejected (op : Str) {xs : Group} (outside : MeanPrecision.Outside xs t) : Rejected span op xs t := by
    refine ⟨outside.1, ?_⟩
    intro last n ready
    obtain ⟨v, call, exactMean, canonical, tooLong⟩ := outside.2 last n ready
    have converted := AggregatePublication.for_stored (total xs / 2) (.Ok (.Wide v))
      ⟨exactMean, canonical⟩
      (fun
        | .Ok d => ∀ slots, SumBoundary.publishSum slots span op (.Ok d) =
            SumBoundary.publishSum slots span op (.Err .Unrepresentable)
        | .Err _ => False)
      (fun answer h => by
        cases answer with
        | Ok d =>
          exact fun slots => (AggregatePublication.stored lib slots span op _ (.Ok d) h).1
            (by rwa [← exactMean])
        | Err e =>
          cases e
          exact False.elim (h ((DivisionProof.stored_iff_fits _).mp ⟨v, exactMean⟩)))
    obtain ⟨d, converted, published⟩ := converted
    exact ⟨v, d, call, exactMean, converted, published⟩
  obtain ⟨fitsH, fitsL, _⟩ := MeanPrecision.pair digits hs wide
  obtain ⟨h, hEq⟩ := (DivisionProof.stored_iff_fits _).mpr (DecimalSum.machine_fits (fitsH.widen digits))
  obtain ⟨l, lEq⟩ := (DivisionProof.stored_iff_fits _).mpr (DecimalSum.machine_fits (fitsL.widen digits))
  refine ⟨⟨[h, l], by simp [hEq, lEq], fun xs values =>
    rejected (toStr "mean") (MeanPrecision.outside groups p view cmp digits hs wide t scale xs values)⟩, ?_⟩
  intro selection left
  obtain ⟨xs, high, low, h, l, numeric, narrowL, narrowH, perm, perm', order, classH, classL,
    eqH, eqL, fields, call, result⟩ :=
    MeanPrecision.median_outside groups p view cmp (lib.1 (SumLink.fixed h)).classification selection left digits hs wide t scale
  exact ⟨xs, high, low, h, l, numeric, narrowL, narrowH, perm, perm', order, classH, classL,
    eqH, eqL, fields, call, rejected (toStr "median") result⟩

end Feelite.AggregateOutcomes

#print axioms Feelite.AggregateOutcomes.at_most_two
#print axioms Feelite.AggregateOutcomes.three_or_more
#print axioms Feelite.AggregateOutcomes.restored
#print axioms Feelite.AggregateOutcomes.mean_median
