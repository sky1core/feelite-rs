import VariancePreparation
import AggregateArithmetic
import OrderedTraversal
import DecimalClassificationProved
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace Feelite.RepeatedSample

open Aeneas Aeneas.Std
open DivisionSpec (FixedExactDecimal coefficientValue exactValue)
open SampleVarianceMomentSpec (variance total squares nonzero)
open DecimalStorage (Fits)
open VariancePreparation (raw evaluate)
open DecimalRootCaller (Mapped Classified PublicationReturns)
open RestatementView (stored IsNarrow WideReads ValidSlots SelectsNarrow StoreValue Run)
open feelite.number (WideSlots)
open VarianceCalculate (Iteration each)
open VarianceWords (Combine)
open RootCall.feelite_decnum.wide.mean.limb_workspace (combine_ordered)
open RootCall.number (Number)
open RootCall.eval.builtin_aggregate.variance (Plan)
open RootCall.diagnostic (Span)
open feelite_decnum

private theorem sum_replicate (a : ℚ) (m : ℕ) :
    (List.replicate m a).sum = (m : ℚ) * a := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.replicate_succ, List.sum_cons, ih, Nat.cast_succ]
    ring

theorem moments {xs : List FixedExactDecimal} {a b : ℚ} {m : ℕ}
    (perm : (xs.map exactValue).Perm (b :: List.replicate m a)) :
    xs.length = m + 1 ∧ total xs = b + (m : ℚ) * a ∧
      squares xs = b ^ 2 + (m : ℚ) * a ^ 2 := by
  have len := perm.length_eq
  have hsum := perm.sum_eq
  have hsq := (perm.map fun q : ℚ => q ^ 2).sum_eq
  refine ⟨?_, ?_, ?_⟩
  · simpa using len
  · simpa [total, sum_replicate] using hsum
  · simpa [squares, List.map_map, Function.comp_def, sum_replicate] using hsq

theorem variance_eq {xs : List FixedExactDecimal} {a b : ℚ} {m : ℕ}
    (hm : 0 < m) (perm : (xs.map exactValue).Perm (b :: List.replicate m a)) :
    variance xs = (b - a) ^ 2 / (xs.length : ℚ) := by
  obtain ⟨len, sum, sq⟩ := moments perm
  have nz : (m : ℚ) ≠ 0 := by exact_mod_cast hm.ne'
  have ns : (m : ℚ) + 1 ≠ 0 := by positivity
  unfold variance
  rw [sum, sq, len, show m + 1 - 1 = m by omega, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  field_simp [nz, ns]; ring

private theorem nonzero_value (x : FixedExactDecimal) :
    coefficientValue x.coefficient ≠ 0 ↔ exactValue x ≠ 0 := by
  unfold exactValue DivisionSpec.decimalValue
  have hpow : (10 : ℚ) ^ x.exponent.val ≠ 0 := zpow_ne_zero _ (by norm_num)
  split <;> simp [hpow]

theorem zero_filter_moments (xs : List FixedExactDecimal) :
    total (nonzero xs) = total xs ∧ squares (nonzero xs) = squares xs := by
  induction xs with
  | nil => simp [nonzero, total, squares]
  | cons x xs ih =>
    by_cases h : coefficientValue x.coefficient = 0
    · have hz : exactValue x = 0 := by
        by_contra hn
        exact ((nonzero_value x).mpr hn) h
      simpa [nonzero, h, hz, total, squares] using ih
    · have keep : nonzero (x :: xs) = x :: nonzero xs := by simp [nonzero, h]
      rw [keep]
      exact ⟨by simpa only [total, List.map_cons, List.sum_cons] using
          congrArg (exactValue x + ·) ih.1,
        by simpa only [squares, List.map_cons, List.sum_cons] using
          congrArg (exactValue x ^ 2 + ·) ih.2⟩

theorem perfect_sample_square {xs : List FixedExactDecimal} {a b : ℚ} {m k : ℕ}
    (hm : 0 < m) (count : xs.length = k ^ 2)
    (perm : (xs.map exactValue).Perm (b :: List.replicate m a)) :
    variance xs = (|b - a| / (k : ℚ)) ^ 2 := by
  rw [variance_eq hm perm, count, Nat.cast_pow, div_pow, sq_abs]

theorem finite_of_decimal_root {x y w z : ℕ} {q : ℚ} (hy : 0 < y) (hq : q ≠ 0)
    (root : (x : ℚ) / (y : ℚ) * q ^ 2 =
      ((w : ℚ) / (10 : ℚ) ^ z * q) ^ 2) : SquareRootStorageDecisionSpec.FiniteRoot x y := by
  have hyq : (y : ℚ) ≠ 0 := by exact_mod_cast hy.ne'
  have ht : (10 : ℚ) ^ z ≠ 0 := pow_ne_zero _ (by norm_num)
  have eq : (x : ℚ) / (y : ℚ) = ((w : ℚ) / (10 : ℚ) ^ z) ^ 2 := by
    apply mul_right_cancel₀ (pow_ne_zero 2 hq)
    simpa only [mul_pow] using root
  have cross : (x : ℚ) * ((10 : ℚ) ^ z) ^ 2 = (y : ℚ) * (w : ℚ) ^ 2 := by
    rw [div_pow] at eq
    field_simp [hyq, ht] at eq
    exact eq
  refine ⟨z, w, ?_⟩
  exact_mod_cast cross

theorem prepared_count (a : SampleRatioLeaves.Arithmetic)
    {input : Slice Number} (two : 2 ≤ input.val.length) (size : input.val.length ≤ 2 ^ 20)
    (valid : ∀ x ∈ raw input, Fits 76 (exactValue x))
    (reads : (∀ x ∈ input.val, IsNarrow x) ∨ WideReads) {first odd : ℚ} {m : ℕ}
    (perm : ((raw input).map exactValue).Perm (odd :: List.replicate m first)) :
    ∃ (p : Plan) (d : U64), VariancePreparation.prepare input = .ok p ∧
      VarianceCaller.Prepared (raw input) p d ∧
      (∃ ys, SumGroupsSpec.Converted (raw input) ys ∧ p.values.val = nonzero ys) ∧
      p.samples.val = m + 1 ∧ d.val = (m + 1) * m := by
  obtain ⟨p, d, run, ready⟩ := VariancePreparation.prepared a two size valid reads
  obtain ⟨ys, conv, filtered, _, _⟩ := ready.inputs
  have len := (moments perm).1
  exact ⟨p, d, run, ready, ⟨ys, conv, filtered⟩, ready.samples.trans len,
    by rw [ready.count, len, show m + 1 - 1 = m by omega]⟩

theorem sample (base : AggregateArithmetic.Calls)
    (storage : PublicClassificationPremises.StorageContracts DecimalClassificationProved.Calls True) (mac : MulCarryContract)
    (iter : Iteration each) (span : Span)
    (scale : DecimalScale) (hs : scale.val ≤ 38) (slots : WideSlots)
    (slotsValid : ValidSlots slots) {input : Slice Number}
    (two : 2 ≤ input.val.length) (size : input.val.length ≤ 2 ^ 20)
    (valid : ∀ x ∈ raw input, Fits 76 (exactValue x))
    (reads : (∀ x ∈ input.val, IsNarrow x) ∨ WideReads) {first odd : ℚ} {m : ℕ}
    (perm : ((raw input).map exactValue).Perm (odd :: List.replicate m first)) :
    (raw input).length = m + 1 ∧
    ∃ x y : ℕ, 0 < y ∧
      (x : ℚ) / y * ((10 : ℚ) ^ (-(scale.val : ℤ))) ^ 2 =
        (odd - first) ^ 2 / (input.val.length : ℚ) ∧
      ∃ out, Mapped span (toStr "stddev") slots (evaluate slots input scale span) out ∧
        SampleRatioCompose.rangeCorrect x y (-(scale.val : ℤ)) out := by
  let domain : PublicClassificationPremises.StorageContracts PublicClassificationPremises.Contracts True :=
    DecimalClassificationProved.storageContracts storage
  let a := AggregateArithmetic.arithmetic base
  have combine := OrderedTraversal.supplies base.mean.search base.carry base.borrow
  have raw_len : (raw input).length = input.val.length := List.length_map _
  have len := (moments perm).1
  have hm : 0 < m := by omega
  have v := variance_eq hm perm
  rw [raw_len] at v
  obtain ⟨x, y, pos, eq, out, mapped, correct⟩ :=
    VariancePreparation.sample a domain mac combine iter span scale hs two size valid slots slotsValid reads
  exact ⟨len, x, y, pos, eq.trans v, out, mapped, correct⟩

theorem sample_perfect_half_even (base : AggregateArithmetic.Calls)
    (storage : PublicClassificationPremises.StorageContracts DecimalClassificationProved.Calls True) (mac : MulCarryContract)
    (iter : Iteration each) (span : Span)
    (scale : DecimalScale) (hs : scale.val ≤ 38) (slots : WideSlots)
    (slotsValid : ValidSlots slots) {input : Slice Number}
    (two : 2 ≤ input.val.length) (size : input.val.length ≤ 2 ^ 20)
    (valid : ∀ x ∈ raw input, Fits 76 (exactValue x))
    (reads : (∀ x ∈ input.val, IsNarrow x) ∨ WideReads)
    {first odd : ℚ} {m k w z : ℕ} (count : input.val.length = k ^ 2)
    (perm : ((raw input).map exactValue).Perm (odd :: List.replicate m first))
    (finite : |odd - first| / (k : ℚ) =
      (w : ℚ) / (10 : ℚ) ^ z * (10 : ℚ) ^ (-(scale.val : ℤ))) :
    ∃ x y tick : ℕ,
      0 < y ∧ SquareRootStorageDecisionSpec.FiniteRoot x y ∧ SquareRootMidpointSpec.Nearest x y tick ∧
      (x : ℚ) / y * ((10 : ℚ) ^ (-(scale.val : ℤ))) ^ 2 =
        (|odd - first| / (k : ℚ)) ^ 2 ∧
      ((¬ SampleRatioCompose.outsideRange x y ∧ Fits 76 (DivisionSpec.decimalValue tick (-(scale.val : ℤ)))) →
        ∃ v, exactValue v = DivisionSpec.decimalValue tick (-(scale.val : ℤ)) ∧
          ((¬ SelectsNarrow v → StoreValue) →
            Run (PublicationReturns slots v) (evaluate slots input scale span) (fun out =>
              ValidSlots out.2 ∧ ∃ n : Number, out.1 = .Ok (.Number n) ∧
                exactValue (stored n).1 = DivisionSpec.decimalValue tick (-(scale.val : ℤ)) ∧
                Classified (stored n)))) ∧
      (¬ (¬ SampleRatioCompose.outsideRange x y ∧ Fits 76 (DivisionSpec.decimalValue tick (-(scale.val : ℤ)))) →
        evaluate slots input scale span = DecimalRootCaller.overflow slots span (toStr "stddev")) := by
  let domain : PublicClassificationPremises.StorageContracts PublicClassificationPremises.Contracts True :=
    DecimalClassificationProved.storageContracts storage
  let a := AggregateArithmetic.arithmetic base
  have combine := OrderedTraversal.supplies base.mean.search base.carry base.borrow
  have raw_len : (raw input).length = input.val.length := List.length_map _
  have len := (moments perm).1
  have hm : 0 < m := by omega
  have square := perfect_sample_square hm (raw_len.trans count) perm
  obtain ⟨x, y, pos, eq, out, mapped, correct⟩ :=
    VariancePreparation.sample a domain mac combine iter span scale hs two size valid slots slotsValid reads
  rw [square] at eq
  have ratio := eq
  rw [finite] at eq
  have hq : (10 : ℚ) ^ (-(scale.val : ℤ)) ≠ 0 := zpow_ne_zero _ (by norm_num)
  have froot := finite_of_decimal_root pos hq eq
  by_cases outside : SampleRatioCompose.outsideRange x y
  · have above : ∃ k : ℕ, x < y * (k + 1) ^ 2 := by
      refine ⟨x, lt_of_lt_of_le (Nat.lt_succ_self x) ?_⟩
      exact (Nat.le_self_pow (by decide : 2 ≠ 0) _).trans (Nat.le_mul_of_pos_left _ pos)
    let q := Nat.find above
    have bracket : SquareRootMidpointSpec.Bracket x y q := by
      refine ⟨?_, Nat.find_spec above⟩
      by_cases zero : q = 0
      · simp [zero]
      have h := Nat.find_min above (show q - 1 < q by omega)
      rw [Nat.sub_add_cancel (by omega : 1 ≤ q)] at h
      exact le_of_not_gt h
    obtain ⟨inc, _, nearest⟩ := SquareRootMidpoint.choice.2 x y q _ bracket rfl
    rw [correct.1 outside] at mapped
    exact ⟨x, y, _, pos, froot, nearest, ratio, fun ok => False.elim (ok.1 outside),
      fun _ => mapped.1⟩
  obtain ⟨tick, nearest, result⟩ := (correct.2 outside).1 froot
  refine ⟨x, y, tick, pos, froot, nearest, ratio, ?_⟩
  cases out with
  | Ok v =>
    change DecimalRootCaller.Checked v span (toStr "stddev") slots _ at mapped
    change exactValue v = _ at result
    have value : PublicClassificationSpec.valueOf v = exactValue v := by
      rw [BoundaryCommon.valueOf_eq, DivisionSpec.exactValue, DivisionProof.decimalValue_eq]
      rfl
    refine ⟨?_, fun bad => (mapped.2 (fun fit => bad ⟨outside, by rwa [← result, ← value]⟩)).1⟩
    intro ok
    refine ⟨v, result, fun content => ?_⟩
    have checked := mapped.1 (by rw [value, result]; exact ok.2) content
    have available : SelectsNarrow v ∨ StoreValue := by
      by_cases narrow : SelectsNarrow v
      · exact .inl narrow
      · exact .inr (content narrow)
    refine ⟨fun out run => ?_, checked.2⟩
    obtain ⟨_, valid, published⟩ := checked.1 out run
    obtain ⟨n, number, fields, classified⟩ := published available
    exact ⟨valid, n, number, (congrArg exactValue fields).trans result, classified⟩
  | Err err =>
    cases err
    exact ⟨fun ok => False.elim (result (DecimalSum.machine_fits ok.2)), fun _ => mapped.1⟩

end Feelite.RepeatedSample

#print axioms Feelite.RepeatedSample.variance_eq
#print axioms Feelite.RepeatedSample.zero_filter_moments
#print axioms Feelite.RepeatedSample.perfect_sample_square
#print axioms Feelite.RepeatedSample.finite_of_decimal_root
#print axioms Feelite.RepeatedSample.prepared_count
#print axioms Feelite.RepeatedSample.sample
#print axioms Feelite.RepeatedSample.sample_perfect_half_even
