import DecimalSum
import DecimalStorageChecks
import AggregateDivision
import ExactProductProof

namespace Feelite.DecimalAggregate

open Aeneas Aeneas.Std
open DecimalStorage (Fits)
open DivisionSpec (FixedExactDecimal exactValue decimalValue)
open DivisionNormalizeCanonical (Canonical)
open DivisionCorePremises (NormalizeResult wordsValue)
open AggregateDecimalDownshiftSpec (signed)
open MeanQuotientSpec (extra Best)
open MeanQuotientRunSpec (Divisor word)
open feelite_decnum

def ProductTarget : Prop :=
  ExactProductSpec.Premises → ∀ (first : FixedExactDecimal) (rest : List FixedExactDecimal),
    rest.length < 2 ^ 63 →
    let q := ((first :: rest).map exactValue).prod
    Fits 76 q → ∃ v, ExactProductControl.fixedProduct first rest = .ok (.Ok v) ∧
      exactValue v = q ∧ Canonical v

theorem product_outcome (p : ExactProductSpec.Premises)
    (first : FixedExactDecimal) (rest : List FixedExactDecimal) (size : rest.length < 2 ^ 63) :
    let q := ((first :: rest).map exactValue).prod
    ∃ r, ExactProductControl.fixedProduct first rest = .ok r ∧
      let raw : NormalizeResult := match r with
        | .Ok d => .Ok (.Wide d)
        | .Err e => .Err e
      StoredResultSpec.Stored q raw ∧
        (DecimalSum.Required q raw ↔ (DivisionSpec.FitsStorage q → Fits 76 q)) := by
  obtain ⟨r, run, stored⟩ := ExactProduct.statement p first rest size
  exact ⟨r, run, stored, DecimalSum.stored_iff _ _ stored⟩

theorem product : ProductTarget := by
  intro p first rest length q fits
  obtain ⟨r, run, correct, _⟩ := product_outcome p first rest length
  cases r with
  | Ok v => exact ⟨v, run, correct⟩
  | Err e =>
    cases e
    exact False.elim (correct (DecimalSum.machine_fits fits))

def MeanTarget : Prop :=
  MeanKernelSpec.Premises → MeanFinish.Scratch → DivisionLimbQuotientNarrow.IterCmpPremise →
    ∀ (s : ScaledRadicandSpec.Buffer) (e : I64) (negative : Bool) (t : I32) (n : Divisor) (d : U64),
    core.num.nonzero.NonZero.get word n = .ok d →
    (s.val.length + extra d e.val t.val) * 8 ≤ Isize.max →
    ∃ y, Best (wordsValue s.val) d.val e.val t.val y ∧
      let q := decimalValue (signed y negative) t.val
      MeanQuotientRun.withinRange (wordsValue s.val * 10 ^ (e.val - t.val).toNat)
        (d.val * 10 ^ (t.val - e.val).toNat) y →
      Fits 76 q → ∃ v, fixed_division.mean_quotient.calculate ⟨s, e, negative⟩ t n =
        .ok (.Ok v) ∧ exactValue v = q ∧ Canonical v

theorem mean_outcome (p : MeanKernelSpec.Premises) (view : MeanFinish.Scratch)
    (cmp : DivisionLimbQuotientNarrow.IterCmpPremise)
    (s : ScaledRadicandSpec.Buffer) (e : I64) (negative : Bool) (t : I32) (n : Divisor) (d : U64)
    (get : core.num.nonzero.NonZero.get word n = .ok d)
    (room : (s.val.length + extra d e.val t.val) * 8 ≤ Isize.max) :
    ∃ y r, Best (wordsValue s.val) d.val e.val t.val y ∧
      fixed_division.mean_quotient.calculate ⟨s, e, negative⟩ t n = .ok r ∧
      let q := decimalValue (signed y negative) t.val
      let valid := MeanQuotientRun.withinRange (wordsValue s.val * 10 ^ (e.val - t.val).toNat)
        (d.val * 10 ^ (t.val - e.val).toNat) y
      let raw : NormalizeResult := match r with
        | .Ok d => .Ok (.Wide d)
        | .Err e => .Err e
      (valid → StoredResultSpec.Stored q raw ∧
        (DecimalSum.Required q raw ↔ (DivisionSpec.FitsStorage q → Fits 76 q))) ∧
      (¬ valid → r = .Err .Unrepresentable) := by
  let calls : MeanKernelSpec.Extracted :=
    { p.contracts with
      divide := WordDivisionTraversal.divide
      separate := AggregateDivision.separate }
  obtain ⟨y, r, best, call, result, failed⟩ :=
    MeanKernel.statement (MeanFinish.premises calls) view cmp s e negative t n d get room
  exact ⟨y, r, best, call, fun h => ⟨result h, DecimalSum.stored_iff _ _ (result h)⟩, failed⟩

theorem mean : MeanTarget := by
  intro p view cmp s e negative t n d get room
  obtain ⟨y, r, best, call, result, _⟩ := mean_outcome p view cmp s e negative t n d get room
  refine ⟨y, best, ?_⟩
  intro q valid fits
  have stored := (result valid).1
  cases r with
  | Ok v => exact ⟨v, call, stored⟩
  | Err e =>
    cases e
    exact False.elim (stored (DecimalSum.machine_fits fits))

open SumBandFoldSpec (total)
open SumGroupsSpec (kept)

theorem counterexamples (groups : SumGroupsSpec.Contracts) (mean : MeanKernelSpec.Premises)
    (view : MeanFinish.Scratch) (prod : ExactProductSpec.Premises) :
    ∃ x t : FixedExactDecimal, exactValue x = 10 ^ 38 ∧ exactValue t = 10 ^ (-38 : ℤ) ∧
      Fits 76 (exactValue x) ∧ Fits 76 (exactValue t) ∧
      ¬ Fits 76 (total [x, t]) ∧
      (∃ ys zs gs os, SumSpanRejectionSpec.Ready [x, t] ys zs gs os) ∧
      (∀ ys zs gs os, SumSpanRejectionSpec.Ready [x, t] ys zs gs os →
        DecimalSum.Success (total [x, t]) zs (kept os)) ∧
      ∃ v, ExactProductControl.fixedProduct x [x] = .ok (.Ok v) ∧
        exactValue v = exactValue x * exactValue x ∧ Canonical v ∧ ¬ Fits 76 (exactValue v) := by
  have fx : Fits 76 ((10 : ℚ) ^ 38) :=
    ⟨10 ^ 38, 0, by decide, by decide, by norm_num⟩
  have ft : Fits 76 ((10 : ℚ) ^ (-38 : ℤ)) := ⟨1, 38, by decide, by decide, by norm_num⟩
  obtain ⟨x, hx⟩ := (DivisionProof.stored_iff_fits _).mpr (DecimalSum.machine_fits fx)
  obtain ⟨t, ht⟩ := (DivisionProof.stored_iff_fits _).mpr (DecimalSum.machine_fits ft)
  have good : ∀ z ∈ [x, t], Fits 76 (exactValue z) := by
    simp only [List.forall_mem_cons, hx, ht]
    exact ⟨fx, ft, by simp⟩
  have sumEq : total [x, t] = (10 : ℚ) ^ 38 + 10 ^ (-38 : ℤ) := by
    simp [total, hx, ht]
  have productEq : (([x, x].map exactValue).prod) = (10 : ℚ) ^ 76 := by
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, hx, ← pow_add]
  have sumStored : DivisionSpec.FitsStorage (total [x, t]) :=
    ⟨10 ^ 76 + 1, -38, by decide, by unfold DivisionSpec.FitsI64; decide, by
      rw [sumEq, DivisionProof.decimalValue_eq]
      norm_num⟩
  have productStored : DivisionSpec.FitsStorage (([x, x].map exactValue).prod) :=
    ⟨1, 76, by decide, by unfold DivisionSpec.FitsI64; decide, by
      rw [productEq, DivisionProof.decimalValue_eq]
      norm_num⟩
  obtain ⟨ready, paths⟩ := DecimalSum.paths groups mean view [x, t] (by norm_num) good
  obtain ⟨r, call, stored⟩ := ExactProduct.statement prod x [x] (by norm_num)
  cases r with
  | Err e =>
    cases e
    exact False.elim (stored productStored)
  | Ok v =>
    obtain ⟨value, canonical⟩ := stored
    change exactValue v = _ at value
    refine ⟨x, t, hx, ht, by rw [hx]; exact fx, by rw [ht]; exact ft,
      by rw [sumEq]; exact DecimalStorage.outside.2.2, ready,
      fun ys zs gs os h => DecimalSum.machine_success _ _ _ (paths ys zs gs os h) sumStored,
      v, call, by simpa using value, canonical, ?_⟩
    rw [value, productEq]
    exact DecimalStorage.outside.1

#print axioms counterexamples
#print axioms product_outcome
#print axioms mean_outcome
#print axioms product
#print axioms mean

end Feelite.DecimalAggregate
