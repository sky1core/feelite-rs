import PublicClassificationPremises
import BoundaryCallerPremises
import MeanPair
import MeanOutcome
import AggregatePublication
import SingleAggregate

namespace Feelite.SingleMean

open Aeneas Aeneas.Std SingleAggregate RestatementView
open AggregateRestatement (toRational)
open DecimalStorage (Fits)
open ProgramExtract.program (Program)
open ProgramProof (scaleOf ProgramTake Unset Viewed DefaultStorage emptyWideSlots)
open feelite.number (Number WideSlots)
open CallLowering (BorrowedNone ClonedNone)
open ProgramExtract.evaluation_context (CancellationSignal)
open SumCost (OneFold single)

def MeanObserved : Prop :=
  ProgramTake → ∀ p : Program, (scaleOf p.environment).val ≤ 38 → ObservedAt .Mean rounded p

def MeanContext : Prop :=
  ProgramTake → ∀ p : Program, (scaleOf p.environment).val ≤ 38 → ContextAt .Mean rounded p

def MeanBasic : Prop :=
  ProgramTake → Unset → Viewed (none : Option CancellationSignal) → (∃ a, DefaultStorage = .ok a) →
  ∀ p : Program, (scaleOf p.environment).val ≤ 38 → BasicAt .Mean rounded p

def Checks.observed : Prop :=
  ProgramSum.Contracts → OneFold → MeanBoundary.Contracts → PublicClassificationPremises.StorageContracts DecimalClassificationProved.Calls True → MeanObserved

def Checks.context : Prop :=
  ProgramSum.Contracts → OneFold → MeanBoundary.Contracts → PublicClassificationPremises.StorageContracts DecimalClassificationProved.Calls True → MeanContext

def Checks.basic : Prop :=
  ProgramSum.Contracts → OneFold → MeanBoundary.Contracts → PublicClassificationPremises.StorageContracts DecimalClassificationProved.Calls True → MeanBasic

def Checks.observedFromWords : Prop :=
  ProgramSum.Contracts → OneFold → MeanPair.MeanCalls → PublicClassificationPremises.StorageContracts DecimalClassificationProved.Calls True → MeanObserved

def Checks.contextFromWords : Prop :=
  ProgramSum.Contracts → OneFold → MeanPair.MeanCalls → PublicClassificationPremises.StorageContracts DecimalClassificationProved.Calls True → MeanContext

def Checks.basicFromWords : Prop :=
  ProgramSum.Contracts → OneFold → MeanPair.MeanCalls → PublicClassificationPremises.StorageContracts DecimalClassificationProved.Calls True → MeanBasic

def MeanAccepted : Prop :=
  ∀ (slots : WideSlots) (p : Program), (scaleOf p.environment).val ≤ 38 →
    AcceptedAt MeanDispatch.mean rounded slots p

def Checks.mean : Prop := MeanBoundary.Contracts → ProgramSum.Contracts → PublicClassificationPremises.StorageContracts DecimalClassificationProved.Calls True → MeanAccepted

def Checks.meanFromWords : Prop := MeanPair.MeanCalls → ProgramSum.Contracts → PublicClassificationPremises.StorageContracts DecimalClassificationProved.Calls True → MeanAccepted

def Checks.fits : Prop :=
  ∀ {d s : ℕ} {q : ℚ} {k : ℤ}, Fits d q → DecimalMean.Rounded q 1 s k →
    (q * 10 ^ s = k * (1 : ℕ) ∨ k.natAbs < 10 ^ d) ∧ Fits d (DivisionSpec.decimalValue k (-(s : ℤ)))


open BoundarySpec (Span)
open DecimalMean (Rounded withinRange)
open DivisionSpec (decimalValue)
open feelite.feelite_decnum (DecimalScale)
open feelite.feelite_decnum.fixed_exact.normalized (ExactDecimal FixedExactError)

theorem fits : Checks.fits := by
  intro d s q k fit near
  obtain ⟨c, j, small, digits, eq⟩ := fit
  by_cases fine : j ≤ s
  · have tick : q * 10 ^ s = ((c * 10 ^ (s - j) : ℤ) : ℚ) * (1 : ℕ) := by
      rw [eq, Nat.cast_one, mul_one, Int.cast_mul, Int.cast_pow, Int.cast_ofNat, mul_assoc, zpow_neg, zpow_natCast]
      congr 1
      conv => lhs; rhs; rw [← Nat.add_sub_of_le fine, pow_add]
      rw [← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]
    have exact_tick := (near (c * 10 ^ (s - j))).1
    rw [← tick, sub_self, abs_zero] at exact_tick
    have same := DecimalMean.exact_grid near _ tick
    rw [Nat.cast_one, mul_one] at same
    exact ⟨Or.inl (sub_eq_zero.mp (abs_nonpos_iff.mp exact_tick)), by rw [← same]; exact ⟨c, j, small, digits, eq⟩⟩
  · have den : (2 : ℚ) * 10 ^ s ≤ 10 ^ j := by
      refine le_trans ?_ (pow_le_pow_right₀ (by norm_num : (1 : ℚ) ≤ 10) (show s + 1 ≤ j by omega))
      rw [pow_succ, mul_comm 2]
      exact mul_le_mul_of_nonneg_left (by norm_num) (by positivity)
    have mag : 2 * |q * 10 ^ s| ≤ |(c : ℚ)| := by
      rw [eq, zpow_neg, zpow_natCast, ← div_eq_mul_inv, div_mul_eq_mul_div, abs_div,
        abs_mul, abs_of_pos (by positivity : (0 : ℚ) < 10 ^ s),
        abs_of_pos (by positivity : (0 : ℚ) < 10 ^ j), ← mul_div_assoc, div_le_iff₀ (by positivity)]
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left den (abs_nonneg _)
    have best := (near 0).1
    simp only [Nat.cast_one, Int.cast_zero, mul_one, sub_zero] at best
    have cap : |(k : ℚ)| ≤ |(c : ℚ)| := by
      have t := abs_add_le (q * 10 ^ s - k) (-(q * 10 ^ s))
      rw [show q * 10 ^ s - k + -(q * 10 ^ s) = -(k : ℚ) by ring, abs_neg, abs_neg] at t
      linarith
    have le : k.natAbs ≤ c.natAbs := by
      rw [← Int.cast_abs, ← Int.cast_abs, ← Int.natCast_natAbs, ← Int.natCast_natAbs] at cap
      exact_mod_cast cap
    have room := lt_of_le_of_lt le small
    exact ⟨Or.inr room, k, s, room, by omega, DivisionProof.decimalValue_eq ..⟩


theorem mean : Checks.mean := by
  intro lib c storage slots p scaleBound op a valid fit reads option
  have each : ∀ n ∈ [a], Fits 76 (toRational (stored n)) := by
    simpa only [List.mem_singleton, forall_eq] using fit.widen (show 38 ≤ 76 by decide)
  have read : WideReads ∨ ∀ n ∈ [a], IsNarrow n := by
    simpa only [List.mem_singleton, forall_eq] using reads.symm
  obtain ⟨k, r, computed, best, result⟩ :=
    MeanBoundary.kernel_mean lib (single a) (scaleOf p.environment) [a] rfl
      (show 0 < 1 by decide) (show 1 ≤ 2 ^ 20 by decide) scaleBound each read
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    List.length_cons, List.length_nil, Nat.zero_add, Function.comp_apply] at best result
  obtain ⟨inRange, fitsRounded⟩ := fits fit best
  have within : withinRange (toRational (stored a)) 1 (scaleOf p.environment).val k :=
    inRange.imp_right (fun h => lt_of_lt_of_le h (by decide))
  obtain ⟨n, next, storedRun, validNext, narrow, fields⟩ :=
    publishNarrow storage option slots valid p.program.origin.span op fitsRounded r (result.1 within)
  obtain ⟨allowed, publication⟩ := published c p op n fields narrow fitsRounded
  exact ⟨.Number n, next, by simpa only [MeanDispatch.mean, computed, Std.bind_ok] using storedRun,
    validNext, ⟨k, best, fitsRounded, n, rfl, fields, allowed⟩, publication⟩

theorem meanFromWords : Checks.meanFromWords :=
  fun calls c storage => mean (calls.contracts storage) c storage

theorem observed (borrowed : BorrowedNone) (cloned : ClonedNone)
    (rangeClone : CallInstructions.RangeCloned) (asRef : CallInstructions.AsRefNone) : Checks.observed :=
  fun c fold lib storage take p scaleBound =>
    observedAt borrowed cloned rangeClone asRef MeanDispatch.meanDispatch c fold take
      (mean lib c storage emptyWideSlots p scaleBound)

theorem context (borrowed : BorrowedNone) (cloned : ClonedNone)
    (rangeClone : CallInstructions.RangeCloned) (asRef : CallInstructions.AsRefNone) : Checks.context :=
  fun c fold lib storage take p scaleBound =>
    contextAt (observed borrowed cloned rangeClone asRef c fold lib storage take p scaleBound)

theorem basic (borrowed : BorrowedNone) (cloned : ClonedNone)
    (rangeClone : CallInstructions.RangeCloned) (asRef : CallInstructions.AsRefNone) : Checks.basic :=
  fun c fold lib storage take unset signal heap p scaleBound =>
    basicAt unset signal heap
      (context borrowed cloned rangeClone asRef c fold lib storage take p scaleBound)

theorem observedFromWords (borrowed : BorrowedNone) (cloned : ClonedNone)
    (rangeClone : CallInstructions.RangeCloned) (asRef : CallInstructions.AsRefNone) : Checks.observedFromWords :=
  fun c fold calls storage =>
    observed borrowed cloned rangeClone asRef c fold (calls.contracts storage) storage

theorem contextFromWords (borrowed : BorrowedNone) (cloned : ClonedNone)
    (rangeClone : CallInstructions.RangeCloned) (asRef : CallInstructions.AsRefNone) : Checks.contextFromWords :=
  fun c fold calls storage =>
    context borrowed cloned rangeClone asRef c fold (calls.contracts storage) storage

theorem basicFromWords (borrowed : BorrowedNone) (cloned : ClonedNone)
    (rangeClone : CallInstructions.RangeCloned) (asRef : CallInstructions.AsRefNone) : Checks.basicFromWords :=
  fun c fold calls storage =>
    basic borrowed cloned rangeClone asRef c fold (calls.contracts storage) storage

end Feelite.SingleMean

#print axioms Feelite.SingleMean.fits
#print axioms Feelite.SingleMean.mean
#print axioms Feelite.SingleMean.observed
#print axioms Feelite.SingleMean.context
#print axioms Feelite.SingleMean.basic
#print axioms Feelite.SingleMean.meanFromWords
#print axioms Feelite.SingleMean.observedFromWords
#print axioms Feelite.SingleMean.contextFromWords
#print axioms Feelite.SingleMean.basicFromWords
