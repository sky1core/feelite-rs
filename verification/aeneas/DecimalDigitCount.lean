import CoefficientBlockWidth
import BlockWriterProbe
import VariancePreparation
import LogIntervalKernelSpec
import NumberStorageSpec

namespace Feelite.DecimalDigitCount

open Aeneas Aeneas.Std
open DivisionSpec (coefficientValue exactValue)
open PublicClassificationPremises (CoefficientDigitsFn CoefficientDigitsPremise)
open CoefficientBlockWidth
open feelite_decnum

abbrev Count := Uint256 → Result I64

def Matches (f : Count) (w : CoefficientDigitsFn) : Prop :=
  ∀ c b i u, w c b = .ok (i, u) → ∃ d, f c = .ok d ∧ d.val + i.val = 78

def Exact (f : Count) : Prop :=
  ∀ c, ∃ d, f c = .ok d ∧ d.val = ((Nat.log 10 (coefficientValue c) + 1 : ℕ) : ℤ)

def Zero (f : Count) : Prop :=
  ∀ c, coefficientValue c = 0 → ∃ d, f c = .ok d ∧ d.val = 1

theorem first {w : CoefficientDigitsFn} (hw : CoefficientDigitsPremise w)
    (c : Uint256) (b : PublicClassificationPremises.DigitBuffer) :
    ∃ i u, w c b = .ok (i, u) ∧ i.val + (Nat.log 10 (coefficientValue c) + 1) = 78 := by
  obtain ⟨i, u, blocks, top, run, h, width, _⟩ := (PublicClassificationWriter.writer_iff w).mpr hw c b
  rw [split_width h, block_width h] at width
  exact ⟨i, u, run, width⟩

theorem matches_iff {w : CoefficientDigitsFn} (hw : CoefficientDigitsPremise w)
    (f : Count) : Matches f w ↔ Exact f := by
  constructor
  · intro link c
    obtain ⟨i, u, run, width⟩ := first hw c (Array.repeat 78#usize 0#u8)
    obtain ⟨d, call, len⟩ := link _ _ _ _ run
    exact ⟨d, call, by omega⟩
  · intro exactCount c b i u run
    obtain ⟨j, v, call, width⟩ := first hw c b
    cases Result.ok_injective (run.symm.trans call)
    obtain ⟨d, counted, len⟩ := exactCount c
    exact ⟨d, counted, by omega⟩

theorem exact_iff (f : Count) : Exact f ↔ LogIntervalKernelSpec.Digits f ∧ Zero f := by
  constructor
  · intro counts
    constructor
    · intro c nz
      obtain ⟨d, call, width⟩ := counts c
      have h := (Nat.log_eq_iff (b := 10) (m := Nat.log 10 (coefficientValue c))
        (Or.inr ⟨by decide, nz⟩)).mp rfl
      refine ⟨d, call, by omega, ?_, ?_⟩
      · rw [show d.val.toNat - 1 = Nat.log 10 (coefficientValue c) by omega]
        exact h.1
      · rw [show d.val.toNat = Nat.log 10 (coefficientValue c) + 1 by omega]
        exact h.2
    · intro c hz
      obtain ⟨d, call, width⟩ := counts c
      exact ⟨d, call, by simpa [hz] using width⟩
  · rintro ⟨pos, zero⟩ c
    by_cases hz : coefficientValue c = 0
    · obtain ⟨d, call, width⟩ := zero c hz
      exact ⟨d, call, by simp [width, hz]⟩
    obtain ⟨d, call, positive, lo, hi⟩ := pos c hz
    have log := Nat.log_eq_of_pow_le_of_lt_pow lo
      (show coefficientValue c < 10 ^ (d.val.toNat - 1 + 1) by
        rwa [show d.val.toNat - 1 + 1 = d.val.toNat by omega])
    exact ⟨d, call, by omega⟩

abbrev SameWidth := Matches decimal_limb.Uint256.digits
  PowerWriter.feelite_decnum.fixed_decimal_coefficient.coefficient_into_decimal

open DecimalStorage (Fits)
open VariancePreparation (prepare raw)
open VarianceCalculate (Iteration each)
open VarianceWords (Combine)
open RootCall.number (Number)
open RootCall.feelite_decnum.wide.mean.limb_workspace (combine_ordered)
open RootCall.diagnostic (Span)

noncomputable section

open RestatementView
open feelite.number (WideSlots)
open private stddev_success_eq stddev_error_eq from DecimalRootCaller
open private rational_eq_value from BoundaryCommon

def sampleKernel (input : Slice Number) (scale : DecimalScale) := do
  let p ← prepare input
  let (v, d) ← p.calculate
  feelite_decnum.fixed_sqrt.sample_ratio.sample_ratio v.words.slice d v.exponent scale

def evaluateAt (slots : WideSlots) (input : Slice Number) (scale : DecimalScale) (span : Span) := do
  let p ← prepare input
  let (v, d) ← p.calculate
  RootCall.eval.builtin_aggregate.stddev slots v d scale (toStr "stddev") span

def sampleReturns (slots : WideSlots) (input : Slice Number) (scale : DecimalScale) : Prop :=
  ∀ d, sampleKernel input scale = .ok (.Ok d) → Fits 76 (PublicClassificationSpec.valueOf d) →
    NumberStorageSpec.FixedStorageReturnsAt slots d

def sampleContent (input : Slice Number) (scale : DecimalScale) : Prop :=
  ∀ d, sampleKernel input scale = .ok (.Ok d) → Fits 76 (PublicClassificationSpec.valueOf d) →
    ¬ SelectsNarrow d → StoreValue

private theorem valueOf_exact (d : DivisionSpec.FixedExactDecimal) :
    PublicClassificationSpec.valueOf d = exactValue d := by
  rw [BoundaryCommon.valueOf_eq, exactValue, DivisionProof.decimalValue_eq]
  rfl

private theorem storage_contract (library : NumberStorageSpec.StoreContracts PublicClassificationPremises.Contracts)
    (d : DivisionSpec.FixedExactDecimal) :
    PublicClassificationPremises.StorageContracts PublicClassificationPremises.Contracts (Fits 76 (PublicClassificationSpec.valueOf d)) := by
  have h := library d
  rw [← rational_eq_value] at h
  rw [BoundaryCommon.valueOf_eq]
  exact h

private theorem public_result (library : NumberStorageSpec.StoreContracts PublicClassificationPremises.Contracts)
    (slots : WideSlots) (span : Span) (d : DivisionSpec.FixedExactDecimal)
    (fit : Fits 76 (PublicClassificationSpec.valueOf d)) (valid : ValidSlots slots)
    (content : ¬ SelectsNarrow d → StoreValue) :
    Run (NumberStorageSpec.FixedStorageReturnsAt slots d)
      (DecimalRootCaller.publish slots span (toStr "stddev") d)
      (fun (r, next) => ValidSlots next ∧
        ∃ n, r = .Ok (.Number n) ∧ (stored n).1 = d ∧ BoundarySpec.Classified (stored n)) := by
  let c := storage_contract library d
  have checked := (DecimalRootCaller.publish_result slots span (toStr "stddev") d valid c).1 fit content
  refine ⟨fun ⟨reply, next⟩ run => ?_, fun returned => checked.2 ?_⟩
  · obtain ⟨_, ok, post⟩ := checked.1 _ run
    have h : SelectsNarrow d ∨ StoreValue := by
      by_cases hn : SelectsNarrow d
      · exact Or.inl hn
      · exact Or.inr (content hn)
    obtain ⟨n, reply, fields, classified⟩ := post h
    exact ⟨ok, n, reply, fields, classified.1⟩
  rcases returned with narrow | wide
  · exact Or.inl narrow
  by_cases narrow : SelectsNarrow d
  · exact Or.inl narrow
  rw [BoundaryCommon.valueOf_eq] at c fit
  obtain ⟨r, _, _, storedGood, _⟩ := DecimalStoredNumber.storage_selected d c
  obtain ⟨other, call, _, selected⟩ := storedGood fit
  obtain ⟨choice, select, _, _, width⟩ := NumberStorageProof.selected (c.exponent fit) d r
  have eq := Result.ok_injective (selected.symm.trans select)
  subst other
  cases choice with
  | Narrow n => exact (narrow (width.mpr ⟨n, rfl⟩)).elim
  | Wide w => exact Or.inr ⟨w, call, wide w call⟩

theorem sample :
  SampleRatioLeaves.Arithmetic → NumberStorageSpec.StoreContracts PublicClassificationPremises.Contracts →
  ∀ (_ : MulCarryContract) (_ : Combine combine_ordered) (_ : Iteration each) (span : Span)
    (slots : WideSlots) (scale : DecimalScale) (input : Slice Number),
    scale.val ≤ 38 → 2 ≤ input.val.length → input.val.length ≤ 2 ^ 20 →
    (∀ x ∈ raw input, Fits 76 (exactValue x)) →
    (WideReads ∨ ∀ x ∈ input.val, IsNarrow x) →
    ∃ x y : ℕ, 0 < y ∧
      (x : ℚ) / y * ((10 : ℚ) ^ (-(scale.val : ℤ))) ^ 2 = SampleVarianceMomentSpec.variance (raw input) ∧
      ∃ out, sampleKernel input scale = .ok out ∧
        SampleRatioCompose.rangeCorrect x y (-(scale.val : ℤ)) out ∧
        (match out with
        | .Ok d =>
          (Fits 76 (PublicClassificationSpec.valueOf d) → ValidSlots slots → (¬ SelectsNarrow d → StoreValue) →
            Run (NumberStorageSpec.FixedStorageReturnsAt slots d) (evaluateAt slots input scale span)
              (fun (r, next) => ValidSlots next ∧
                ∃ n, r = .Ok (.Number n) ∧ (stored n).1 = d ∧ BoundarySpec.Classified (stored n))) ∧
          (¬ Fits 76 (PublicClassificationSpec.valueOf d) →
            evaluateAt slots input scale span = DecimalRootCaller.overflow slots span (toStr "stddev"))
        | .Err .CoefficientOverflow =>
          evaluateAt slots input scale span = DecimalRootCaller.overflow slots span (toStr "stddev")) := by
  intro a library mac combine iter span slots scale input hs two size valid reads
  obtain ⟨p, d, build, ready⟩ := VariancePreparation.prepared a two size valid
    (reads.elim Or.inr Or.inl)
  obtain ⟨v, calculate, encoded⟩ := VarianceCaller.encoded a mac combine iter
    (by simpa [raw] using size) valid ready
  obtain ⟨pos, value, out, run, correct⟩ := DecimalVariance.sample a encoded scale hs
  have evaluation : evaluateAt slots input scale span =
      RootCall.eval.builtin_aggregate.stddev slots v p.denominator scale (toStr "stddev") span := by
    change VariancePreparation.evaluate slots input scale span = _
    simp only [VariancePreparation.evaluate, build, calculate, Std.bind_ok, Std.uncurry_apply_pair]
  refine ⟨_, _, pos, value, out, ?_, correct, ?_⟩
  · change VariancePreparation.report input scale = .ok out
    simpa only [VariancePreparation.report, build, calculate, Std.bind_ok, Std.uncurry_apply_pair] using run
  rw [evaluation]
  cases out with
  | Err e =>
    cases e
    exact stddev_error_eq slots span _ v p.denominator scale run
  | Ok d =>
    constructor
    · intro fit valid content
      rw [stddev_success_eq slots span _ v p.denominator scale d run]
      exact public_result library slots span d fit valid content
    · intro noFit
      rw [stddev_success_eq slots span _ v p.denominator scale d run]
      let c := storage_contract library d
      unfold DecimalRootCaller.publish DecimalRootCaller.publishAs DecimalRootCaller.overflow
      have cv : PublicClassificationSpec.valueOf d = RestatementView.value d := by
        rw [valueOf_exact, exactValue, DivisionProof.decimalValue_eq]
        unfold RestatementView.value RestatementView.coefficientValue DivisionSpec.coefficientValue
        cases d.negative <;> simp
      rw [cv] at c noFit
      rw [BoundaryCommon.store_rejected slots span _ d c noFit, Std.bind_assoc]
      apply congrArg (Std.bind (feelite.eval.numeric.range_overflow span (toStr "stddev")))
      funext failure
      exact Std.bind_ok _ _

open private endpoint_number reject_pair from VariancePreparation

theorem calls_iff :
  SampleRatioLeaves.Arithmetic → NumberStorageSpec.StoreContracts PublicClassificationPremises.Contracts →
  ∀ (_ : MulCarryContract) (_ : Combine combine_ordered) (_ : Iteration each) (span : Span)
    (slots : WideSlots) (scale : DecimalScale) (digits : ℕ),
    scale.val ≤ 38 →
    let eligible := fun input : Slice Number =>
      2 ≤ input.val.length ∧ input.val.length ≤ 2 ^ 20 ∧
      (∀ x ∈ input.val, BoundarySpec.Classified (stored x)) ∧
      (∀ x ∈ raw input, Fits digits (exactValue x))
    let post := fun out =>
      ∃ n : Number, out = .Ok (.Number n) ∧ BoundarySpec.Classified (stored n) ∧
        Fits 76 (RestatementView.value (stored n).1)
    ((∀ input, eligible input → ∃ out next, evaluateAt slots input scale span = .ok (out, next) ∧ post out) →
      digits + scale.val ≤ 75) ∧
    (digits + scale.val ≤ 75 → ValidSlots slots → ∀ input, eligible input →
      (∀ x ∈ input.val, IsNarrow x ∨ WideReads) → sampleContent input scale →
      Run (sampleReturns slots input scale) (evaluateAt slots input scale span)
        (fun (out, next) => ValidSlots next ∧ post out)) := by
  intro a library mac combine iter span slots scale digits hs
  constructor
  · intro all
    by_contra! wide
    let zero : DivisionSpec.FixedExactDecimal := ⟨Array.repeat 4#usize 0#u64, 0#i64, false⟩
    have zeroFit : Fits 76 (PublicClassificationSpec.valueOf zero) := by
      simpa [PublicClassificationSpec.valueOf, PublicClassificationSpec.exactValue, PublicClassificationSpec.coefficientValue, zero] using DecimalStorage.zero 76
    have c := storage_contract library zero
    have domain : PublicClassificationPremises.StorageContracts PublicClassificationPremises.Contracts True :=
      ⟨c.classification, fun _ => c.exponent zeroFit, c.branch, c.fromResidual⟩
    obtain ⟨x, xn, xc, xv⟩ := endpoint_number hs domain false
    obtain ⟨y, yn, yc, yv⟩ := endpoint_number hs domain true
    let input : Slice Number := Slice.from [x, y] (by have := Usize.cMax_bound_concrete.1; simp; omega)
    have pair : DeviationPrecision.Opposite (raw input) scale.val := by
      simp [DeviationPrecision.Opposite, raw, input, xv, yv]
    have reject := reject_pair a mac combine iter span scale hs pair slots
      (Or.inl (by simpa [input] using And.intro xn yn))
    obtain ⟨reply, next, run, n, rfl, _, _⟩ := all input
      ⟨by simp [input], by simp [input], by
        have left : BoundarySpec.Classified (stored x) := xc.1
        have right : BoundarySpec.Classified (stored y) := yc.1
        simpa [input] using And.intro left right,
        fun z hz => (DeviationPrecision.fits_pair hs pair z hz).widen (by omega)⟩
    exact DecimalRootCaller.overflow_ne slots span _ n next (reject.symm.trans run)
  · intro space slotsValid input eligible reads content
    obtain ⟨two, size, _, valid⟩ := eligible
    obtain ⟨x, y, pos, value, out, run, correct, mapped⟩ :=
      sample a library mac combine iter span slots scale input hs two size
        (fun d hd => (valid d hd).widen (by omega))
        (by
          by_cases h : WideReads
          · exact Or.inl h
          · exact Or.inr fun n hn => (reads n hn).resolve_right h)
    have limit := DeviationPrecision.high pos
      (DeviationPrecision.bounded (by simpa [raw] using two) valid) value
    have low : 2 * 10 ^ (digits + scale.val) ≤ 10 ^ 76 - 1 :=
      (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right (by decide) space)).trans (by decide)
    have inside := SampleRatioCompose.below_range
      (limit.le.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left low 2))) pos
    obtain ⟨r, k, rfl, _, rv, bound⟩ := DeviationPrecision.candidates hs (by omega) limit (correct.2 inside)
    have fit : Fits 76 (PublicClassificationSpec.valueOf r) := by
      rw [valueOf_exact, rv]
      exact DeviationPrecision.safe hs space bound
    have checked := mapped.1 fit slotsValid (content r run fit)
    refine ⟨fun ⟨reply, next⟩ call => ?_, fun returns => checked.2 (returns r run fit)⟩
    obtain ⟨validNext, n, reply, fields, classified⟩ := checked.1 _ call
    refine ⟨validNext, n, reply, classified, ?_⟩
    rw [fields, ← rational_eq_value]
    rw [BoundaryCommon.valueOf_eq] at fit
    exact fit

end

end Feelite.DecimalDigitCount

#print axioms Feelite.DecimalDigitCount.first
#print axioms Feelite.DecimalDigitCount.matches_iff
#print axioms Feelite.DecimalDigitCount.exact_iff
#print axioms Feelite.DecimalDigitCount.sample
#print axioms Feelite.DecimalDigitCount.calls_iff
