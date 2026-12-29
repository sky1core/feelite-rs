import AggregateContracts
import MeanPrecision
import MedianSelection

namespace Feelite.AggregateCalls

open Aeneas Aeneas.Std
open DecimalStorage (Fits)
open DivisionSpec (FitsStorage decimalValue exactValue)
open SumGroupsSpec (Group)
open SumBandFoldSpec (total)
open DecimalMean (Prepared Rounded)
open MeanPrecision (Safe)
open RestatementView AggregateRestatement
open DivisionCorePremises (NormalizeResult)
open RootCall.eval.builtin_aggregate (median_pair)
open feelite_decnum

theorem central (selection : MedianPair.SelectionContracts)
    (xs ys : Slice RootCall.value.Value) (ns ms : List feelite.number.Number)
    (_source : NumericSlice xs ns) (target : NumericSlice ys ms) (perm : ms.Perm ns)
    (_order : (ms.map (toRational ∘ stored)).Pairwise (· ≤ ·))
    (pos : 0 < ns.length) (left : ns.length % 2 = 0 → MedianPair.LeftMax)
    (reads : ∀ n ∈ ms, IsNarrow n ∨ WideReads) :
    ∃ high low h l, median_pair ys = .ok (high, low) ∧ ReadPair high low h l ∧
      let qs := ns.map (toRational ∘ stored)
      Middle qs h l ∧ toRational h ∈ qs ∧ (∀ v ∈ l, toRational v ∈ qs) ∧
        (low = none ↔ ns.length % 2 = 1) := by
  have read : WideReads ∨ ∀ n ∈ ms, IsNarrow n := by
    by_cases h : WideReads
    · exact Or.inl h
    · exact Or.inr (fun n mem => (reads n mem).resolve_right h)
  obtain ⟨vs, high, low, h, l, rfl, call, _, fields, center, upper, lower, parity⟩ :=
    MedianPair.central selection ys ms target (by rwa [perm.length_eq])
      (fun h => left (by rwa [perm.length_eq] at h)) read
  have order := perm.map (toRational ∘ stored)
  simp only [List.map_map] at center upper lower
  refine ⟨high, low, h, l, call, fields, ?_, order.mem_iff.mp upper,
    fun v hv => order.mem_iff.mp (lower v hv), ?_⟩
  · exact fun zs sorted le => center zs (sorted.trans order.symm) le
  · rwa [perm.length_eq] at parity

theorem sum_mean (c : MeanKernelSpec.Extracted) (view : MeanFinish.Scratch)
    (cmp : DivisionLimbQuotientNarrow.IterCmpPremise)
    (acc : SignedSumAccumulatorSpec.Operations) (xs : Group) (pos : 0 < xs.length) (size : xs.length ≤ 2 ^ 20)
    (valid : ∀ x ∈ xs, Fits 76 (exactValue x)) {s : ℕ} (t : I32) (scale : t.val = -(s : ℤ)) :
    (∃ last n, Prepared xs last n) ∧
    ∀ last n, Prepared xs last n →
      ∃ sum k mean, wide.mean.store_sum last = .ok sum ∧
        fixed_division.mean_quotient.calculate last t n = .ok mean ∧
        Rounded (total xs) xs.length s k ∧
        let sumRaw : NormalizeResult := match sum with | .Ok d => .Ok (.Wide d) | .Err e => .Err e
        let meanRaw : NormalizeResult := match mean with | .Ok d => .Ok (.Wide d) | .Err e => .Err e
        StoredResultSpec.Stored (total xs) sumRaw ∧
        DecimalMean.storedAt (total xs) xs.length s k t.val meanRaw ∧
        (DecimalSum.Required (total xs) sumRaw ↔ (FitsStorage (total xs) → Fits 76 (total xs))) ∧
        (DecimalMean.withinRange (total xs) xs.length s k →
          (DecimalSum.Required (decimalValue k t.val) meanRaw ↔
          (FitsStorage (decimalValue k t.val) → Fits 76 (decimalValue k t.val)))) := by
  have groups := MeanGrouping.grouping c acc
  have p := MeanFinish.premises c
  refine ⟨DecimalMean.possible groups p xs pos size valid, ?_⟩
  intro last n prepared
  obtain ⟨ys, zs, gs, os, ready, run⟩ := prepared.merged
  obtain ⟨sum, stored, exactSum, criterion⟩ :=
    ((DecimalSum.paths groups p view xs size valid).2 ys zs gs os ready).2.2.2 last run
  obtain ⟨k, mean, calculated, rounded, exactMean⟩ :=
    DecimalMean.calculate groups p view cmp size valid prepared t scale
  rw [← scale] at exactMean
  exact ⟨sum, k, mean, stored, calculated, rounded, exactSum, exactMean,
    criterion, fun fit => DecimalSum.stored_iff _ _ (exactMean.1 fit)⟩

theorem limits :
  MeanKernelSpec.Extracted → MeanFinish.Scratch →
  DivisionLimbQuotientNarrow.IterCmpPremise → SignedSumAccumulatorSpec.Operations →
  ∀ {d s : ℕ}, d ≤ 76 → s ≤ 38 → ∀ (t : I32), t.val = -(s : ℤ) →
    ((∀ xs : SumGroupsSpec.Group, 0 < xs.length → xs.length ≤ 2 ^ 20 →
      (∀ x ∈ xs, Fits d (exactValue x)) → MeanPrecision.Safe xs s t) ↔ d + s ≤ 76) ∧
    (PublicClassificationPremises.Contracts →
      ((∀ (input : List ℚ) (xs : Slice RootCall.value.Value)
          (ns : List feelite.number.Number) (vs : List RestatementView.StoredValue),
          NumericSlice xs ns → vs = ns.map RestatementView.stored →
          (vs.map toRational).Perm input → (vs.map toRational).Pairwise (· ≤ ·) →
          0 < input.length → input.length ≤ 2 ^ 20 → input.length % 2 = 0 →
          (∀ q ∈ input, Fits d q) →
          ∃ high low h l, RootCall.eval.builtin_aggregate.median_pair xs = .ok (high, some low) ∧
            ReadPair high (some low) h (some l) ∧ Middle input h (some l) ∧
            MeanPrecision.Safe [SumLink.decimal l.1, SumLink.decimal h.1] s t) →
        d + s ≤ 76) ∧
      (d + s ≤ 76 → MedianPair.SelectionContracts → MedianPair.LeftMax →
        ∀ (xs : Slice RootCall.value.Value) (ns : List feelite.number.Number)
          (vs : List RestatementView.StoredValue),
          NumericSlice xs ns → vs = ns.map RestatementView.stored →
          0 < ns.length → ns.length ≤ 2 ^ 20 → ns.length % 2 = 0 →
          (∀ v ∈ vs, Fits d (toRational v)) →
          (∀ n ∈ ns, RestatementView.IsNarrow n ∨ RestatementView.WideReads) →
          ∃ high low h l, RootCall.eval.builtin_aggregate.median_pair xs = .ok (high, some low) ∧
            Selected ns vs high (some low) ∧ ReadPair high (some low) h (some l) ∧
            Middle (vs.map toRational) h (some l) ∧
            MeanPrecision.Safe [SumLink.decimal l.1, SumLink.decimal h.1] s t)) := by
  intro c view cmp acc d s digits hs t scale
  have groups := MeanGrouping.grouping c acc
  have p := MeanFinish.premises c
  refine ⟨MeanPrecision.mean_iff groups p view cmp digits hs t scale, ?_⟩
  intro domain
  obtain ⟨necessary, sufficient⟩ := MeanPrecision.median_iff groups p view cmp domain digits hs t scale
  constructor
  · intro all
    apply necessary
    intro xs ns vs numeric fields pos size even sorted valid
    have len : (vs.map toRational).length = ns.length := by simp [fields]
    exact all (vs.map toRational) xs ns vs numeric fields (List.Perm.refl _) sorted
      (by rwa [len]) (by rwa [len]) (by rwa [len])
      (fun q mem => by
        obtain ⟨v, hv, rfl⟩ := List.mem_map.mp mem
        exact valid v hv)
  · intro space selection left
    exact sufficient selection left space

end Feelite.AggregateCalls

#print axioms Feelite.AggregateCalls.lower_eq
#print axioms Feelite.AggregateCalls.lookup
#print axioms Feelite.AggregateCalls.central
#print axioms Feelite.AggregateCalls.contracts
#print axioms Feelite.AggregateCalls.sum_mean
#print axioms Feelite.AggregateCalls.limits
