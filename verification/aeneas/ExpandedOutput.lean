import ExactSum
import AggregatePublication
import RestatementView

namespace Feelite.ExpandedOutput

open Aeneas Aeneas.Std Result
open SumGroupsSpec (Decimal Group Converted Arranged)
open SumBandFoldSpec (total)
open DivisionSpec (exactValue decimalValue)
open DivisionCorePremises (NormalizeResult)
open MeanQuotientRunSpec (Divisor)
open DecimalStorage (Fits)
open BandSplitExtract.eval.builtin_aggregate (expanded_sum)
open BandGuard (Abs)

open DecimalMean (withinRange Rounded)
open RootCall.diagnostic (Span)
open AggregateTerms (Denominator)
open RootCall.eval.builtin_aggregate (prepare_terms)
open AggregateTerms (Input Reads raw Sorts sortBy)

noncomputable section

def sum (s : Slice Decimal) : Result NormalizeResult := do
  let a ← expanded_sum s .Exact
  match a with
  | .Err e => ok (.Err e)
  | .Ok last =>
    let r ← feelite_decnum.wide.mean.store_sum last
    ok (match r with | .Ok d => .Ok (.Wide d) | .Err e => .Err e)

private theorem exact_sum (c : SumGroupsSpec.Contracts) (abs : Abs) (p : MeanKernelSpec.Premises)
    (view : MeanFinish.Scratch) {xs ys : Group} (s : Slice Decimal)
    (len : xs.length ≤ 2 ^ 20) (valid : ∀ x ∈ xs, Fits 76 (exactValue x))
    (converted : Converted xs ys) (arranged : Arranged ys s.val) :
    ∃ r, sum s = .ok r ∧ StoredResultSpec.Stored (total xs) r := by
  rcases ExactSum.paths c abs p view s len valid converted arranged with
    ⟨last, run, _, r, store, post⟩ | ⟨stop, outside⟩
  · exact ⟨_, by cases r <;> simp [sum, run, store, Std.bind_ok], post⟩
  · exact ⟨.Err .Unrepresentable, by simp [sum, stop, Std.bind_ok], outside⟩

private theorem mean (c : SumGroupsSpec.Contracts) (abs : Abs) (p : MeanKernelSpec.Premises)
    (view : MeanFinish.Scratch) (cmp : DivisionLimbQuotientNarrow.IterCmpPremise)
    {xs ys : Group} (s : Slice Decimal)
    (len : xs.length ≤ 2 ^ 20) (valid : ∀ x ∈ xs, Fits 76 (exactValue x))
    (converted : Converted xs ys) (arranged : Arranged ys s.val)
    (n : Divisor) (count : Denominator n xs.length) (t : I32) (d : ℕ) (scale : t.val = -(d : ℤ)) :
    ∃ last k r, expanded_sum s (.Rounded n) = .ok (.Ok last) ∧
      feelite_decnum.fixed_division.mean_quotient.calculate last t n = .ok r ∧
      Rounded (total xs) xs.length d k ∧
      DecimalMean.storedAt (total xs) xs.length d k t.val
        (match r with | .Ok v => .Ok (.Wide v) | .Err e => .Err e) := by
  rcases ExpandedSum.evaluate c abs s (.Rounded n) len valid converted arranged with
    ⟨last, run, gs, os, ready, path⟩ | ⟨bad, _⟩
  · have prepared : DecimalMean.Prepared xs last n := ⟨⟨_, _, gs, os, ready, path⟩, count⟩
    obtain ⟨k, r, call, best, answer⟩ := DecimalMean.calculate c p view cmp len valid prepared t scale
    rw [← scale] at answer
    exact ⟨last, k, r, run, call, best, answer⟩
  · cases bad

private theorem result_ne (slots : feelite.number.WideSlots) (span : Span) (op : Str) :
    ¬ ∃ n next, SumBoundary.publishSum slots span op (.Err .Unrepresentable) = .ok (.Ok (.Number n), next) := by
  rintro ⟨n, next, call⟩
  unfold SumBoundary.publishSum at call
  obtain ⟨err, _, eq⟩ := NumberStorageProof.bind_returned call
  cases Result.ok_injective eq

theorem terms :
  SampleRatioLeaves.Arithmetic → MeanFinish.Scratch →
  SignedSumAccumulatorSpec.freshVector = .ok SignedSumAccumulatorSpec.empty → Abs →
  DivisionLimbQuotientNarrow.IterCmpPremise → NumberStorageSpec.ExactStoreContracts PublicClassificationPremises.Contracts →
  Sorts sortBy →
  ∀ (span : Span) (op : Str) {V I : Type} {input : Input V I} {src : V}
    {xs : List AggregateTerms.Number} (count : Usize),
    Reads input src xs → count.val = xs.length → 0 < xs.length → xs.length ≤ 2 ^ 20 →
    (∀ x ∈ raw xs, Fits 76 (exactValue x)) →
    (RestatementView.WideReads ∨ ∀ n ∈ xs, RestatementView.IsNarrow n) →
    ∃ v, prepare_terms input count src = .ok v ∧
      let s := alloc.vec.Vec.deref v
      let q := total (raw xs)
      (∃ r, sum s = .ok r ∧ AggregatePublication.ForExactReturn r (fun d =>
        ∀ slots,
          let run := SumBoundary.publishSum slots span op d
          (¬ Fits 76 q → run = SumBoundary.publishSum slots span op (.Err .Unrepresentable)) ∧
          (Fits 76 q → RestatementView.ValidSlots slots → AggregatePublication.PublicationContent d →
            AggregatePublication.PublishedAt slots q d run) ∧
          ((∃ n next, run = .ok (.Ok (.Number n), next)) → Fits 76 q))) ∧
      (∃ n, Denominator n xs.length) ∧
      ∀ n, Denominator n xs.length → ∀ t : I32, ∀ d : ℕ, t.val = -(d : ℤ) →
        ∃ last k r, expanded_sum s (.Rounded n) = .ok (.Ok last) ∧
          feelite_decnum.fixed_division.mean_quotient.calculate last t n = .ok r ∧
          Rounded q xs.length d k ∧ AggregatePublication.ForExactReturn
            (match r with | .Ok v => .Ok (.Wide v) | .Err e => .Err e) (fun answer =>
            ∀ slots,
              let fits := withinRange q xs.length d k ∧ Fits 76 (decimalValue k t.val)
              let run := SumBoundary.publishSum slots span op answer
              (¬ fits → run = SumBoundary.publishSum slots span op (.Err .Unrepresentable)) ∧
              (fits → RestatementView.ValidSlots slots → AggregatePublication.PublicationContent answer →
                AggregatePublication.PublishedAt slots (decimalValue k t.val) answer run) ∧
              ((∃ n next, run = .ok (.Ok (.Number n), next)) → fits)) := by
  intro arithmetic view fresh abs cmp domain order span op V I input src xs count read length pos size valid reads
  obtain ⟨c, p⟩ := AggregateCalls.contracts arithmetic fresh
  obtain ⟨ys, v, call, converted, arranged⟩ := AggregateTerms.prepare_with_padding c.1 order read count length reads
  have len : (raw xs).length = xs.length := by simp [raw]
  have sized := len.trans_le size
  have deref : (alloc.vec.Vec.deref v).val = v.val := Slice.from_val _ _
  have sorted : Arranged ys (alloc.vec.Vec.deref v).val := by rwa [deref]
  obtain ⟨r, sumCall, exactResult⟩ := exact_sum c abs p view _ sized valid converted sorted
  let d := U64.ofNatCore xs.length (size.trans_lt (by decide))
  have den : d.val = xs.length := U64.ofNatCore_val_eq _
  obtain ⟨n, _, get⟩ := p.contracts.nonzero.wrap d (by omega)
  refine ⟨v, call, ⟨r, sumCall, ?_⟩, ⟨n, d, den, get⟩, ?_⟩
  · apply AggregatePublication.for_stored _ r exactResult
    intro answer post slots
    obtain ⟨rejects, success⟩ := AggregatePublication.stored domain slots span op _ answer post
    refine ⟨rejects, success, ?_⟩
    intro ran
    by_contra outside
    rw [rejects outside] at ran
    exact result_ne slots span op ran
  · intro divisor count t scaleDigits scale
    rw [← len] at count
    obtain ⟨last, k, r, run, computed, best, stored⟩ :=
      mean c abs p view cmp _ sized valid converted sorted divisor count t scaleDigits scale
    rw [len] at best stored
    refine ⟨last, k, r, run, computed, best, ?_⟩
    apply AggregatePublication.for_mean _ _ _ _ _ _ stored
    intro answer post slots
    obtain ⟨rejects, success⟩ := AggregatePublication.mean_stored domain slots span op _ _ _ _ _ answer post
    refine ⟨fun outside => rejects (not_and_or.mp outside), fun fit => success fit.1 fit.2, ?_⟩
    intro ran
    by_contra outside
    rw [rejects (not_and_or.mp outside)] at ran
    exact result_ne slots span op ran


end
end Feelite.ExpandedOutput

#print axioms Feelite.ExpandedOutput.terms
