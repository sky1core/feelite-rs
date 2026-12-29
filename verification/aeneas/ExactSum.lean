import ExpandedSum
import AggregateContracts
import AggregateArithmetic
import DivisionExtractedWords.DivisionExtractedWordProof

namespace Feelite.ExactSum

open Aeneas Aeneas.Std
open SumGroupsSpec (Decimal Group Converted Arranged)
open SumBandFoldSpec (total)
open SumAcrossBandsSpec (Final)
open DivisionSpec (exactValue FitsStorage)
open DecimalStorage (Fits)
open BandSplitExtract.eval.builtin_aggregate (expanded_sum)
open feelite_decnum.wide.mean (store_sum)
open StoredResultSpec (Stored)

noncomputable section

def Outcome (xs : Group) (s : Slice Decimal) : Prop :=
  (∃ last, expanded_sum s .Exact = .ok (.Ok last) ∧ Final xs.length 151 (total xs) last ∧
    ∃ r, store_sum last = .ok r ∧
      Stored (total xs) (match r with | .Ok d => .Ok (.Wide d) | .Err e => .Err e)) ∨
  (expanded_sum s .Exact = .ok (.Err .Unrepresentable) ∧ ¬ FitsStorage (total xs))

def Checks.paths : Prop :=
  SumGroupsSpec.Contracts → BandGuard.Abs → MeanKernelSpec.Premises → MeanFinish.Scratch →
  ∀ {xs ys : Group} (s : Slice Decimal), xs.length ≤ 2 ^ 20 →
    (∀ x ∈ xs, Fits 76 (exactValue x)) → Converted xs ys → Arranged ys s.val → Outcome xs s

theorem paths : Checks.paths := by
  intro c abs p view xs ys s len valid converted arranged
  rcases ExpandedSum.evaluate c abs s .Exact len valid converted arranged with
    ⟨last, run, prep⟩ | ⟨_, outside, stop⟩
  · refine .inl ⟨last, run, ExpandedSum.final c len valid prep, ?_⟩
    obtain ⟨gs, os, ready, path⟩ := prep
    obtain ⟨r, store, post, _⟩ :=
      ((DecimalSum.paths c p view xs len valid).2 ys _ gs os ready).2.2.2 last path
    exact ⟨r, store, post⟩
  · exact .inr ⟨stop, outside⟩

def ResultOf.kernel : Prop :=
  DivisionExtractedWordProof.WordsView → SignedSumAccumulatorSpec.freshVector = .ok SignedSumAccumulatorSpec.empty →
  BandGuard.Abs →
  ∀ {xs ys : Group} (s : Slice Decimal), xs.length ≤ 2 ^ 20 →
    (∀ x ∈ xs, Fits 76 (exactValue x)) → Converted xs ys → Arranged ys s.val →
    Outcome xs s ∧
      ((∃ last d, expanded_sum s .Exact = .ok (.Ok last) ∧ store_sum last = .ok (.Ok d)) ↔
        FitsStorage (total xs))

def Checks.kernel : Prop :=
  SampleRatioLeaves.Arithmetic → ResultOf.kernel

theorem kernel : Checks.kernel := by
  intro arithmetic view fresh abs xs ys s len valid converted arranged
  obtain ⟨c, p⟩ := AggregateCalls.contracts arithmetic fresh
  have result := paths c abs p view s len valid converted arranged
  refine ⟨result, ?_⟩
  rcases result with ⟨last, run, _, r, store, post⟩ | ⟨stop, outside⟩
  · constructor
    · rintro ⟨w, d, call, output⟩
      cases Result.ok_injective (run.symm.trans call)
      cases Result.ok_injective (store.symm.trans output)
      exact (DivisionProof.stored_iff_fits _).1 ⟨_, post.1⟩
    · intro fit
      cases r with
      | Ok d => exact ⟨last, d, run, store⟩
      | Err e =>
        cases e
        exact False.elim (post fit)
  · constructor
    · rintro ⟨w, d, call, _⟩
      cases Result.ok_injective (stop.symm.trans call)
    · exact fun fit => False.elim (outside fit)

def Checks.kernelFromWords : Prop :=
  AggregateArithmetic.Calls → ResultOf.kernel

theorem kernelFromWords : Checks.kernelFromWords :=
  fun base => kernel (AggregateArithmetic.arithmetic base)

end
end Feelite.ExactSum

#print axioms Feelite.ExactSum.paths
#print axioms Feelite.ExactSum.kernel
#print axioms Feelite.ExactSum.kernelFromWords
