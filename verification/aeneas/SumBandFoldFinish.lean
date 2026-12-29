import SumBandFoldSpec
import SignedSumAccumulatorLex
import DivisionNormalize

namespace Feelite.SumBandFold

open SumBandFoldSpec
open Aeneas Aeneas.Std
open feelite_decnum.wide (Wide)
open SignedSumAccumulatorSpec (Normal signed value)
open DivisionCorePremises (wordsValue)
open DivisionSpec (FixedExactDecimal decimalValue)

private theorem trace_finish (xs : List FixedExactDecimal) (P Q : Wide → Prop)
    (finishOut : ∀ out, P out → Q out) (i : Nat) (a : Wide)
    (trace : Trace i a xs P) : Trace i a xs Q ∧ ∃ out, Q out := by
  induction xs generalizing i a with
  | nil =>
    change P a at trace
    exact ⟨finishOut a trace, a, finishOut a trace⟩
  | cons x xs ih =>
    change Step i a x (fun out => Trace (i + 1) out xs P) at trace
    obtain ⟨v, p, plan, scratch, edges⟩ := trace
    have next (work) (valid : Scratch v p work) :
        ∃ rhs out, Edge i a x v p work rhs out ∧
          (Trace (i + 1) out xs Q ∧ ∃ last, Q last) := by
      obtain ⟨rhs, out, edge, rest⟩ := edges work valid
      exact ⟨rhs, out, edge, ih (i + 1) out rest⟩
    constructor
    · change Step i a x (fun out => Trace (i + 1) out xs Q)
      refine ⟨v, p, plan, scratch, ?_⟩
      intro work valid
      obtain ⟨rhs, out, edge, rest⟩ := next work valid
      exact ⟨rhs, out, edge, rest.1⟩
    · obtain ⟨work, valid⟩ := scratch
      obtain ⟨_, _, _, rest⟩ := next work valid
      exact rest.2

private theorem value_zero_iff {a : Wide} (normal : Normal a.words.val) :
    value a = 0 ↔ a.words.val = [] := by
  have magnitudeZero : wordsValue a.words.val = 0 ↔ a.words.val = [] := by
    constructor
    · intro magnitude
      by_contra nonempty
      have longer : ([] : List U64).length < a.words.val.length :=
        Nat.pos_of_ne_zero (fun h => nonempty (List.length_eq_zero_iff.mp h))
      have positive := SignedSumAccumulator.shorter normal longer
      rw [DivisionProof.words_nil, magnitude] at positive
      exact (Nat.lt_irrefl 0) positive
    · intro emptyWords
      rw [emptyWords, DivisionProof.words_nil]
  have signedZero : signed a.words.val a.negative = 0 ↔ a.words.val = [] := by
    cases a.negative <;> simpa [signed] using magnitudeZero
  unfold value
  rw [DivisionProof.decimalValue_eq, mul_eq_zero]
  have powerNonzero : (10 : ℚ) ^ a.exponent.val ≠ 0 := zpow_ne_zero _ (by decide)
  simpa [powerNonzero] using signedZero

theorem finish : FinishStatement := by
  intro xs trace
  have zeroValue : value zero = 0 := by
    change decimalValue (signed [] false) (0#i64).val = 0
    rw [DivisionProof.decimalValue_eq]
    simp [signed]
  refine trace_finish xs _ (Final xs) ?_ 0 zero trace
  intro out result
  obtain ⟨valid, equal⟩ := result
  have exactTotal : value out = total xs := by simpa [zeroValue] using equal
  have emptyIff : total xs = 0 ↔ out.words.val = [] := by
    rw [← exactTotal]
    exact value_zero_iff valid.1
  exact ⟨valid, exactTotal, emptyIff, fun h => valid.2.2 (emptyIff.mp h)⟩

end Feelite.SumBandFold
