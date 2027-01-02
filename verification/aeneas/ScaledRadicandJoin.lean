import ScaledRadicandSpec
import SquareRootStorageDecisionProof
import AggregateDigitStreamAppend
import SquareRootResultStoragePremises

namespace Feelite.ScaledRadicand

open Aeneas Aeneas.Std
open ScaledRadicandSpec
open DivisionCorePremises (encodeWords_length wordsValue wordsValue_encode wordsValue_lt)
open private divWordModel from DivisionCorePremises
open AggregateDecimalExpansionSpec (blocks)
open core.convert.num.FromU128U64 (from_val_eq)

private theorem dropDivision (words : AggregateDecimalDownshiftSpec.Words) (divisor : U64)
    (positive : 0 < divisor.val) :
    ∃ r q, divWordModel words divisor = .ok (r, q) ∧ q.val.length = words.val.length ∧
      wordsValue words.val = wordsValue q.val * divisor.val + r.val ∧ r.val < divisor.val := by
  rw [divWordModel, dite_eq_left positive]
  refine ⟨_, _, rfl, ?_, ?_, Nat.mod_lt _ positive⟩
  · rw [Slice.from_val, encodeWords_length]
  · rw [Slice.from_val, wordsValue_encode]
    · let n := wordsValue words.val
      change n = n / divisor.val * divisor.val + n % divisor.val
      rw [Nat.mul_comm (_ / divisor.val) divisor.val, Nat.add_comm, Nat.mod_add_div]
    · exact (Nat.div_le_self ..).trans_lt (wordsValue_lt words.val)

theorem satisfiable : Satisfiable := by
  refine ⟨?_, AggregateDigitStream.satisfiable⟩
  obtain ⟨r, hr⟩ := RestoringSquareRoot.satisfiable
  obtain ⟨s, hs⟩ := SquareRootResultStorage.satisfiable
  let store := { s with rPosition := r.rPosition, mapOr := r.mapOr }
  refine ⟨r, store, divWordModel, hr, ?_, ?_, rfl, rfl⟩
  · exact ⟨hr.rPosition, hr.mapOr, hs.normalize⟩
  · refine ⟨hr.rPosition, hr.mapOr, ?_⟩
    rintro words divisor _ ⟨k, _, _, hk⟩
    exact dropDivision words divisor (hk ▸ (by positivity : 0 < 10 ^ k))

theorem prepare (cut : CutStatement) (divide : DivisionStatement)
    (digits : DigitStatement) (scale : ScaleStatement) : PreparationStatement := by
  intro contracts s d i j k h positive down up space
  obtain ⟨w, a, b, sticky, trimmed⟩ := cut contracts.2.1 s k
  obtain ⟨q, r, division⟩ := divide contracts.2.1 w d positive
  have length : q.val.length ≤ s.val.length := by
    rw [division.pair.length]
    exact trimmed.length
  have room : h ≠ 0 → q.val.length + blocks h < Usize.max := by
    intro active
    exact lt_of_le_of_lt (Nat.add_le_add_right length _) (space active)
  obtain ⟨v, t, steps⟩ := digits contracts.2.1 contracts.2.2 q r d h division.pair.bound room
  have expansion : wordsValue w.val * 10 ^ h = wordsValue v.val * d.val + t.val := by
    rw [division.pair.value]
    exact steps.value
  refine ⟨v.slice, t, b, a, sticky, ⟨w, q, r, v, trimmed, division, steps, rfl⟩, ?_,
    ⟨by simpa only [from_val_eq] using steps.bound, trimmed.bound, trimmed.leading⟩, ?_⟩
  · exact steps.length.trans (Nat.add_le_add_right length _)
  · change SquareRootStorageDecisionSpec.Scaled _ _
      (SquareRootMidpointSpec.num (wordsValue v.val) _ _ _ _) _
    simpa only [SquareRootMidpointSpec.num, SquareRootMidpointSpec.den, from_val_eq] using
      scale _ _ _ _ _ _ _ _ _ _ positive down up trimmed.value trimmed.bound expansion

theorem composed (preparation : PreparationStatement) (layout : LayoutStatement)
    (domain : DomainStatement) : Statement := by
  intro contracts s d i j k h e positive _ _ down up space
  obtain ⟨input, t, b, a, sticky, prepared⟩ :=
    preparation contracts s d i j k h positive down up space
  refine ⟨input, t, b, a, sticky, prepared, ?_⟩
  intro index
  obtain ⟨_, existsLayout, buffers⟩ := layout input index
  refine ⟨existsLayout, ?_⟩
  intro root rem trial shape
  obtain ⟨initial, width, spare⟩ := buffers root rem trial shape
  simpa only [from_val_eq] using
    SquareRootStorageDecision.statement contracts.1 input root rem trial initial width spare
      (core.convert.num.FromU128U64.from d) (core.convert.num.FromU128U64.from t) b k.val a sticky prepared.parts (wordsValue s.val) i j e
      (by simpa only [from_val_eq] using prepared.scale.value) (domain e)

end Feelite.ScaledRadicand
