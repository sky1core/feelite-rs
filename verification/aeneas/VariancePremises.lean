import VarianceCaller
import SampleRatioLeafPremiseModel
import ExpLogScalarPremiseModel

namespace Feelite.VariancePremises

open Aeneas Aeneas.Std
open SumDecimalAlignmentSpec (Words)
open DivisionCorePremises (radix wordsValue wordsValue_lt encodeWords encodeWords_length wordsValue_encode)
open VarianceWords (Written Combine clean_trimmed)
open VarianceCalculate (Iteration)
open SampleRatioLeaves (MeanOperations ArithmeticFor)
open ExpLogScalarPremiseModel (MulCarryFor)
open private mulModel mulModelHolds from ExpLogScalarPremiseModel

private theorem trimmed (s : Words) : ∃ u : Usize, DivisionProof.Trimmed s.val u.val := by
  obtain ⟨u, _, h⟩ := DivisionProof.search_used_by DivisionCorePremises.mapOrModel
    ⟨rfl, fun _ _ => rfl⟩ s.val s rfl le_rfl
  exact ⟨u, h⟩

private noncomputable def write (dest : Words) (n : ℕ) : Result (Usize × Words) :=
  let out : Words := Slice.from (encodeWords dest.val.length n)
    (by rw [encodeWords_length]; exact dest.property)
  .ok ((trimmed out).choose, out)

private theorem written (dest : Words) (n : ℕ) (fits : n < radix ^ dest.val.length) :
    Written (write dest n) dest.val.length n := by
  unfold write
  refine ⟨_, _, rfl, ?_, ?_⟩
  · rw [Slice.from_val, encodeWords_length]
  · have full := clean_trimmed (trimmed (Slice.from (encodeWords dest.val.length n)
      (by rw [encodeWords_length]; exact dest.property))).choose_spec
    simpa only [Slice.from_val, wordsValue_encode _ _ fits] using full

private theorem combine : ∃ f, Combine f := by
  refine ⟨fun a b op dest => write dest (match op with
    | .Add => wordsValue a.val + wordsValue b.val
    | .Subtract => wordsValue a.val - wordsValue b.val), ?_⟩
  intro a b sub dest order _ room
  cases sub <;> apply written <;>
    apply lt_of_lt_of_le _ (Nat.pow_le_pow_right (by decide : 0 < radix) room)
  · have h := (wordsValue_lt b.val).trans_le (Nat.pow_le_pow_right (by decide : 0 < radix) order)
    change wordsValue a.val + wordsValue b.val < radix ^ (a.val.length + 1)
    rw [pow_succ]
    exact (Nat.add_lt_add (wordsValue_lt a.val) h).trans_le
      (by rw [← Nat.mul_two]; exact Nat.mul_le_mul_left _ (by decide))
  · exact lt_of_le_of_lt (Nat.sub_le ..) (wordsValue_lt a.val)

private theorem iteration : ∃ f, Iteration f :=
  ⟨fun xs => .ok ⟨xs.slice, 0⟩, fun _ => ⟨_, rfl, rfl⟩⟩

theorem satisfiable :
    ∃ (N W : Type) (mean : MeanOperations N), ∃ carry borrow intoIter iterCmp orderingEq view,
      ∃ (wideGet : W → Result U128) (wideNew : U128 → Result (Option W)), ∃ combineFn eachFn,
      ArithmeticFor mean carry borrow intoIter iterCmp orderingEq view wideGet wideNew ∧
      MulCarryFor mean.multiply ∧ Combine combineFn ∧ Iteration eachFn := by
  obtain ⟨N, W, mean, carry, borrow, intoIter, iterCmp, orderingEq, view, wideGet, wideNew, _, leaves, _⟩ :=
    SampleRatioLeaves.jointlySatisfiable
  obtain ⟨combineFn, hcombine⟩ := combine
  obtain ⟨eachFn, heach⟩ := iteration
  have mac : MulCarryFor mulModel := mulModelHolds
  have simple : AggregateDigitStreamSpec.MulAdd mulModel := by
    intro x y c
    obtain ⟨lo, hi, call, result⟩ := mac x y c 0#u64
    refine ⟨lo, hi, call, ?_⟩
    rw [Nat.mul_comm hi.val]
    exact result
  refine ⟨N, W, { mean with multiply := mulModel }, carry, borrow, intoIter, iterCmp, orderingEq, view, wideGet, wideNew,
    combineFn, eachFn, ?_, mac, hcombine, heach⟩
  exact { leaves with shared := { leaves.shared with multiply := simple } }

end Feelite.VariancePremises
