import SignedSumAccumulatorSpec
import SumDecimalAlignmentPremises

namespace Feelite.SignedSumAccumulator

open Aeneas Aeneas.Std
open SignedSumAccumulatorSpec
open DivisionCorePremises (radix wordsValue encodeWords encodeWords_length wordsValue_encode wordsValue_lt)

private def trimHighZeros (xs : List U64) : List U64 :=
  (xs.reverse.dropWhile (fun w => w.val == 0)).reverse

private theorem wordsValue_append_zero (xs : List U64) (w : U64) (hw : w.val = 0) :
    wordsValue (xs ++ [w]) = wordsValue xs := by
  induction xs with
  | nil => simp [wordsValue, hw]
  | cons x xs ih =>
    change x.val + radix * wordsValue (xs ++ [w]) = x.val + radix * wordsValue xs
    rw [ih]

private theorem trimHighZeros_spec (xs : List U64) :
    (trimHighZeros xs).length ≤ xs.length ∧ Normal (trimHighZeros xs) ∧
      wordsValue (trimHighZeros xs) = wordsValue xs := by
  induction xs using List.reverseRecOn with
  | nil => simp [trimHighZeros, Normal]
  | append_singleton xs w ih =>
    by_cases hw : w.val = 0
    · have htrim : trimHighZeros (xs ++ [w]) = trimHighZeros xs := by
        simp [trimHighZeros, List.reverse_append, hw]
      rw [htrim, wordsValue_append_zero xs w hw]
      exact ⟨by simpa using Nat.le_trans ih.1 (Nat.le_succ xs.length), ih.2⟩
    · have htrim : trimHighZeros (xs ++ [w]) = xs ++ [w] := by
        simp [trimHighZeros, List.reverse_append, hw]
      rw [htrim]
      refine ⟨le_rfl, ?_, rfl⟩
      intro last hlast
      have heq : w = last := by simpa using hlast
      rwa [← heq]

private theorem natAbs_signed (xs : List U64) (negative : Bool) :
    (signed xs negative).natAbs = wordsValue xs := by
  cases negative <;> simp [signed]

private theorem sum_fits (xs ys : List U64) (leftSign rightSign : Bool) :
    (signed xs leftSign + signed ys rightSign).natAbs < radix ^ (max xs.length ys.length + 1) := by
  let n := max xs.length ys.length
  have radixPositive : 0 < radix := by decide
  have leftFits : wordsValue xs < radix ^ n :=
    (wordsValue_lt xs).trans_le (Nat.pow_le_pow_right radixPositive (le_max_left _ _))
  have rightFits : wordsValue ys < radix ^ n :=
    (wordsValue_lt ys).trans_le (Nat.pow_le_pow_right radixPositive (le_max_right _ _))
  calc
    _ ≤ wordsValue xs + wordsValue ys := by
      simpa only [natAbs_signed] using Int.natAbs_add_le (signed xs leftSign) (signed ys rightSign)
    _ < radix ^ n + radix ^ n := Nat.add_lt_add leftFits rightFits
    _ = radix ^ n * 2 := (Nat.mul_two _).symm
    _ ≤ radix ^ (n + 1) := by
      rw [pow_succ]
      exact Nat.mul_le_mul_left _ (by decide)

private def addModel : Add := fun a negative b =>
  let width := max a.val.length b.words.val.length + 1
  let sum := signed a.val negative + signed b.words.val b.negative
  let words := trimHighZeros (encodeWords width sum.natAbs)
  if fits : width ≤ Usize.max then
    .ok (decide (sum < 0), alloc.vec.Vec.from words (by
      calc
        words.length ≤ (encodeWords width sum.natAbs).length := (trimHighZeros_spec _).1
        _ = width := encodeWords_length _ _
        _ ≤ Usize.max := fits))
  else .fail .maximumSizeExceeded

private theorem addModel_satisfies : Addition addModel := by
  intro a negative b _ _ leftFits rightFits
  let width := max a.val.length b.words.val.length + 1
  let sum := signed a.val negative + signed b.words.val b.negative
  have widthFits : width ≤ Usize.max := Nat.succ_le_of_lt (Nat.max_lt.2 ⟨leftFits, rightFits⟩)
  have sumFits : sum.natAbs < radix ^ width := sum_fits _ _ _ _
  rw [addModel, dite_eq_left widthFits]
  refine ⟨_, _, rfl, ?_, ?_⟩
  · rw [alloc.vec.Vec.from_val]
    exact (trimHighZeros_spec _).2.1
  · rw [alloc.vec.Vec.from_val, signed, (trimHighZeros_spec _).2.2, wordsValue_encode _ _ sumFits]
    simp only [decide_eq_true_eq]
    split
    · rename_i h
      exact (Int.eq_neg_natAbs_of_nonpos (Int.le_of_lt h)).symm
    · rename_i h
      exact Int.natAbs_of_nonneg (Int.le_of_not_gt h)

theorem satisfiable : Satisfiable := by
  obtain ⟨align, alignContract⟩ := SumDecimalAlignment.satisfiable
  refine ⟨align, (fun ⟨a⟩ ⟨b⟩ => .ok (lex a.slice.val b.slice.val)),
    (fun a b => .ok (decide (a = b))), .ok empty,
    (fun fresh a => do
      let replacement ← fresh
      .ok (a, replacement)), addModel, alignContract,
    ⟨fun _ _ _ _ _ => rfl, fun _ _ => rfl⟩, ⟨rfl, ?_, addModel_satisfies⟩⟩
  intro a
  rw [Std.bind_ok]

end Feelite.SignedSumAccumulator
