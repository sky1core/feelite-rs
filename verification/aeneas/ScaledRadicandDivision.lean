import ScaledRadicandSpec
import WordDivisionTraversal

namespace Feelite.ScaledRadicand

open Aeneas Aeneas.Std
open ScaledRadicandSpec
open RestoringSquareRootSpec (Words)
open DivisionCorePremises (wordsValue)
open feelite_decnum

private theorem pair_values {w q : Words} {d r : U64} (positive : 0 < d.val)
    (pair : Pair w d q r) :
    wordsValue w.val / d.val = wordsValue q.val ∧ wordsValue w.val % d.val = r.val := by
  apply (Nat.div_mod_unique positive).2
  refine ⟨?_, pair.bound⟩
  rw [Nat.add_comm, Nat.mul_comm d.val]
  exact pair.value.symm

private theorem pair_unique {w q q' : Words} {d r r' : U64} (positive : 0 < d.val)
    (pair : Pair w d q r) (other : Pair w d q' r') : q' = q ∧ r' = r := by
  obtain ⟨quotient, remainder⟩ := pair_values positive pair
  obtain ⟨otherQuotient, otherRemainder⟩ := pair_values positive other
  refine ⟨?_, (UScalar.eq_equiv r' r).2 (otherRemainder.symm.trans remainder)⟩
  apply Slice.ext
  exact DivisionProof.wordsValue_injective (other.length.trans pair.length.symm)
    (otherQuotient.symm.trans quotient)

theorem division_positive : PositiveDivisionStatement := by
  intro w d positive
  obtain ⟨r, q, run, length, value, bound⟩ := WordDivisionTraversal.divide w d positive
  have pair : Pair w d q r := ⟨length, value, bound⟩
  exact ⟨q, r, ⟨pair, fun _ _ => pair_unique positive pair, fun _ => run⟩, run⟩

theorem division : DivisionStatement := by
  intro _ w d positive
  obtain ⟨q, r, result, _⟩ := division_positive w d positive
  exact ⟨q, r, result⟩

theorem division_run {w q : Words} {d r : U64} (result : Division w d q r) :
    div_word.div_word_in_place w d = .ok (r, q) := by
  obtain ⟨q', r', other, run⟩ := division_positive w d (Nat.zero_lt_of_lt result.pair.bound)
  obtain ⟨rfl, rfl⟩ := result.unique q' r' other.pair
  exact run

theorem prepared_steps : PreparedStepsStatement := by
  intro s d i j k h input t b a sticky prepared
  obtain ⟨w, q, r, v, cut, result, digits, data⟩ := prepared.steps
  exact ⟨w, q, r, v, cut, result.pair, division_run result, digits, data⟩

end Feelite.ScaledRadicand
