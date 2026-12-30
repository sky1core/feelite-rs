import RestoringSquareRootSpec

namespace Feelite.RestoringSquareRootChecks

open Aeneas Aeneas.Std
open RestoringSquareRootSpec
open DivisionCorePremises (wordsValue)

private def oneWord (w : U64) : Words := Slice.from [w] (by simp; scalar_tac)
private def twoWords (w : U64) : Words := Slice.from [w, 0#u64] (by simp; scalar_tac)

private theorem inputs (w : U64) :
    Inputs (oneWord w) (oneWord 0#u64) (twoWords 0#u64) (twoWords 9#u64) := by
  constructor
  · change 32 ≤ Usize.max
    scalar_tac
  · exact Nat.le_succ _
  · exact Nat.lt_succ_self _
  · rfl
  · rfl
  · rfl

theorem rejects_constant (r : Result Outputs) : ¬ Target (fun _ _ _ _ => r) := by
  intro h
  obtain ⟨a, ha, ca⟩ := h _ _ _ _ (inputs 0#u64)
  obtain ⟨b, hb, cb⟩ := h _ _ _ _ (inputs 1#u64)
  have same := Result.ok_injective (ha.symm.trans hb)
  subst b
  exact (by decide : (0 : Nat) ≠ 1) (ca.exact.trans cb.exact.symm)

theorem rejects_failure (f : Kernel) (fails : ∀ x q r t out, f x q r t ≠ .ok out) :
    ¬ Target f := by
  intro h
  obtain ⟨out, run, _⟩ := h _ _ _ _ (inputs 1#u64)
  exact fails _ _ _ _ out run

theorem rejects_small_root :
    wordsValue (oneWord 4#u64).val =
      wordsValue (oneWord 1#u64).val ^ 2 + wordsValue (twoWords 3#u64).val ∧
    ¬ Correct (oneWord 4#u64) (oneWord 0#u64) (twoWords 0#u64) (twoWords 9#u64)
      (oneWord 1#u64, twoWords 3#u64, twoWords 5#u64) := by
  refine ⟨rfl, fun h => ?_⟩
  exact (by decide : ¬ (3 : Nat) ≤ 2) h.bound

theorem maximal_remainder :
    Correct (oneWord 3#u64) (oneWord 0#u64) (twoWords 0#u64) (twoWords 9#u64)
      (oneWord 1#u64, twoWords 2#u64, twoWords 1#u64) := by
  constructor <;> decide +kernel

end Feelite.RestoringSquareRootChecks

#print axioms Feelite.RestoringSquareRootChecks.rejects_constant
#print axioms Feelite.RestoringSquareRootChecks.rejects_failure
#print axioms Feelite.RestoringSquareRootChecks.rejects_small_root
#print axioms Feelite.RestoringSquareRootChecks.maximal_remainder
