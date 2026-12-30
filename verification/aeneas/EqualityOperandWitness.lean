import EqualityOperandSpec

namespace Feelite.EqualityOperand

open Aeneas Aeneas.Std EqualityOperandSpec

theorem satisfiable : Satisfiable := by
  refine ⟨Kind, fun x => Result.ok (kind x),
    fun x y => Result.ok (decide (x = y)), ?_⟩
  intro a b
  simp only [bind_ok]

end Feelite.EqualityOperand
