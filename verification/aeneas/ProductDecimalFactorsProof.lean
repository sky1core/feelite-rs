import ProductDecimalFactorsSplit
import ProductDecimalFactorsRows
import ProductDecimalFactorsArithmetic

namespace Feelite.ProductDecimalFactors

open ProductDecimalFactorsSpec
open DivisionSpec (coefficientValue)
open feelite_decnum (Uint256)

private theorem split_rows {kernel : Kernel} (hs : Split kernel) (xs : List Uint256)
    (hne : ∀ x ∈ xs, coefficientValue x ≠ 0) :
    ∃ rows, List.Forall₂ (fun x r => kernel x = .ok r) xs rows ∧ List.Forall₂ Exact xs rows := by
  induction xs with
  | nil => exact ⟨[], .nil, .nil⟩
  | cons x xs ih =>
    obtain ⟨r, hr, he⟩ := hs x (hne x List.mem_cons_self)
    obtain ⟨rs, hrun, hexact⟩ := ih (fun y hy => hne y (List.mem_cons_of_mem x hy))
    exact ⟨r :: rs, .cons hr hrun, .cons he hexact⟩

theorem product_of_exact {inputs : List Uint256} {rows : List Factors}
    (he : List.Forall₂ Exact inputs rows) : Product inputs rows := by
  obtain ⟨hv, hp, ho, hf⟩ := rows_value he
  have hle := residual_le_stripped rows
  refine ⟨hv.trans (restore_value rows), hp.trans_le hle,
    no_trailing_zero ho hf, ?_, excess_overflow hp⟩
  intro front tail happ overflow
  exact overflow.trans ((prefix_le_residual hp front tail happ).trans hle)

theorem product_correct : ProductStatement := by
  intro hw inputs hne
  obtain ⟨rows, hrun, he⟩ := split_rows (split_correct hw) inputs hne
  exact ⟨rows, hrun, product_of_exact he⟩

#print axioms satisfiable
#print axioms split_correct
#print axioms product_correct

end Feelite.ProductDecimalFactors
