import ProductDecimalFactorsSpec
import DivisionFactors

namespace Feelite.ProductDecimalFactors

open Aeneas Aeneas.Std
open ProductDecimalFactorsSpec DivisionProof
open DivisionSpec (coefficientValue)
open feelite_decnum

theorem satisfiable : Satisfiable := by
  obtain ⟨d, _, hp⟩ := DivisionCorePremises.premisesJointlySatisfiable
  exact ⟨d.divWord, hp.divWord⟩

theorem split_correct : SplitStatement := by
  intro hw input hinput
  obtain ⟨odd, a, h₂, ha, ho, htwos, hodd⟩ :=
    remove_all_factors hw input .Two hinput
  obtain ⟨r, b, h₅, hb, hr, hfives, hfive⟩ :=
    remove_all_factors hw odd .Five ho
  change coefficientValue input = coefficientValue odd * 2 ^ a.val at htwos
  change coefficientValue odd = coefficientValue r * 5 ^ b.val at hfives
  change coefficientValue odd % 2 ≠ 0 at hodd
  refine ⟨(r, a, b), ?_, Nat.pos_of_ne_zero hr, ?_, hfive, ha, hb, ?_⟩
  · simp only [fixed_exact.product.split_factors, h₂, Std.bind_ok]
    change Std.bind (decimal_factors.remove_factors odd .Five 255#u64)
      (fun (x, y) => Result.ok (x, a, y)) = Result.ok (r, a, b)
    rw [h₅, Std.bind_ok]
  · intro h
    apply hodd
    rw [hfives]
    exact Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left (Nat.dvd_of_mod_eq_zero h) _)
  · change coefficientValue input = coefficientValue r * 2 ^ a.val * 5 ^ b.val
    rw [htwos, hfives]
    ac_rfl

end Feelite.ProductDecimalFactors
