import ProductDecimalFactorsSpec

namespace Feelite.ProductDecimalFactorsChecks

open Aeneas.Std (Result)
open ProductDecimalFactorsSpec (Exact Factors Kernel Split fives residual stripped twos)
open DivisionCorePremises (encode256)
open DivisionSpec (coefficientValue)

theorem split_rejects_constant (result : Result Factors) : ¬ Split (fun _ => result) := by
  intro split
  have one : coefficientValue (encode256 1) = 1 := by decide +kernel
  have two : coefficientValue (encode256 2) = 2 := by decide +kernel
  obtain ⟨outOne, returnsOne, exactOne⟩ := split (encode256 1) (by rw [one]; decide)
  obtain ⟨outTwo, returnsTwo, exactTwo⟩ := split (encode256 2) (by rw [two]; decide)
  have sameOutput := Result.ok_injective (returnsOne.symm.trans returnsTwo)
  subst outTwo
  have sameValue := exactOne.value.trans exactTwo.value.symm
  rw [one, two] at sameValue
  contradiction

theorem split_rejects_always_failing (kernel : Kernel)
    (fails : ∀ input out, kernel input ≠ .ok out) : ¬ Split kernel := by
  intro split
  obtain ⟨out, returns, _⟩ := split (encode256 1) (by decide +kernel)
  exact fails (encode256 1) out returns

theorem exact_rejects_insufficient_exponents :
    (let out : Factors := (encode256 2, 1#u32, 0#u32)
     coefficientValue (encode256 4) =
       coefficientValue out.1 * 2 ^ out.2.1.val * 5 ^ out.2.2.val ∧
     ¬ Exact (encode256 4) out) ∧
    (let out : Factors := (encode256 5, 0#u32, 1#u32)
     coefficientValue (encode256 25) =
       coefficientValue out.1 * 2 ^ out.2.1.val * 5 ^ out.2.2.val ∧
     ¬ Exact (encode256 25) out) := by
  exact ⟨⟨by decide +kernel, fun h => h.odd (by decide +kernel)⟩,
    ⟨by decide +kernel, fun h => h.noFive (by decide +kernel)⟩⟩

theorem exact_rejects_spurious_factors :
    ¬ Exact (encode256 3) (encode256 1, 1#u32, 1#u32) := by
  intro h
  have wrongValue : (3 : Nat) = 10 := h.value
  exact (by decide : (3 : Nat) ≠ 10) wrongValue

theorem stripped_overflow_without_early_conditions :
    let a := encode256 (5 ^ 110)
    let b := encode256 5
    let first : Factors := (encode256 1, 0#u32, 110#u32)
    let second : Factors := (encode256 1, 0#u32, 1#u32)
    let rows := [first, second]
    coefficientValue a = 5 ^ 110 ∧ coefficientValue b = 5 ∧
    Exact a first ∧ Exact b second ∧
    (∀ front tail, rows = front ++ tail → residual front < 2 ^ 256) ∧
    residual rows = 1 ∧ twos rows = 0 ∧ fives rows = 111 ∧
    ¬ (255 < twos rows - fives rows ∨ 255 < fives rows - twos rows) ∧
    stripped rows = 5 ^ 111 ∧ stripped rows % 10 ≠ 0 ∧ 2 ^ 256 ≤ stripped rows := by
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_, ?_, by decide +kernel⟩
  · constructor <;> decide +kernel
  · constructor <;> decide +kernel
  · intro front tail parts
    rcases List.cons_eq_append_iff.mp parts with ⟨rfl, _⟩ | ⟨rest, rfl, suffix⟩
    · decide +kernel
    rcases List.append_eq_singleton_iff.mp suffix.symm with ⟨rfl, _⟩ | ⟨rfl, _⟩
    · decide +kernel
    · decide +kernel

end Feelite.ProductDecimalFactorsChecks

#print axioms Feelite.ProductDecimalFactorsChecks.split_rejects_constant
#print axioms Feelite.ProductDecimalFactorsChecks.split_rejects_always_failing
#print axioms Feelite.ProductDecimalFactorsChecks.exact_rejects_insufficient_exponents
#print axioms Feelite.ProductDecimalFactorsChecks.exact_rejects_spurious_factors
#print axioms Feelite.ProductDecimalFactorsChecks.stripped_overflow_without_early_conditions
