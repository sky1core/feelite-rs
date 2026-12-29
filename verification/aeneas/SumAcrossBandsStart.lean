import SumAcrossBandsSpec

namespace Feelite.SumAcrossBands

open SumAcrossBandsSpec
open Aeneas.Std
open SignedSumAccumulatorSpec (Normal value)
open SumBandFoldSpec (cap zero)
open SumGroupsSpec (subtotalSum)

theorem start : StartStatement := by
  intro chain plan edge progress run contracts n d os room length inputs
  have initial : Safe n d 0 (os.headD zero) os.tail ∧
      value (os.headD zero) + subtotalSum os.tail = subtotalSum os := by
    cases os with
    | nil =>
      have emptyWords : zero.words.val = [] := rfl
      have zeroValue : value zero = 0 := by
        change DivisionSpec.decimalValue (SignedSumAccumulatorSpec.signed [] false) (0#i64).val = 0
        simp [SignedSumAccumulatorSpec.signed, DivisionCorePremises.wordsValue, DivisionSpec.decimalValue]
      change Safe n d 0 zero [] ∧ value zero + subtotalSum [] = subtotalSum []
      refine ⟨⟨by simp, ⟨?_, ?_, ?_⟩, ⟨by simp, List.Pairwise.nil⟩, by simp⟩, ?_⟩
      · simp [emptyWords, Normal]
      · simp [emptyWords]
      · intro _
        exact ⟨rfl, rfl⟩
      · rw [zeroValue, zero_add]
    | cons a bs =>
      obtain ⟨good, ordered⟩ := inputs
      obtain ⟨normal, nonempty, size⟩ := good a List.mem_cons_self
      obtain ⟨within, tailOrdered⟩ := List.pairwise_cons.mp ordered
      have tailLength : bs.length ≤ n :=
        Nat.le_trans (Nat.le_succ _) length
      have state : State n d 0 a := by
        refine ⟨normal, ?_, fun emptyWords => (nonempty emptyWords).elim⟩
        simpa only [width, Nat.add_zero] using
          size.trans (Nat.le_add_right (cap n) (SumDecimalAlignmentSpec.count d))
      change Safe n d 0 a bs ∧ value a + subtotalSum bs = subtotalSum (a :: bs)
      refine ⟨⟨by simpa only [Nat.zero_add] using tailLength, state,
        ⟨fun b member => good b (List.mem_cons_of_mem a member), tailOrdered⟩,
        fun b member => Or.inr (within b member)⟩, ?_⟩
      simp only [subtotalSum, List.map_cons, List.sum_cons]
  have trace := chain plan edge progress contracts n d 0 (os.headD zero) os.tail
    (subtotalSum os) room initial.1 initial.2
  exact ⟨trace, run n d 0 (os.headD zero) os.tail (Final n d (subtotalSum os)) trace⟩

end Feelite.SumAcrossBands
