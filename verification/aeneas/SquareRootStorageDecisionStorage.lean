import SquareRootStorageDecisionSpec
import DivisionIncrement
import SquareRootResultStorageProof

namespace Feelite.SquareRootStorageDecision

open SquareRootStorageDecisionSpec
open Aeneas Aeneas.Std
open DivisionCorePremises (radix wordsValue)
open RestoringSquareRootSpec (Words)
open AggregateDecimalDownshiftSpec (rounded)

private theorem apply_rounding (v : Words) (inc : Bool)
    (space : wordsValue v.val + 1 < radix ^ v.val.length) : ∃ w, Applied v inc w := by
  cases inc with
  | false => exact ⟨v, rfl, rfl, rfl⟩
  | true =>
    obtain ⟨carry, w, run, length, value⟩ := DivisionProof.increment_slice_correct v
    cases carry with
    | false =>
      refine ⟨w, run, length, ?_⟩
      change wordsValue w.val + 0 = wordsValue v.val + 1 at value
      change wordsValue w.val = wordsValue v.val + 1
      simpa only [Nat.add_zero] using value
    | true =>
      change wordsValue w.val + radix ^ v.val.length = wordsValue v.val + 1 at value
      omega

theorem storage : StorageStatement := by
  intro contracts v inc e space domain
  obtain ⟨w, applied, length, value⟩ := apply_rounding v inc space
  let exponent := core.convert.num.FromI128I64.from e
  have exponent_value : exponent.val = e.val := core.convert.num.FromI128I64.from_val_eq e
  refine ⟨w, ⟨applied, length, value⟩, ?_⟩
  intro buffer rootLen rootLength room prefixWords
  obtain ⟨stored, run, correct⟩ :=
    SquareRootResultStorage.statement contracts buffer rootLen exponent room (exponent_value ▸ domain)
  rw [prefixWords] at correct
  change SquareRootResultStorageSpec.Correct (DivisionSpec.decimalValue (wordsValue w.val) exponent.val) stored at correct
  rw [value, exponent_value] at correct
  exact ⟨stored, run, correct⟩

end Feelite.SquareRootStorageDecision
