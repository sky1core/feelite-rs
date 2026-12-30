import PowerScaleInputs
import RoundedPowerOperationCoherence

namespace Feelite.PowerBudgetInputs

open Aeneas Aeneas.Std Result
open BoundaryPowerSpec (Number Span)
open BoundarySpec (value)
open PowerOperation
open RoundedPowerDriver (Overflows)
open PowerBudgetExtract.eval.state (Evaluation)
open RestatementView (StoredValue stored ValidSlots IsNarrow WideReads StoreValue)
open feelite.number (WideSlots)

theorem returned_number_with_bounded_input
    (integers : feelite.Feelite.IntegerProjectionPremises.Contracts) (exponents : BoundaryCallerPremises.ExponentContracts)
    (lib : BoundaryFinalStatementTypes.PowerLibraryContracts)
    (kernel : RoundedPowerDriver.KernelStage)
    (bound : RoundedPowerDriver.StageBound) (std : RoundedPowerDriver.CoreUnits)
    (domain : (PublicClassificationPremises.Contracts ∧ PublicClassificationSpec.I64ToI32Contract))
    (option : CheckedOption)
    {state : Evaluation} {input configuredScale ctx} {charges : List Usize}
    {stops : ℕ → Bool} {span : Span} {base exponent : Option Number}
    {remaining left : Usize} {n : Number}
    (run : Evaluation.with_context input configuredScale ctx state.wide_slots = .ok state)
    (debits : Charges state.operations charges remaining)
    (selection : PowerScaleInputs.Selected configuredScale)
    {out : WideSlots}
    (validSlots : ValidSlots state.wide_slots)
    (ret : operate state.wide_slots stops span base exponent state.automatic_scale remaining = .ok ((.value (some n), left), out)) :
  ((∀ n, base = some n ∨ exponent = some n → IsNarrow n) ∨ WideReads) →
  (IsNarrow n ∨ StoreValue) →
  ValidSlots out ∧ (∃ (b e : Number) (x y v : StoredValue) (k : ℤ), base = some b ∧ exponent = some e ∧
      RestatementView.stored b = x ∧ RestatementView.stored e = y ∧ RestatementView.stored n = v ∧ value y = (k : ℚ) ∧
      |k| ≤ 999999999 ∧ (value x ≠ 0 ∨ 0 < k) ∧
      RoundedPowerDriver.Rounded state.automatic_scale.val (value x ^ k) (value v) ∧
      ¬ Overflows state.automatic_scale.val (value x ^ k) ∧
      PublicClassificationSpec.allowedResult (PublicClassificationSpec.coefficientValue v.1.coefficient) v.1.exponent.val v.2) := by
  intro reads content
  obtain ⟨validOut, v, rv, b, e, x, y, k, rb, re, rx, ry, integer, range, valid, rounds, fits, classified⟩ :=
    operate_proved_returned_number integers exponents lib kernel bound std domain
      (PowerScaleInputs.initialized selection run).1
      (power_remaining_bound run (checked_charges option debits)) validSlots ret reads content
  exact ⟨validOut, b, e, x, y, v, k, rb, re, rx, ry, rv, integer, range, valid, rounds, fits, classified⟩

end Feelite.PowerBudgetInputs

#print axioms Feelite.PowerBudgetInputs.returned_number_with_bounded_input
