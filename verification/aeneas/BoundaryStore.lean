import BoundaryCommon
import RootCallers

namespace Feelite.BoundaryCommon

open Aeneas Aeneas.Std DecimalStorage NumberStorageSpec
open RestatementView (StoreValue Run ValidSlots SelectsNarrow value toFixed)
open PublicClassificationSpec (FixedExactDecimal coefficientValue valueOf)
open feelite.number (Number WideSlots)

open private rational_eq_value from BoundaryCommon

def Storage (classificationPremise : Prop) : Prop :=
  ∀ slots span operation (d : FixedExactDecimal),
    PublicClassificationPremises.StorageContracts classificationPremise (Fits 76 (value d)) →
    let run := RootCall.eval.numeric.store slots span operation d
    (Fits 76 (value d) → ValidSlots slots →
      (¬ SelectsNarrow d → StoreValue) →
      Run (ReturnsAt slots d) run (fun (result, out) =>
        ∃ n, result = .Ok n ∧ ExactFields d (n, out))) ∧
    (¬ Fits 76 (value d) →
      run = Aeneas.Std.bind (feelite.eval.numeric.range_overflow span operation)
        (fun e => .ok (.Err e, slots)))

theorem store_rejected (slots : WideSlots) (span : feelite.diagnostic.Span) (operation : Str)
    (d : FixedExactDecimal) (contracts : PublicClassificationPremises.StorageContracts PublicClassificationPremises.Contracts (Fits 76 (value d)))
    (outside : ¬ Fits 76 (value d)) :
    RootCall.eval.numeric.store slots span operation d =
      Std.bind (feelite.eval.numeric.range_overflow span operation) (fun e => .ok (.Err e, slots)) := by
  rw [← rational_eq_value d] at contracts outside
  obtain ⟨_, _, _, _, rejected⟩ := DecimalStoredNumber.storage d contracts
  have run : RootCall.number.decimal_text.stored_number d = .ok none := rejected outside
  simp only [RootCall.eval.numeric.store, run, Std.bind_ok, RootCall.eval.numeric.range_overflow]

theorem store : Storage PublicClassificationPremises.Contracts := by
  intro slots span operation d contracts
  refine ⟨?_, store_rejected slots span operation d contracts⟩
  intro fit valid content
  have domain : Fits 76 (DecimalStoredNumber.rational d) := by rw [rational_eq_value]; exact fit
  have library : PublicClassificationPremises.StorageContracts PublicClassificationPremises.Contracts
      (Fits 76 (DecimalStoredNumber.rational d)) := by rw [rational_eq_value]; exact contracts
  obtain ⟨classification, _, classified, someCase, _⟩ := DecimalStoredNumber.storage_selected d library
  obtain ⟨selected, stored, _, select⟩ := someCase domain
  have call : RootCall.number.decimal_text.stored_number d = .ok (some selected) := stored
  have exactRun : Number.from_exact slots d = feelite.number.NumberStorage.place selected slots := by
    simp only [Number.from_exact, classified, select, Std.bind_ok]
  have checked := NumberStorageProof.from_exact (classifyNumber_holds contracts.classification)
    (contracts.exponent fit) slots d valid content
  rw [exactRun] at checked
  unfold RootCall.eval.numeric.store
  rw [call, Std.bind_ok]
  exact NumberStorageProof.run_map checked (fun value h => ⟨value.1, rfl, h⟩)

theorem store_of_classification {classificationPremise : Prop}
    (contracts : classificationPremise → PublicClassificationPremises.Contracts) : Storage classificationPremise := by
  intro slots span operation d h
  exact store slots span operation d
    ⟨contracts h.classification, h.exponent, h.branch, h.fromResidual⟩

noncomputable def finish (slots : WideSlots) (span : feelite.diagnostic.Span) (operation : Str)
    (mapped : core.result.Result FixedExactDecimal Failure) :
    Result (core.result.Result Number Failure × WideSlots) := do
  match mapped with
  | .Ok d => RootCall.eval.numeric.store slots span operation d
  | .Err failure => .ok (.Err failure, slots)

theorem finish_ok :
    ∀ slots span operation d,
      finish slots span operation (.Ok d) = RootCall.eval.numeric.store slots span operation d :=
  fun _ _ _ _ => rfl

theorem finish_err :
  ∀ slots span operation (failure : Result Failure),
    (do
      let err ← failure
      finish slots span operation (.Err err)) =
    (do
      let err ← failure
      .ok (.Err err, slots)) :=
  fun _ _ _ _ => rfl

end Feelite.BoundaryCommon
