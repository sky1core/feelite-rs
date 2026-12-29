import ScalarDivision
import BoundaryModuloProof

namespace Feelite.ScalarModulo

open Aeneas Aeneas.Std
open BoundarySpec BoundaryCallerSpec
open RestatementView (stored ValidSlots WideReads IsNarrow Run StoreValue SelectsNarrow toFixed)
open feelite.Feelite
open feelite.number (WideSlots)
open OperandCall.value (Value)
open feelite.feelite_decnum (DecimalScale)
open ScalarExtract.eval.builtin_scalar (evaluate)
open ScalarExtract.eval.builtin_binding (check_numeric_arguments)
open ScalarDivision (pair arguments)
open OperatorOperands (inject wrap wrap_ok)
open PowerDiagnostics (Text numeric overflow range_error)
open feelite.eval.builtin_scalar (modulo issue)

noncomputable section

def Checks.rejected : Prop :=
  ∀ (slots : WideSlots) (s : DecimalScale) (op : Str) (xs : Slice Value) (span : Span) (failure : Failure),
    arguments span op xs = .ok (.Err failure) →
    evaluate slots s .Modulo op xs span = .ok (.Err failure, slots)

theorem rejected : Checks.rejected := by
  intro slots
  exact ScalarPair.rejected slots .modulo

def Checks.dispatch : Prop :=
  ∀ (slots : WideSlots) (s : DecimalScale) (op : Str) (x y : Option Number) (span : Span),
    let xs := pair (inject x) (inject y)
    evaluate slots s .Modulo op xs span = (do
      let checked ← check_numeric_arguments span op .Two xs
      match checked with
      | .Err failure => .ok (.Err failure, slots)
      | .Ok _ =>
        match x, y with
        | some a, some b => wrap (modulo slots span op a b)
        | _, _ => failedWithSlots slots (issue span op (toStr "INVALID_ARGUMENT")
            (toStr "this numeric argument does not accept null")))

theorem dispatch : Checks.dispatch := by
  intro slots
  exact ScalarPair.dispatch slots .modulo

def Checks.null_argument : Prop :=
  Text → ∀ (slots : WideSlots) (s : DecimalScale) (op : Str) (x y : Option Number)
      (span : Span),
    arguments span op (pair (inject x) (inject y)) = .ok (.Ok ()) →
    x = none ∨ y = none →
    evaluate slots s .Modulo op (pair (inject x) (inject y)) span =
      .ok (.Err (numeric span op (toStr "INVALID_ARGUMENT")
        (toStr "this numeric argument does not accept null")), slots)

theorem null_argument : Checks.null_argument := by
  intro text slots
  exact ScalarPair.null_argument text slots .modulo

noncomputable def remainderKernel (a b : Number) := do
  let left ← feelite.number.Number.exact_operand_ref a
  let right ← feelite.number.Number.exact_operand_ref b
  feelite.feelite_decnum.fixed_modulo.decimal_modulo left right

def Checks.remainder : Prop :=
  Text → feelite.Feelite.DecimalModuloPremises.Contracts →
    PublicClassificationPremises.StorageContracts DecimalClassificationProved.Calls True →
    ∀ (slots : feelite.number.WideSlots) (s : DecimalScale) (op : Str) (a b : Number) (span : Span),
    (WideReads ∨ IsNarrow a ∧ IsNarrow b) →
    arguments span op (pair (.Number a) (.Number b)) = .ok (.Ok ()) →
    let r := BoundarySpec.remainder (RestatementView.value (stored a).1) (RestatementView.value (stored b).1)
    let run := evaluate slots s .Modulo op (pair (.Number a) (.Number b)) span
    (RestatementView.value (stored b).1 = 0 → run = .ok (.Err (numeric span op (toStr "DIVISION_BY_ZERO")
      (toStr "modulo is undefined for a zero divisor")), slots)) ∧
    (RestatementView.value (stored b).1 ≠ 0 →
      ((∃ d, remainderKernel a b = .ok (.Ok d)) → BoundaryCallerPremises.OkOrElsePremise @feelite.core.option.Option.ok_or_else) →
      DecimalStorage.Fits 76 r → ∃ d, remainderKernel a b = .ok (.Ok d) ∧
      (ValidSlots slots → (¬ SelectsNarrow (toFixed d) → StoreValue) →
        Run (SelectsNarrow (toFixed d) ∨ NumberStorageSpec.StorageReturnsAt slots d) run
          (fun (out, next) => ValidSlots next ∧ ∃ n, out = .Ok (.Number n) ∧ Holds (stored n) r))) ∧
    (RestatementView.value (stored b).1 ≠ 0 →
      ((∃ d, remainderKernel a b = .ok (.Ok d)) → BoundaryCallerPremises.OkOrElsePremise @feelite.core.option.Option.ok_or_else) →
      ¬ DecimalStorage.Fits 76 r → run = .ok (.Err (overflow span op), slots))

theorem remainder : Checks.remainder := by
  intro text moduloContracts storage slots s op a b span reads args
  let search : ExactComparisonPremiseModels.RPositionPremise NumberMagnitude.extractedRPosition :=
    moduloContracts.rPositionHolds
  have aRead := ExactDecimalRefFinalStatementTypes.exactOperandRef_holds search a
    (fun wide => reads.resolve_right (fun narrow => wide narrow.1))
  have bRead := ExactDecimalRefFinalStatementTypes.exactOperandRef_holds search b
    (fun wide => reads.resolve_right (fun narrow => wide narrow.2))
  obtain ⟨x, hx⟩ := ExactDecimalRefFinalStatementTypes.fromWideReturns_holds search
    (stored a).1.coefficient (stored a).1.exponent (stored a).1.negative
  obtain ⟨y, hy⟩ := ExactDecimalRefFinalStatementTypes.fromWideReturns_holds search
    (stored b).1.coefficient (stored b).1.exponent (stored b).1.negative
  obtain ⟨result, run, allowed⟩ :=
    feelite.decimalModulo_holds moduloContracts (stored a).1 (stored b).1
  have kernel : feelite.feelite_decnum.fixed_modulo.decimal_modulo x y = .ok result := by
    have hx' : DecimalModuloSpec.operand (stored a).1 = .ok x := hx
    have hy' : DecimalModuloSpec.operand (stored b).1 = .ok y := hy
    simpa only [DecimalModuloSpec.run, DecimalModuloSpec.withOperands, hx', hy', Std.bind_ok] using run
  have kernelRun : remainderKernel a b = .ok result := by
    simp only [remainderKernel, aRead.trans hx, bRead.trans hy, bind_tc_ok, kernel]
  have called := dispatch slots s op (some a) (some b) span
  unfold arguments at args
  simp only [inject, args, Std.bind_ok] at called
  dsimp only
  rw [called, BoundaryModuloProof.unfolded]
  simp only [aRead.trans hx, bRead.trans hy, kernel, Std.bind_ok]
  have sourceA : DecimalModuloSpec.exactValue (stored a).1 = RestatementView.value (stored a).1 :=
    (BoundaryModuloProof.value_eq _).trans (BoundaryFinalStatementTypes.storage_value_eq _).symm
  have sourceB : DecimalModuloSpec.exactValue (stored b).1 = RestatementView.value (stored b).1 :=
    (BoundaryModuloProof.value_eq _).trans (BoundaryFinalStatementTypes.storage_value_eq _).symm
  have errorOverflow : wrap (failedWithSlots slots (feelite.eval.numeric.range_overflow span op)) =
      .ok (.Err (overflow span op), slots) := by simp [range_error text, failedWithSlots, wrap]
  cases result with
  | Ok d =>
    obtain ⟨nz, same⟩ := allowed
    change DecimalModuloSpec.exactValue (DecimalModuloSpec.toFixed d) = _ at same
    have fields : DecimalModuloSpec.toFixed d = toFixed d := by cases d <;> rfl
    rw [fields, BoundaryModuloProof.value_eq, sourceA, sourceB, BoundaryModuloProof.remainder_eq] at same
    rw [sourceB] at nz
    refine ⟨fun zero => (nz zero).elim, ?_, ?_⟩
    · intro _ option fit
      refine ⟨d, kernelRun, fun valid content => ?_⟩
      rw [← same] at fit ⊢
      exact ScalarPair.publish (option ⟨d, kernelRun⟩) storage slots span op d
        (BoundaryFinalStatementTypes.storage_value_eq _ ▸ fit) valid content
    · intro _ option outside
      rw [← same] at outside
      have library : PublicClassificationPremises.StorageContracts PublicClassificationPremises.Contracts
          (DecimalStorage.Fits 76 (RestatementView.value (toFixed d))) :=
        ⟨storage.classification.contracts, fun _ => storage.exponent trivial, storage.branch, storage.fromResidual⟩
      change wrap (feelite.eval.numeric.store_exact slots span op d) = _
      rw [(BoundaryCommon.store_exact (option ⟨d, kernelRun⟩) slots span op d library).2
        (BoundaryFinalStatementTypes.storage_value_eq _ ▸ outside)]
      exact errorOverflow
  | Err error =>
    cases error with
    | DivisionByZero =>
      have zero : DecimalModuloSpec.exactValue (stored b).1 = 0 := allowed
      rw [sourceB] at zero
      refine ⟨fun _ => ?_, fun nz => (nz zero).elim, fun nz => (nz zero).elim⟩
      simp only [feelite.eval.builtin_scalar.modulo_zero_divisor, ScalarPair.issue text,
        failedWithSlots, Std.bind_ok, Std.uncurry_apply_pair, wrap]
    | CoefficientOverflow =>
      obtain ⟨nz, bad⟩ := allowed
      rw [sourceB] at nz
      rw [sourceA, sourceB, BoundaryModuloProof.remainder_eq, BoundaryModuloProof.fits_iff] at bad
      refine ⟨fun zero => (nz zero).elim, fun _ _ fit => ?_, fun _ _ _ => errorOverflow⟩
      exact (bad (BoundaryModuloProof.coefficient_of_storable (DecimalStorage.capacity fit))).elim

def Checks.remainderFromWords : Prop :=
  Text → BoundaryDigits.ModuloPremises →
    PublicClassificationPremises.StorageContracts DecimalClassificationProved.Calls True →
    ∀ (slots : feelite.number.WideSlots) (s : DecimalScale) (op : Str) (a b : Number) (span : Span),
    (WideReads ∨ IsNarrow a ∧ IsNarrow b) →
    arguments span op (pair (.Number a) (.Number b)) = .ok (.Ok ()) →
    let r := BoundarySpec.remainder (RestatementView.value (stored a).1) (RestatementView.value (stored b).1)
    let run := evaluate slots s .Modulo op (pair (.Number a) (.Number b)) span
    (RestatementView.value (stored b).1 = 0 → run = .ok (.Err (numeric span op (toStr "DIVISION_BY_ZERO")
      (toStr "modulo is undefined for a zero divisor")), slots)) ∧
    (RestatementView.value (stored b).1 ≠ 0 →
      ((∃ d, remainderKernel a b = .ok (.Ok d)) → BoundaryCallerPremises.OkOrElsePremise @feelite.core.option.Option.ok_or_else) →
      DecimalStorage.Fits 76 r → ∃ d, remainderKernel a b = .ok (.Ok d) ∧
      (ValidSlots slots → (¬ SelectsNarrow (toFixed d) → StoreValue) →
        Run (SelectsNarrow (toFixed d) ∨ NumberStorageSpec.StorageReturnsAt slots d) run
          (fun (out, next) => ValidSlots next ∧ ∃ n, out = .Ok (.Number n) ∧ Holds (stored n) r))) ∧
    (RestatementView.value (stored b).1 ≠ 0 →
      ((∃ d, remainderKernel a b = .ok (.Ok d)) → BoundaryCallerPremises.OkOrElsePremise @feelite.core.option.Option.ok_or_else) →
      ¬ DecimalStorage.Fits 76 r → run = .ok (.Err (overflow span op), slots))

theorem remainderFromWords : Checks.remainderFromWords := by
  intro text kernel storage
  exact remainder text (kernel.contracts storage.classification) storage

end
end Feelite.ScalarModulo

#print axioms Feelite.ScalarModulo.rejected
#print axioms Feelite.ScalarModulo.dispatch
#print axioms Feelite.ScalarModulo.null_argument
#print axioms Feelite.ScalarModulo.remainder
#print axioms Feelite.ScalarModulo.remainderFromWords
