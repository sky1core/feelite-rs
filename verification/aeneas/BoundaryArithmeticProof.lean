import BoundaryFinalStatementTypes
import BoundaryCommon
import CoreWorld.ExactDecimalArithmeticProof

namespace Feelite.BoundaryArithmeticProof

open Aeneas Aeneas.Std
open BoundarySpec
open BoundaryCommon (scaled)
open RestatementView (stored IsNarrow WideReads toFixed)
open PublicClassificationSpec (FixedExactDecimal valueOf)
open feelite.Feelite

open feelite.number (WideSlots)
open RestatementView (resultView)
open feelite.feelite_decnum.fixed_exact.normalized (ExactDecimal)

theorem value_eq (x : FixedExactDecimal) : ExactDecimalArithmeticSpec.exactValue x = valueOf x := by
  unfold ExactDecimalArithmeticSpec.exactValue PublicClassificationSpec.valueOf PublicClassificationSpec.exactValue ExactDecimalArithmeticSpec.decimalValue
  rw [scaled]
  rfl

theorem combined_eq (op : Operation) (a b : FixedExactDecimal) :
    ExactDecimalArithmeticSpec.requiredValue op a b = combined op (valueOf a) (valueOf b) := by
  cases op <;> simp [ExactDecimalArithmeticSpec.requiredValue, combined, value_eq]

theorem storable_iff (q : ℚ) : ExactDecimalArithmeticSpec.FitsStorage q ↔ Storable q := Iff.rfl

theorem canonical_of (x : FixedExactDecimal) (h : ExactDecimalArithmeticCanonical.Canonical x) : Canonical x :=
  ⟨h.zero, h.reduced⟩

private noncomputable abbrev closure :=
  feelite.eval.numeric.fixed_stored_operation.closure.Insts.CoreOpsFunctionFnOnceTupleFixedExactErrorEvaluationFailure

private theorem kept (stored : ExactDecimal) (span : Span) (operation : Str) :
    core.result.Result.map_err closure (.Ok stored) (span, operation) =
      .ok (.Ok stored : core.result.Result ExactDecimal Failure) := rfl

private theorem mapped (error : feelite.feelite_decnum.fixed_exact.normalized.FixedExactError)
    (span : Span) (operation : Str) :
    core.result.Result.map_err closure (.Err error) (span, operation) = (do
      let built ← feelite.eval.numeric.range_overflow span operation
      .ok (.Err built : core.result.Result ExactDecimal Failure)) := rfl

noncomputable def withKernel (kernel : ExactDecimalArithmeticSpec.RefKernel) (slots : WideSlots) (span : Span)
    (operation : Str) (op : Operation) (a b : Number) : SlotOutcome Number := do
  let x ← feelite.number.Number.exact_operand_ref a
  let y ← feelite.number.Number.exact_operand_ref b
  let result ← kernel op x y
  match result with
  | .Ok d => feelite.eval.numeric.store_exact slots span operation d
  | .Err _ => failedWithSlots slots (feelite.eval.numeric.range_overflow span operation)

theorem core_eq :
  feelite.eval.numeric.fixed_stored_operation =
    withKernel feelite.feelite_decnum.fixed_exact.normalized.exact_arithmetic := by
  funext slots span operation op a b
  unfold feelite.eval.numeric.fixed_stored_operation withKernel
  congr 1
  funext x
  congr 1
  funext y
  congr 1
  funext result
  cases result with
  | Ok d => simp only [kept, Std.bind_ok, core.result.Result.Insts.CoreOpsTry.branch]
  | Err error =>
    rw [mapped, Std.bind_assoc]
    simp only [failedWithSlots, Std.bind_ok, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from,
      bind_tc_eq]

def KernelCanonical (kernel : ExactDecimalArithmeticSpec.RefKernel) : Prop :=
  ∀ op a b, ∃ result, ExactDecimalArithmeticSpec.withOperands kernel op a b = .ok result ∧
    ExactDecimalArithmeticPremises.Correct (ExactDecimalArithmeticSpec.requiredValue op a b) (resultView result)

noncomputable def kernelInput (kernel : ExactDecimalArithmeticSpec.RefKernel) (op : Operation) (a b : Number) :
    Result (Option ExactDecimal) := do
  let x ← feelite.number.Number.exact_operand_ref a
  let y ← feelite.number.Number.exact_operand_ref b
  let result ← kernel op x y
  match result with
  | .Ok d => .ok (some d)
  | .Err _ => .ok none

theorem with_kernel_storage :
  ∀ (kernel : ExactDecimalArithmeticSpec.RefKernel), KernelCanonical kernel → BoundaryFinalStatementTypes.OperandSearch →
    NumberStorageSpec.StoreExact → NumberStorageSpec.ExactStoreContracts PublicClassificationPremises.Contracts →
    BoundaryResults.ArithmeticExecutionTarget (DecimalStorage.Fits 76) (withKernel kernel)
      (kernelInput kernel) := by
  intro kernel canonical search storage library slots span operation op a b reads
  have readA : ¬ IsNarrow a → WideReads := fun wide =>
    reads.resolve_left (fun narrow => wide narrow.1)
  have readB : ¬ IsNarrow b → WideReads := fun wide =>
    reads.resolve_left (fun narrow => wide narrow.2)
  obtain ⟨result, run, correct⟩ := canonical op (stored a).1 (stored b).1
  rw [combined_eq] at correct
  have fitStorable {q : ℚ} (fit : DecimalStorage.Fits 76 q) : ExactDecimalArithmeticSpec.FitsStorage q :=
    (storable_iff q).mpr (DecimalStorage.capacity fit)
  change (DecimalStorage.Fits 76 _ → BoundaryResults.SuccessfulExecution slots
    (kernelInput kernel op a b) (withKernel kernel slots span operation op a b) _) ∧ _
  have operandA := BoundaryFinalStatementTypes.operand_of_search search a readA
  have operandB := BoundaryFinalStatementTypes.operand_of_search search b readB
  obtain ⟨x, hx⟩ := BoundaryFinalStatementTypes.operand_returns search (stored a).1
  obtain ⟨y, hy⟩ := BoundaryFinalStatementTypes.operand_returns search (stored b).1
  have evaluated : kernel op x y = .ok result := by
    have hx' : ExactDecimalArithmeticSpec.operand (stored a).1 = .ok x := hx
    have hy' : ExactDecimalArithmeticSpec.operand (stored b).1 = .ok y := hy
    simpa only [ExactDecimalArithmeticSpec.withOperands, hx', hy', Std.bind_ok] using run
  have run_eq {β : Type} (next : ExactDecimalArithmeticSpec.RawResult → Result β) :
      (do
        let x ← feelite.number.Number.exact_operand_ref a
        let y ← feelite.number.Number.exact_operand_ref b
        let r ← kernel op x y
        next r) = next result := by
    rw [operandA.trans hx, operandB.trans hy]
    simp only [Std.bind_ok, evaluated]
  unfold withKernel kernelInput
  rw [run_eq, run_eq]
  cases result with
  | Err error =>
    cases error
    exact ⟨fun fit => (correct.1 (fitStorable fit)).elim, fun _ => rfl⟩
  | Ok d =>
    let f := toFixed d
    have same : valueOf f = combined op (value (stored a)) (value (stored b)) :=
      (value_eq f).symm.trans correct.1
    have sameStorage : RestatementView.value f = combined op (value (stored a)) (value (stored b)) :=
      (BoundaryFinalStatementTypes.storage_value_eq f).trans same
    refine ⟨?_, fun outside => (storage library.2 slots span operation d (library.1 f)).2
      (fun fit => outside (sameStorage ▸ fit))⟩
    intro fit
    refine BoundaryFinalStatementTypes.store_observes storage library slots span operation
      d _ rfl (sameStorage.symm ▸ fit) ?_
    intro n c fields classified
    unfold HoldsCanonical
    rw [fields]
    exact ⟨⟨same, classified⟩, canonical_of f correct.2⟩

theorem with_kernel_holds :
  ∀ (kernel : ExactDecimalArithmeticSpec.RefKernel), KernelCanonical kernel → BoundaryFinalStatementTypes.OperandSearch →
    NumberStorageSpec.ExactStoreContracts PublicClassificationPremises.Contracts →
    BoundaryResults.ArithmeticExecutionTarget (DecimalStorage.Fits 76) (withKernel kernel)
      (kernelInput kernel) := by
  intro kernel canonical search
  exact with_kernel_storage kernel canonical search BoundaryCommon.store_exact

theorem holds : BoundaryFinalStatementTypes.arithmetic := by
  intro arithmetic search
  rw [core_eq]
  apply with_kernel_holds _ _ search
  intro op a b
  obtain ⟨r, run, correct⟩ := ExactDecimalArithmeticProof.canonical_holds arithmetic op a b
  refine ⟨r, run, ?_⟩
  cases r with
  | Ok d => cases d <;> exact correct
  | Err _ => exact correct

end Feelite.BoundaryArithmeticProof
