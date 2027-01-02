import ExactStack
import StackDelivery
import ProgramSource
import ProgramKernelContracts
import BoundaryCommon
import NumberStorageProof

namespace Feelite.ProgramProof

open Aeneas Aeneas.Std BoundarySpec DecimalStorage
open RestatementView (Run IsNarrow WideReads WideCopyValue WideNewValue stored toFixed ValidSlots)
open ExactStack
open ProgramExtract.program (Program)
open ProgramExtract.evaluation_context (EvaluationContext)
open OutcomeCall.syntax.ast (Expr)
open OperandCall.value (Value)
open OperandCall.syntax.ast (Op)
open PowerBudgetExtract.eval.state (Evaluation)
open ProgramExtract.environment (EvaluationLimits)
open PowerBudgetExtract (Polls)
open OutcomeCall.eval (evaluate_host_aware_from_state)
open LinearExactExtract.eval.source_eval (evaluate)
open LinearExactExtract.eval.linear (LinearProgram)
open feelite.number (WideSlots WideNumber NumberStorage)
open feelite.feelite_decnum.fixed_exact.normalized (ExactDecimal)
open private Feelite.BoundaryCommon.rational_eq_value from BoundaryCommon
open private Feelite.NumberStorageProof.next_index from NumberStorageProof

noncomputable section

open LinearExactExtract.eval.source_eval (run_next step_refusal)
open LinearExactExtract.eval.state (StepBudget StepRefusal)
open private Feelite.ExactStack.start_machine Feelite.ExactStack.start_budget
  Feelite.ExactStack.machineAt Feelite.ExactStack.cast_zero
  Feelite.ExactStack.vec_index from ExactStack

private theorem entry_refused (p : Program) (s : Evaluation) (steps : Usize) (poll : Polls)
    (e l r : Expr) (op : Op) (opName : Str) (a b : Number)
    (compiled : LinearProgram.lower ⟨e, alloc.vec.Vec.new _⟩ = .ok p.program)
    (root : e.kind = .Binary op l r) (lhs : l.kind = .Number a) (rhs : r.kind = .Number b)
    (spelling : op.text = .ok opName) (why : StepRefusal) (failure : Failure)
    (refused : guard poll (initialBudget steps) s.context = .ok (.Err why, initialBudget steps))
    (diagnosed : ∀ a' b', step_refusal why (binarySite e.span opName)
      (binaryProgram e.span op opName a' b') = .ok failure) :
    evaluate.answer.observed poll s p.program steps = .ok (.Err failure, s) := by
  have lower := compiled
  rw [ExactStack.lowering e l r op opName a b root lhs rhs spelling] at lower
  obtain ⟨a', _, lower⟩ := NumberStorageProof.bind_returned lower
  obtain ⟨b', _, code⟩ := NumberStorageProof.bind_returned lower
  rw [← Result.ok_injective code, evaluate.answer.observed_start,
    Feelite.ExactStack.start_machine, Feelite.ExactStack.start_budget]
  simp only [Std.bind_ok]
  rw [run_next.answer.observed_next]
  have failed := diagnosed a' b'
  simp only [LinearExactExtract.eval.source_eval.step.observed, binaryProgram, Feelite.ExactStack.machineAt,
    Feelite.ExactStack.cast_zero, Std.lift, Std.bind_ok, Feelite.ExactStack.vec_index,
    show (0#usize).val = 0 by scalar_tac, List.getElem?_cons_zero, binarySite] at failed ⊢
  simp only [refused, Std.bind_ok, Std.uncurry_apply_pair, failed, core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from, bind_tc_ok]

theorem cancelled (p : Program) (i : Inputs p)
    (ctx : EvaluationContext) (limits : EvaluationLimits) (poll : Polls)
    (e l r : Expr) (op : Op) (opName : Str) (a b : Number)
    (compiled : LinearProgram.lower ⟨e, alloc.vec.Vec.new _⟩ = .ok p.program)
    (root : e.kind = .Binary op l r) (lhs : l.kind = .Number a) (rhs : r.kind = .Number b)
    (spelling : op.text = .ok opName) (check : poll ctx = .ok true) :
    evaluate_host_aware_from_state.observed poll (start i ctx limits) p.program limits.steps =
      .ok (.Err .Cancelled) := by
  have stopped : poll (start i ctx limits).context = .ok true := check
  apply StackDelivery.stopped
  exact entry_refused p _ _ poll e l r op opName a b compiled root lhs rhs spelling .Cancelled _
    (by simp only [StepBudget.spend_step.observed, stopped, Std.bind_ok, ↓reduceIte])
    (fun _ _ => refusal_cancelled _ _)

theorem step_refused (text : PowerDiagnostics.Text) (p : Program) (i : Inputs p)
    (ctx : EvaluationContext) (limits : EvaluationLimits) (poll : Polls)
    (e l r : Expr) (op : Op) (opName : Str) (a b : Number)
    (compiled : LinearProgram.lower ⟨e, alloc.vec.Vec.new _⟩ = .ok p.program)
    (root : e.kind = .Binary op l r) (lhs : l.kind = .Number a) (rhs : r.kind = .Number b)
    (spelling : op.text = .ok opName) (check : poll ctx = .ok false)
    (closed : Usize.checked_sub limits.steps 1#usize = none) :
    evaluate_host_aware_from_state.observed poll (start i ctx limits) p.program limits.steps =
      .ok (.Err (.Diagnostic (limit e.span opName))) := by
  have running : poll (start i ctx limits).context = .ok false := check
  apply StackDelivery.diagnostic
  exact entry_refused p _ _ poll e l r op opName a b compiled root lhs rhs spelling .Limit _
    (by simp only [StepBudget.spend_step.observed, running, Std.bind_ok, Bool.false_eq_true,
      ↓reduceIte, initialBudget, closed, Std.lift, Std.bind_ok])
    (fun _ _ => refusal_diagnostic text _ _ opName rfl)

theorem compiled_binary_answer (poll : Polls) (s : Evaluation) (steps leftSteps : Usize)
    (p : Program) (e l r : Expr) (op : Op) (opName : Str) (a b : Number)
    (compiled : LinearProgram.lower ⟨e, alloc.vec.Vec.new _⟩ = .ok p.program)
    (root : e.kind = .Binary op l r) (lhs : l.kind = .Number a) (rhs : r.kind = .Number b)
    (spelling : op.text = .ok opName) (admitted : poll s.context = .ok false)
    (charged : Usize.checked_sub steps 1#usize = some leftSteps)
    (copies : RestatementView.IsNarrow a ∧ RestatementView.IsNarrow b ∨ RestatementView.WideCopyValue) :
    p.program = binaryProgram e.span op opName a b ∧
    evaluate.answer.observed poll s p.program steps = BinaryExtract.eval.operate_binary s e.span op (.Number a) (.Number b) := by
  have cloned {input output : Number}
      (content : RestatementView.IsNarrow input ∨ RestatementView.WideCopyValue)
      (run : LinearExactExtract.number.Number.Insts.CoreCloneClone.clone input = .ok output) :
      input = output := by
    cases input with
    | Narrow n => exact Result.ok_injective ((ExactStack.copy (.Narrow n)).symm.trans run)
    | Wide w => exact ((ExactStack.copy (.Wide w) (content.resolve_left (fun narrow => narrow))).1 _ run).symm
  have lower := compiled
  rw [ExactStack.lowering e l r op opName a b root lhs rhs spelling] at lower
  obtain ⟨a', left, lower⟩ := NumberStorageProof.bind_returned lower
  obtain ⟨b', right, eq⟩ := NumberStorageProof.bind_returned lower
  have ha := cloned (copies.imp And.left id) left
  have hb := cloned (copies.imp And.right id) right
  subst a'
  subst b'
  have shape : p.program = binaryProgram e.span op opName a b := (Result.ok_injective eq).symm
  exact ⟨shape, by rw [shape]; exact ExactStack.compute_copied poll s steps leftSteps e.span op opName a b admitted charged left right⟩

section

open RestatementView NumberStorageSpec

private theorem empty_store (w : WideNumber) :
    WideSlots.store emptyWideSlots w = (do
      let p ← newWide w
      let q ← cloneWide p
      .ok (p, ⟨emptyWideSlots.slots.set 0#usize (some q), 1#usize⟩)) := by
  unfold WideSlots.store
  simp only [Std.lift, Std.bind_ok]
  have length : (Slice.len emptyWideSlots.slots.to_slice) = 8#usize := by
    apply UScalar.eq_of_val_eq
    simp [Slice.len, Array.val_to_slice, emptyWideSlots]
  rw [length, WideSlots.store_loop, Std.loop.eq_1]
  have empty : Array.index_mut_usize emptyWideSlots.slots 0#usize =
      .ok (none, emptyWideSlots.slots.set 0#usize) := by
    simp [Array.index_mut_usize, Array.index_usize, Array.getElem?_Usize_eq, emptyWideSlots]
  have same : emptyWideSlots.slots.set 0#usize none = emptyWideSlots.slots := by
    apply Aeneas.Std.Array.ext
    rfl
  obtain ⟨added, reduced, add, rem, remVal⟩ :=
    Feelite.NumberStorageProof.next_index 0#usize (by decide)
  have rem_eq : reduced = 1#usize := UScalar.eq_of_val_eq (by simpa using remVal)
  have initial : emptyWideSlots.next = 0#usize := rfl
  rw [initial]
  simp only [WideSlots.store_loop.body, empty, Std.bind_ok, Std.uncurry_apply_pair, same,
    add, rem, rem_eq, newWide, cloneWide,
    Std.bind_assoc]
  apply congrArg (Std.bind _)
  funext p
  apply congrArg (Std.bind _)
  funext q
  have update : Array.update emptyWideSlots.slots 0#usize (some q) =
      .ok (emptyWideSlots.slots.set 0#usize (some q)) := by
    simp [Array.update, emptyWideSlots]
    apply Aeneas.Std.Array.ext
    rfl
  simp [massert, update]

private theorem empty_place (w : WideNumber)
    (newValue : WideNewValue) :
    Run (StoreReturnsAt emptyWideSlots w)
      (NumberStorage.place (.Wide w) emptyWideSlots)
      (fun (n, slots) => n = .Wide ⟨w⟩ ∧ ValidSlots slots) := by
  have noneReusable : ¬ Reusable emptyWideSlots := by
    rintro ⟨i, p, v, back, cell, _, _⟩
    change (List.replicate 8 (none : Option Pointer))[i]? = some (some p) at cell
    rw [List.getElem?_replicate] at cell
    split at cell <;> cases cell
  simp only [NumberStorage.place, empty_store, Std.bind_assoc]
  constructor
  · intro out run
    obtain ⟨p, hp, next⟩ := NumberStorageProof.bind_returned run
    obtain ⟨q, hq, result⟩ := NumberStorageProof.bind_returned next
    simp only [Std.bind_ok, Std.uncurry_apply_pair] at result
    cases Result.ok_injective result
    exact ⟨congrArg feelite.number.Repr.Wide (newValue w p hp), by change (1 : Nat) < 8; decide⟩
  · intro returns
    obtain ⟨p, hp⟩ := returns.2 noneReusable
    have canonical := newValue w p hp
    subst p
    obtain ⟨q, hq⟩ := returns.1
    refine ⟨(.Wide ⟨w⟩, ⟨emptyWideSlots.slots.set 0#usize (some q), 1#usize⟩), ?_⟩
    simp only [hp, hq, Std.bind_ok, Std.uncurry_apply_pair]

theorem store_exact_empty (span : feelite.diagnostic.Span) (operation : Str) (d : ExactDecimal)
    (library : SumBoundary.StorageContractsFor d)
    (fit : Fits 76 (RestatementView.value (toFixed d)))
    (content : ∀ w, SumBoundary.storageChoice d = .ok (some (.Wide w)) → WideNewValue) :
    let run := feelite.eval.numeric.store_exact emptyWideSlots span operation d
    Run (SumBoundary.StorageReturnsAt emptyWideSlots d) run (fun (r, out) =>
      ∃ n selection, r = .Ok n ∧ ExactFields (toFixed d) (n, out) ∧
        SumBoundary.storageChoice d = .ok (some selection) ∧ n = placeResult selection) := by
  let f := toFixed d
  have contracts : PublicClassificationPremises.StorageContracts PublicClassificationPremises.Contracts
      (Fits 76 (RestatementView.value f)) :=
    ⟨library.1.classification.contracts, library.1.exponent, library.1.branch, library.1.fromResidual⟩
  have storage : PublicClassificationPremises.StorageContracts PublicClassificationPremises.Contracts
      (Fits 76 (DecimalStoredNumber.rational f)) := by
    rw [Feelite.BoundaryCommon.rational_eq_value]
    exact contracts
  obtain ⟨classification, allowed, classify, found, _⟩ := DecimalStoredNumber.storage_selected f storage
  obtain ⟨chosen, selected, _, choose⟩ := found (by rwa [Feelite.BoundaryCommon.rational_eq_value])
  obtain ⟨chosen', returned, encoded, _, _⟩ := NumberStorageProof.selected (contracts.exponent fit) f classification
  have same := Result.ok_injective (returned.symm.trans choose)
  subst chosen'
  have choice : SumBoundary.storageChoice d = .ok (some chosen) :=
    (DecimalStoredNumber.stored_exact_eq d contracts.classification).trans selected
  let callback := feelite.eval.numeric.store_exact.closure.Insts.CoreOpsFunctionFnOnceTupleEvaluationFailure
  have option : feelite.core.option.Option.ok_or_else callback (.some chosen) (span, operation) =
      .ok (.Ok chosen) := library.2 callback (some chosen) (span, operation)
  have actual : feelite.eval.numeric.store_exact emptyWideSlots span operation d =
      Std.bind (NumberStorage.place chosen emptyWideSlots) (fun (n, out) => .ok (.Ok n, out)) := by
    unfold feelite.eval.numeric.store_exact
    change Std.bind (SumBoundary.storageChoice d) _ = _
    rw [choice, Std.bind_ok]
    erw [option]
    simp only [Std.bind_ok, core.result.Result.Insts.CoreOpsTry.branch]
    rfl
  dsimp only
  rw [actual]
  cases chosen with
  | Narrow n =>
    have valid : ValidSlots emptyWideSlots := by change (0 : Nat) < 8; decide
    simp only [NumberStorage.place, Std.bind_ok]
    exact ⟨fun r eq => Result.ok_injective eq ▸
      ⟨.Narrow n, .Narrow n, rfl, ⟨classification, encoded, valid, classify, allowed⟩, choice, rfl⟩, fun _ => ⟨_, rfl⟩⟩
  | Wide w =>
    have placed := empty_place w (content w choice)
    apply NumberStorageProof.run_map
    · exact ⟨placed.1, fun ready => placed.2 (ready w choice)⟩
    · rintro ⟨n, out⟩ ⟨representation, valid⟩
      exact ⟨n, .Wide w, rfl, ⟨classification, representation.trans encoded, valid, classify, allowed⟩, choice, representation⟩

end

theorem inside_of_returned (take : ProgramTake) (p : Program) (i : Inputs p)
    (ctx : EvaluationContext) (limits : EvaluationLimits) (configured : limitsOf p.environment = .ok limits)
    (poll : Polls) {r : _}
    (run : Program.evaluate_with_context.observed poll p none ctx = .ok r) :
    ∃ inside, evaluate_host_aware_from_state.observed poll (start i ctx limits) p.program limits.steps = .ok inside := by
  have view := i.borrowed
  unfold Viewed at view
  simp only [Program.evaluate_with_context.observed, Program.run.observed, initial_evaluator,
    core.option.Option.map, view, Std.bind_ok, Std.bind_assoc] at run
  obtain ⟨⟨reply, regs, slots⟩, returned, _⟩ := NumberStorageProof.bind_returned run
  have projection := host take poll p.program none p.environment ctx limits none i.callbacks configured rfl i.environment
  change Std.bind (ProgramExtract.eval.evaluate_host_aware.observed poll p.program none p.environment
      ctx (.new _) emptyWideSlots) (fun (r, registers, _) => .ok (r, registers)) =
    Std.bind (evaluate_host_aware_from_state.observed poll (start i ctx limits) p.program limits.steps)
      (fun r => .ok (r, alloc.vec.Vec.new _)) at projection
  rw [returned, Std.bind_ok] at projection
  obtain ⟨inside, actual, _⟩ := NumberStorageProof.bind_returned projection.symm
  exact ⟨inside, actual⟩

theorem engine_of_returned (take : ProgramTake) (p : Program) (i : Inputs p)
    (ctx : EvaluationContext) (limits : EvaluationLimits) (configured : limitsOf p.environment = .ok limits)
    (poll : Polls) {r : _}
    (run : Program.evaluate_with_context.observed poll p none ctx = .ok r) :
    ∃ raw, evaluate.answer.observed poll (start i ctx limits) p.program limits.steps = .ok raw := by
  obtain ⟨output, inside⟩ := inside_of_returned take p i ctx limits configured poll run
  unfold evaluate_host_aware_from_state.observed at inside
  obtain ⟨raw, evaluated, _⟩ := NumberStorageProof.bind_returned inside
  exact ⟨raw, evaluated⟩

end
end Feelite.ProgramProof
