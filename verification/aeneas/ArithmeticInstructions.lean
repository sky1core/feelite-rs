import ArithmeticObservations
import ExactNegation
import ExactOperators

namespace Feelite.NestedArithmetic

open Aeneas Aeneas.Std
open BoundarySpec DecimalStorage
open RestatementView (Run ValidSlots WideReads SelectsNarrow StoreValue StoreReturnsAt stored)
open OperandCall.value (Value)
open OperandCall.syntax.ast (Op)
open PowerBudgetExtract (Poll)
open PowerBudgetExtract.eval.state (Evaluation)
open LinearArithmeticExtract.eval.linear (LinearProgram Site Instr Operand)
open LinearArithmeticExtract.eval.state (StepBudget)
open LinearArithmeticExtract.eval.source_eval (Machine Progress step step_refusal run_next)
open BinaryExtract.eval (operate_binary)

noncomputable section

abbrev StepResult := Outcome Progress × Evaluation × Machine × StepBudget

def Instructions.At (program : LinearProgram) (machine : Machine) (instr : Instr) (site : Site) : Prop :=
  let index := UScalar.cast .Usize machine.pc
  alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Instr) program.code index = .ok instr ∧
  alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Site) program.sites index = .ok site

def Instructions.guarded (poll : Poll) (state : Evaluation) (program : LinearProgram)
    (machine : Machine) (budget : StepBudget) (site : Site)
    (body : Machine → StepBudget → Result StepResult) : Result StepResult := do
  let (checked, nextBudget) ← StepBudget.spend_step.observed poll budget state.context
  match checked with
  | .Ok () => do
    let pc ← machine.pc + 1#u32
    body { machine with pc } nextBudget
  | .Err refusal => do
    let failure ← step_refusal refusal site program
    .ok (.Err failure, state, machine, nextBudget)

theorem Instructions.step_copy (poll : Poll) (state : Evaluation) (program : LinearProgram)
    (machine : Machine) (budget : StepBudget)
    {dest : U32} {operand : Operand} {site : Site}
    (atInstruction : At program machine (.Copy dest operand) site) :
    step.observed poll state program machine budget =
      guarded poll state program machine budget site (fun advanced remaining => do
        let (input, afterRead) ← Machine.read advanced program operand
        let afterWrite ← Machine.write afterRead dest input
        .ok (.Ok .Continue, state, afterWrite, remaining)) := by
  simp only [At] at atInstruction
  simp only [step.observed, guarded, lift, Std.bind_ok, atInstruction.1, atInstruction.2]
  congr 1

theorem Instructions.step_negate (poll : Poll) (state : Evaluation) (program : LinearProgram)
    (machine : Machine) (budget : StepBudget)
    {dest : U32} {operand : Operand} {site : Site}
    (atInstruction : At program machine (.Negate dest operand) site) :
    step.observed poll state program machine budget =
      guarded poll state program machine budget site (fun advanced remaining => do
        let (input, afterRead) ← Machine.read advanced program operand
        let (result, slots) ← LinearArithmeticExtract.eval.finish_negate state.wide_slots site.span input
        match result with
        | .Ok value => do
          let afterWrite ← Machine.write afterRead dest value
          .ok (.Ok .Continue, { state with wide_slots := slots }, afterWrite, remaining)
        | .Err failure =>
          .ok (.Err failure, { state with wide_slots := slots }, afterRead, remaining)) := by
  simp only [At] at atInstruction
  simp only [step.observed, guarded, lift, Std.bind_ok, atInstruction.1, atInstruction.2]
  congr 1
  funext result
  rcases result with ⟨reply, remaining⟩
  cases reply with
  | Err refusal => rfl
  | Ok u =>
    cases u
    simp only [Std.uncurry_apply_pair]
    congr 1
    funext pc
    congr 1
    funext read
    rcases read with ⟨value, afterRead⟩
    simp only [Std.uncurry_apply_pair]
    congr 1
    funext ⟨outcome, slots⟩
    cases outcome <;> simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]

theorem Instructions.step_binary (poll : Poll) (state : Evaluation) (program : LinearProgram)
    (machine : Machine) (budget : StepBudget)
    {op : Op} {dest : U32} {left right : Operand} {site : Site}
    (atInstruction : At program machine (.Binary op dest left right) site) :
    step.observed poll state program machine budget =
      guarded poll state program machine budget site (fun advanced remaining => do
        let (lhs, afterLeft) ← Machine.read advanced program left
        let (rhs, afterRight) ← Machine.read afterLeft program right
        let (result, nextState) ← operate_binary state site.span op lhs rhs
        match result with
        | .Ok value => do
          let afterWrite ← Machine.write afterRight dest value
          .ok (.Ok .Continue, nextState, afterWrite, remaining)
        | .Err failure => .ok (.Err failure, nextState, afterRight, remaining)) := by
  simp only [At] at atInstruction
  simp only [step.observed, guarded, lift, Std.bind_ok, atInstruction.1, atInstruction.2]
  congr 1
  funext result
  rcases result with ⟨reply, remaining⟩
  cases reply with
  | Err refusal => rfl
  | Ok u =>
    cases u
    simp only [Std.uncurry_apply_pair]
    congr 1
    funext pc
    congr 1
    funext read
    rcases read with ⟨lhs, afterLeft⟩
    simp only [Std.uncurry_apply_pair]
    congr 1
    funext read
    rcases read with ⟨rhs, afterRight⟩
    simp only [Std.uncurry_apply_pair]
    congr 1
    funext outcome
    rcases outcome with ⟨result, nextState⟩
    cases result <;> simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, Std.uncurry_apply_pair]

theorem Instructions.step_finish (poll : Poll) (state : Evaluation) (program : LinearProgram)
    (machine : Machine) (budget : StepBudget) {reg pc : U32} {site : Site}
    (atInstruction : At program machine (.Finish reg) site)
    (advance : (machine.pc + 1#u32 : Result U32) = .ok pc) :
    step.observed poll state program machine budget =
      .ok (.Ok (.Finish reg), state, { machine with pc }, budget) := by
  simp only [At] at atInstruction
  simp only [step.observed, lift, Std.bind_ok, atInstruction.1, atInstruction.2, advance]

theorem signed_operand (std : ExactNegation.Conversions)
    (storage : PublicClassificationPremises.StorageContracts True True)
    (s : Evaluation) (span : Span) (n : Number) {q : ℚ}
    (input : Holds (stored n) q) (valid : ValidSlots s.wide_slots)
    (reads : WideReads ∨ RestatementView.IsNarrow n)
    (content : ∀ f, ExactNegation.signKernel n = .ok f → ¬ SelectsNarrow f → StoreValue) :
    Run (∀ f, ExactNegation.signKernel n = .ok f →
        SelectsNarrow f ∨ StoreReturnsAt s.wide_slots ⟨f, (stored n).2⟩)
      (LinearArithmeticExtract.eval.finish_negate s.wide_slots span (.Number n))
      (fun (reply, slots) => ∃ m, reply = .Ok (.Number m) ∧
        Holds (stored m) (-q) ∧ Canonical (stored m).1 ∧ ValidSlots slots) := by
  have computed := ExactNegation.negated std storage n s.wide_slots valid reads content
  change Run _ (Std.bind (feelite.number.Number.negated n s.wide_slots)
    (fun (m, slots) => .ok ((.Ok (.Number m), slots) : Outcome Value × feelite.number.WideSlots))) _
  apply NumberStorageProof.run_map computed
  rintro ⟨m, slots⟩ ⟨value, _, canonical, classified, valid⟩
  have normalized : Canonical (stored m).1 := by
    refine ⟨canonical.zero, ?_⟩
    intro nonzero unbounded divisible
    apply canonical.reduced nonzero unbounded
    have coeff : feelite.Feelite.DivisionSpec.coefficientValue (stored m).1.coefficient =
        PublicClassificationSpec.coefficientValue (stored m).1.coefficient := rfl
    rw [feelite.Feelite.DivisionProof.signedCoefficient, coeff]
    have signed : (10 : Int) ∣ (PublicClassificationSpec.coefficientValue (stored m).1.coefficient : Int) := by
      exact_mod_cast divisible
    split
    · rwa [dvd_neg]
    · exact signed
  rw [BoundaryFinalStatementTypes.storage_value_eq, BoundaryFinalStatementTypes.storage_value_eq] at value
  exact ⟨m, rfl, ⟨value.trans (congrArg Neg.neg input.1), classified.mp input.2⟩, normalized, valid⟩

theorem binary_operands (calls : ExactOperators.Calls) (text : PowerDiagnostics.Text)
    (storage : NumberStorageSpec.ExactStoreContracts PublicClassificationPremises.Contracts)
    (s : Evaluation) (site : Site) (op : Operation) (left right : Number)
    (reads : RestatementView.IsNarrow left ∧ RestatementView.IsNarrow right ∨ WideReads) :
    let q := combined op (value (stored left)) (value (stored right))
    let run := operate_binary s site.span (ExactOperators.Checks.symbol op) (.Number left) (.Number right)
    (Fits 76 q → ValidSlots s.wide_slots → DecimalArithmetic.ArithmeticContent op left right →
      Run (DecimalArithmetic.ArithmeticReturns s.wide_slots op left right) run
        (ExactOperators.Checks.StoredOutput s q)) ∧
    (¬ Fits 76 q → run = .ok (.Err (PowerDiagnostics.overflow site.span
      (ExactOperators.Checks.operatorName op)), s)) :=
  ExactOperators.stored calls text storage s site.span op left right reads

end
end Feelite.NestedArithmetic

#print axioms Feelite.NestedArithmetic.signed_operand
#print axioms Feelite.NestedArithmetic.binary_operands
