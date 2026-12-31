import PowerAgreement
import ProgramSource
import ExactDiagnostic

namespace Feelite.ProgramPower

open Aeneas Aeneas.Std
open BoundarySpec DecimalStorage
open PowerBudgetExtract.eval.state (Evaluation)
open PowerOperation (Ended)
open PowerCompletion (Correct)
open PowerBinary (reports)
open PowerAccountSpend (OptionResult)
open PowerDiagnostics (Text)
open BinaryExtract.eval (operate_binary)
open OperandCall.value (Value)
open ProgramExtract
open environment (EvaluationLimits)
open program (Program)
open evaluation_context (EvaluationContext)
open ProgramProof
noncomputable section

open feelite.core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT (any)

structure Contracts : Prop where
  opt : OptionResult
  text : Text
  projection : ExactOperators.Projection
  checked : PowerBudgetInputs.CheckedOption
  integers : feelite.Feelite.IntegerProjectionPremises.Contracts
  exponents : BoundaryCallerPremises.ExponentContracts
  powerLibrary : BoundaryFinalStatementTypes.PowerLibraryContracts
  units : RoundedPowerDriver.CoreUnits
  coreRPosition : SliceSearch.LastIndex CoreByteSearch.find
  scan : PublicClassificationPremises.AnyPremise any
  classification : DecimalClassificationProved.Calls ∧ PublicClassificationSpec.I64ToI32Contract
  stageStd : RoundedPowerStageBoundProof.CoreContracts
  digitsRPosition : SliceSearch.LastIndex PowerDigitsByteSearch.find
  digitsMapOr : PowerDigitsByteSearch.MapOr
  writerRPosition : CoreWriter.Search
  padding : RoundedPowerComposition.PaddingContracts
  gap : ExactComparisonPremiseModels.AbsDiffPremise PowerStage.feelite_decnum.core.num.I64.abs_diff
  scale : RoundedPowerStageScale.ScaleContracts
  first : RoundedPowerStageOrder.FirstMutEmpty
  stageCmp : IteratorOrder.IteratorCmpPremise
      @PowerStage.feelite_decnum.core.iter.traits.iterator.Iterator.cmp.default
  stageOrd : IteratorOrder.ReferenceOrdAt @PowerStage.feelite_decnum.Shared0A.Insts.CoreCmpOrd.cmp
      core.cmp.OrdU64
  divisionCmp : IteratorOrder.IteratorCmpPremise @feelite_decnum.core.iter.traits.iterator.Iterator.cmp.default
  mul : QuantumPrimitiveContracts.CarryMulAdd
  carry : RadixCombineChecked.CarryWord feelite_decnum.core.num.U64.carrying_add
  borrow : RadixCombineChecked.BorrowWord feelite_decnum.core.num.U64.borrowing_sub
  orderingCopyWithin : RoundedPowerCoreOrder.Calls
  widen : RoundedPowerExtracted.Widen

open RestatementView (ValidSlots StoreReturnsAt StoreValue Run)
open PowerCompletion (NoWide PowerRead PowerReturns)
open private Feelite.PowerBinary.simulation_returns from PowerLoop

def Computed (span : Span) (s : Scale) (a b : Number) (v : Evaluation) (e : Ended) : Prop :=
  Correct (fun _ => false) span (some a) (some b) s e ∧
    ∃ left slots, LinkedPower.operate v.wide_slots (fun _ => false) span (some a) (some b) s v.operations = .ok ((e, left), slots) ∧
      ValidSlots slots

def ComputeTarget : Prop :=
  Contracts → ∀ (p : Program) (i : Inputs p) (ctx : EvaluationContext) (limits : EvaluationLimits) (a b : Number),
    PowerScaleInputs.Selected (scaleOf p.environment) →
    EvaluationContext.is_cancelled ctx = .ok false →
    let v := start i ctx limits
    let span := p.program.origin.span
    PowerRead (some a) (some b) →
    (NoWide v.wide_slots (fun _ => false) span (some a) (some b) v.automatic_scale v.operations ∨ StoreValue) →
    Run (PowerReturns v.wide_slots (StoreReturnsAt v.wide_slots) (fun _ => false) span (some a) (some b) v.automatic_scale v.operations)
      (operate_binary v span .Power (.Number a) (.Number b))
      (fun (reply, out) =>
        ∃ e left, Computed span v.automatic_scale a b v e ∧ PowerBinary.StateAfter v out left ∧
          reports span (toStr "**") reply e)

theorem compute : ComputeTarget := by
  intro c p i ctx limits a b scale clear v span reads content
  have kernel := PowerAgreement.premises c.scan c.stageStd c.digitsRPosition c.digitsMapOr c.writerRPosition
    ⟨c.padding.fromU32Holds, c.padding.kernel⟩
    c.scale c.first c.stageCmp c.stageOrd c.divisionCmp c.mul c.carry c.borrow c.orderingCopyWithin c.widen
  have init := create none ctx (scaleOf p.environment) limits
  have valid : ValidSlots v.wide_slots := by
    change (0#usize).val < 8
    decide
  have complete := PowerCompletion.complete c.text c.integers c.exponents c.powerLibrary
    kernel c.gap c.units ⟨PowerPreparation.classification_contracts c.classification.1, c.classification.2⟩
    c.stageStd (CoreByteSearch.premise c.coreRPosition)
    (start := initial ctx (scaleOf p.environment) .Div empty limits) c.checked scale init
    (PowerAccountResults.Accounted.nil _ limits.data_units) (fun _ => false) span (some a) (some b)
    valid reads content
  have test : PowerAccountSpend.Checked v false := clear
  have replay {e left slots}
      (run : LinkedPower.operate v.wide_slots (fun _ => false) span (some a) (some b) v.automatic_scale v.operations =
        .ok ((e, left), slots)) :
      ∃ reply, operate_binary v span .Power (.Number a) (.Number b) =
        .ok (reply, {v with operations := left, wide_slots := slots}) ∧ reports span (toStr "**") reply e := by
    obtain ⟨reply, call, report⟩ := PowerBinary.requests c.text c.opt test run
    refine ⟨reply, ?_, report⟩
    change operate_binary v span .Power (OperatorOperands.inject (some a))
      (OperatorOperands.inject (some b)) = _
    rw [PowerBinary.dispatch]
    simpa only [OperatorOperands.allowed, ite_true, OperatorOperands.projection, Std.bind_ok] using call
  constructor
  · rintro ⟨reply, out⟩ evaluated
    obtain ⟨⟨⟨e, left⟩, slots⟩, run⟩ :=
      Feelite.PowerBinary.simulation_returns c.text c.opt test evaluated
    simp only [OperatorOperands.applyPower, OperandCall.syntax.ast.Op.text,
      OperatorOperands.compatible, OperandCall.numericPair,
      OperandCall.value.Value.as_number, Std.bind_ok] at run
    obtain ⟨validOut, _, correct⟩ := complete.1 _ run
    obtain ⟨reply', returned, report⟩ := replay run
    cases Result.ok_injective (evaluated.symm.trans returned)
    exact ⟨e, left, ⟨correct, left, slots, run, validOut⟩, ⟨rfl, validOut⟩, report⟩
  · intro returns
    obtain ⟨⟨⟨e, left⟩, slots⟩, run⟩ := complete.2 returns
    obtain ⟨reply, returned, _⟩ := replay run
    exact ⟨_, returned⟩

end
end Feelite.ProgramPower
