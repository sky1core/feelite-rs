import ProgramPower

namespace Feelite.ProgramPower

open Aeneas Aeneas.Std
open BoundarySpec
open LinearExactExtract.eval.linear (LinearProgram)
open LinearExactExtract.eval.source_eval (evaluate)
open PowerBudgetExtract (Polls)
open ProgramExtract
open program (Program)
open evaluation_context (EvaluationContext CancellationSignal)
open OutcomeCall.«syntax».ast (Expr)
open ProgramProof
open ProgramProof (SlotsTake)
open PowerScaleInputs (Selected)
open RestatementView (Run)

noncomputable section

section
open feelite.core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT (any)

structure Calls : Prop where
  opt : PowerAccountSpend.OptionResult
  text : PowerDiagnostics.Text
  projection : ExactOperators.Projection
  checked : PowerBudgetInputs.CheckedOption
  preparation : PowerPreparation.Calls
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

end

theorem Calls.contracts (c : Calls) : Contracts :=
  ⟨c.opt, c.text, c.projection, c.checked, PowerPreparation.integer c.preparation,
    c.preparation.exponents, c.preparation.library, c.units, c.coreRPosition, c.scan, c.classification, c.stageStd,
    c.digitsRPosition, c.digitsMapOr, c.writerRPosition, c.padding, c.gap, c.scale, c.first,
    c.stageCmp, c.stageOrd, c.divisionCmp, c.mul, c.carry, c.borrow, c.orderingCopyWithin, c.widen⟩

open ProgramExtract.environment (EvaluationLimits)

def Checks.observed : Prop :=
  SlotsTake →
  ∀ (p : Program) (i : Inputs p) (ctx : EvaluationContext)
    (e l r : Expr) (a b : Number) (polls : Polls) (reply : Bool),
    Selected (scaleOf p.environment) → EmptyMap p →
    LinearProgram.lower ⟨e, alloc.vec.Vec.new _⟩ = .ok p.program →
    e.kind = .Binary .Power l r → l.kind = .Number a → r.kind = .Number b →
    polls ctx = .ok reply →
    (reply = false → EvaluationContext.is_cancelled ctx = .ok false) →
    let out := Program.evaluate_with_context.observed polls p none ctx
    match reply with
    | false => ∀ (limits : EvaluationLimits), limitsOf p.environment = .ok limits →
      PowerProgramContent p limits a b →
      Run (PowerProgramReturns p limits a b) out (fun r => WithStep p i limits a b (.ok r))
    | true => out = .ok (.Err .Cancelled)

def Checks.context : Prop :=
  SlotsTake →
  ∀ (p : Program) (i : Inputs p) (ctx : EvaluationContext) (reply : Bool)
    (e l r : Expr) (a b : Number),
    Selected (scaleOf p.environment) → EmptyMap p →
    LinearProgram.lower ⟨e, alloc.vec.Vec.new _⟩ = .ok p.program →
    e.kind = .Binary .Power l r → l.kind = .Number a → r.kind = .Number b →
    EvaluationContext.is_cancelled ctx = .ok reply →
    let out := Program.evaluate_with_context p none ctx
    match reply with
    | false => ∀ (limits : EvaluationLimits), limitsOf p.environment = .ok limits →
      PowerProgramContent p limits a b →
      Run (PowerProgramReturns p limits a b) out (fun r => WithStep p i limits a b (.ok r))
    | true => out = .ok (.Err .Cancelled)

def Checks.basic : Prop :=
  SlotsTake → Unset → Viewed (none : Option CancellationSignal) → (∃ a, DefaultStorage = .ok a) →
  ∀ (p : Program) (i : Inputs p) (e l r : Expr) (a b : Number),
    Selected (scaleOf p.environment) → EmptyMap p →
    LinearProgram.lower ⟨e, alloc.vec.Vec.new _⟩ = .ok p.program →
    e.kind = .Binary .Power l r → l.kind = .Number a → r.kind = .Number b →
    ∀ (limits : EvaluationLimits), limitsOf p.environment = .ok limits →
    PowerProgramContent p limits a b →
    Run (PowerProgramReturns p limits a b) (Program.evaluate p) (fun r => WithStep p i limits a b (.ok r)) ∧
    Projects (Program.evaluate p) (Program.evaluate_value p) ∧
    (∀ d, Program.evaluate p = .ok (.Ok (.Invalid noWarnings d)) →
      Program.evaluate_value p = .ok (.Err (.Diagnostic d)))

theorem observed : Contracts → Checks.observed := by
  intro c take p i ctx e l r a b polls reply scale empty compiled root lhs rhs check clear
  cases reply with
  | false =>
    dsimp only
    intro limits configured
    exact result c take p i ctx limits configured e l r a b polls scale empty compiled root lhs rhs check (clear rfl)
  | true =>
    obtain ⟨limits, configured⟩ := limits_available p.environment
    exact cancelled take p i ctx limits configured e l r a b polls compiled root lhs rhs check

theorem context : Contracts → Checks.context := by
  intro c take p i ctx reply e l r a b scale empty compiled root lhs rhs checked
  have run := observed c take p i ctx e l r a b Polls.fixed reply scale empty compiled root lhs rhs
    checked (fun clear => checked.trans (congrArg Result.ok clear))
  rw [fixed_program] at run
  exact run

theorem basic : Contracts → Checks.basic := by
  intro c take unset signal heap p i e l r a b scale empty compiled root lhs rhs limits configured content
  obtain ⟨ctx, made, _, check⟩ := fresh unset signal heap
  refine ⟨?_, value_only p, invalid_value p⟩
  simp only [Program.evaluate, made, Std.bind_ok]
  exact context c take p i ctx false e l r a b scale empty compiled root lhs rhs check limits configured content

def Checks.observedFromWords : Prop := Calls → Checks.observed

theorem observedFromWords : Checks.observedFromWords :=
  fun c => observed c.contracts

def Checks.contextFromWords : Prop := Calls → Checks.context

theorem contextFromWords : Checks.contextFromWords :=
  fun c => context c.contracts

def Checks.basicFromWords : Prop := Calls → Checks.basic

theorem basicFromWords : Checks.basicFromWords :=
  fun c => basic c.contracts

end
end Feelite.ProgramPower

#print axioms Feelite.ProgramProof.collect_empty
#print axioms Feelite.ProgramProof.returned_invalid
#print axioms Feelite.ProgramProof.invalid_value
#print axioms Feelite.ProgramPower.compute
#print axioms Feelite.ProgramPower.result
#print axioms Feelite.ProgramPower.observed
#print axioms Feelite.ProgramPower.context
#print axioms Feelite.ProgramPower.basic
#print axioms Feelite.ProgramPower.observedFromWords
#print axioms Feelite.ProgramPower.contextFromWords
#print axioms Feelite.ProgramPower.basicFromWords
