import PublicClassificationPremises
import BoundaryCallerPremises
import MeanPair
import SumResult
import MeanDispatch
import AggregatePublic
import CallLowering
import ProgramSource
import ProgramSum
import RestatementView
import ProgramEvaluation
import ExactDiagnostic
import Batteries.Tactic.OpenPrivate

namespace Feelite.MeanResult

open Aeneas Aeneas.Std RestatementView
open BoundarySpec (Classified Holds)
open AggregateRestatement (toRational)
open DecimalStorage (Fits)
open PowerBudgetExtract (Polls)
open OutcomeCall.«syntax».ast (Expr)
open OutcomeCall.«syntax».names (NumericAggregate)
open ProgramExtract
open program (Program)
open environment (EvaluationLimits)
open AggregateSum (Guarded WithSteps)
open AggregateRun (TwoSteps)
open AggregateRun (RefusesTwo)
open private pairChecked from SumResult
open evaluation_context (EvaluationContext CancellationSignal)
open ProgramProof
open CallLowering (binaryArgs builtinName BorrowedNone ClonedNone)
open LinearAggregateExtract.eval.linear (LinearProgram)
open AggregatePublic (firstReply)
open SumCost (builtin pair)
open MeanPair (Operation OperationCalls MeanCalls MedianCalls)
open feelite.number (Number)
open OperandCall.value (Value)
open SumDispatch (Calculation)
open private valueEq from ProgramSum
open feelite.feelite_decnum.fixed_exact.normalized (ExactDecimal)

noncomputable section

def Publishes (p : Program) (i : Inputs p) (op : Str) (a b : Number)
    (accept : Number → Prop) (reject : feelite.diagnostic.Diagnostic → Prop) : Prop :=
  let s := (scaleOf p.environment).val
  ∃ k, DecimalMean.Rounded (toRational (stored a) + toRational (stored b)) 2 s k ∧
    let q := DivisionSpec.decimalValue k (-(s : ℤ))
    (Fits 38 q → ∃ n, toRational (stored n) = q ∧ Classified (stored n) ∧
      (stored n).2 = .Ok () ∧ accept n) ∧
    (¬ Fits 38 q → ∃ d, OutsideRange q d op i.source.source_id p.program.origin.span ∧ reject d)

def Full (p : Program) (i : Inputs p) (op : Str) (a b : Number)
    (out : StackDelivery.Returned) : Prop :=
  Publishes p i op a b
    (fun n => out = .ok (.Ok (.Value (.Number n))))
    (fun d => out = .ok (.Ok (.NullWithError d)))

def Both (p : Program) (i : Inputs p) (op : Str) (a b : Number) : Prop :=
  Publishes p i op a b
    (fun n => Program.evaluate p = .ok (.Ok (.Value (.Number n))) ∧
      Program.evaluate_value p = .ok (.Ok (.Number n)))
    (fun d => Program.evaluate p = .ok (.Ok (.NullWithError d)) ∧
      Program.evaluate_value p = .ok (.Err (.Diagnostic d)))

def LiteralReturns : Number → Prop
  | .Narrow _ => True
  | .Wide p => CloneReturns p

def ConstantReturns (p : Program) (index : Nat) : Prop :=
  ∀ n, p.program.constants.val[index]? = some (.Number n) → LiteralReturns n

noncomputable def pairKernel (kind : NumericAggregate) (p : Program) (a b : Number) :=
  let scale := scaleOf p.environment
  match kind with
  | .Median =>
    if toRational (stored a) ≤ toRational (stored b) then MeanDispatch.medianEvenKernel a b scale
    else MeanDispatch.medianEvenKernel b a scale
  | _ => MeanDispatch.kernelMean (pair a b) scale

def PairStoreReturns (kind : NumericAggregate) (p : Program) (a b : Number) : Prop :=
  ∀ d, pairKernel kind p a b = .ok (.Ok d) →
    SelectsNarrow (toFixed d) ∨ SumBoundary.StorageReturns d

def PairContent (kind : NumericAggregate) (p : Program) (a b : Number) : Prop :=
  ((¬ (IsNarrow a ∧ IsNarrow b)) → WideCopyValue) ∧
  (WideReads ∨ IsNarrow a ∧ IsNarrow b) ∧
  (∀ d, pairKernel kind p a b = .ok (.Ok d) → ¬ SelectsNarrow (toFixed d) → WideNewValue ∧ WideCopyValue ∧ WideReads)

def MedianSelectionFor (kind : NumericAggregate) : Prop :=
  kind = .Median → MedianPair.SelectionContracts ∧ MedianPair.LeftMax

def Observed (kind : NumericAggregate) : Prop :=
ProgramSum.Contracts → ProgramProof.SlotsTake → ∀ (p : Program) (i : Inputs p) (ctx : EvaluationContext)
    (e l r : Expr) (a b : Number) (polls : Polls) (x y z : Bool),
    LinearProgram.lower ⟨e, alloc.vec.Vec.new _⟩ = .ok p.program →
    e.kind = .Builtin (builtin kind) (binaryArgs l r) →
    l.kind = .Number a → r.kind = .Number b →
    Fits 38 (toRational (stored a)) → Fits 38 (toRational (stored b)) →
    (scaleOf p.environment).val ≤ 38 →
    polls 0#u32 ctx = .ok x → (x = false → polls 1#u32 ctx = .ok y) →
    (x = false → y = false → polls 2#u32 ctx = .ok z) →
    (x = false → y = false → z = false → WithSteps p TwoSteps (
      Feelite.PublicClassificationPremises.StorageContracts DecimalClassificationProved.Calls True ∧
      BoundaryCallerPremises.OkOrElsePremise BoundaryCallerPremises.extractedOkOrElse ∧
      MedianSelectionFor kind ∧ PairContent kind p a b)) →
    let out := Program.evaluate_with_context.observed polls p none ctx
    ∃ limits, limitsOf p.environment = .ok limits ∧
      Guarded (RefusesTwo polls (start i ctx limits) limits.steps e l r (builtin kind) a b)
        (AggregateRun.EntersTwo polls (start i ctx limits) limits.steps)
        i.source.source_id out
        (Run (ConstantReturns p 0 ∧ ConstantReturns p 1 ∧ PairStoreReturns kind p a b) out
          (fun reply => Full p i (builtinName (builtin kind)) a b (.ok reply)))

def ContextResult (kind : NumericAggregate) : Prop :=
ProgramSum.Contracts → ProgramProof.SlotsTake → ∀ (p : Program) (i : Inputs p) (ctx : EvaluationContext) (reply : Bool)
    (e l r : Expr) (a b : Number),
    LinearProgram.lower ⟨e, alloc.vec.Vec.new _⟩ = .ok p.program →
    e.kind = .Builtin (builtin kind) (binaryArgs l r) →
    l.kind = .Number a → r.kind = .Number b →
    Fits 38 (toRational (stored a)) → Fits 38 (toRational (stored b)) →
    (scaleOf p.environment).val ≤ 38 → EvaluationContext.is_cancelled ctx = .ok reply →
    (reply = false → WithSteps p TwoSteps (
      Feelite.PublicClassificationPremises.StorageContracts DecimalClassificationProved.Calls True ∧
      BoundaryCallerPremises.OkOrElsePremise BoundaryCallerPremises.extractedOkOrElse ∧
      MedianSelectionFor kind ∧ PairContent kind p a b)) →
    let out := Program.evaluate_with_context p none ctx
    ∃ limits, limitsOf p.environment = .ok limits ∧
      Guarded (RefusesTwo Polls.fixed (start i ctx limits) limits.steps e l r (builtin kind) a b)
        (AggregateRun.EntersTwo Polls.fixed (start i ctx limits) limits.steps)
        i.source.source_id out
        (Run (ConstantReturns p 0 ∧ ConstantReturns p 1 ∧ PairStoreReturns kind p a b) out
          (fun r => Full p i (builtinName (builtin kind)) a b (.ok r)))

def Basic (kind : NumericAggregate) : Prop :=
ProgramSum.Contracts → ProgramProof.SlotsTake → Unset → Viewed (none : Option CancellationSignal) →
  (∃ a, DefaultStorage = .ok a) →
  ∀ (p : Program) (i : Inputs p) (e l r : Expr) (a b : Number),
    LinearProgram.lower ⟨e, alloc.vec.Vec.new _⟩ = .ok p.program →
    e.kind = .Builtin (builtin kind) (binaryArgs l r) →
    l.kind = .Number a → r.kind = .Number b →
    Fits 38 (toRational (stored a)) → Fits 38 (toRational (stored b)) →
    (scaleOf p.environment).val ≤ 38 →
    WithSteps p TwoSteps (Feelite.PublicClassificationPremises.StorageContracts DecimalClassificationProved.Calls True ∧
      BoundaryCallerPremises.OkOrElsePremise BoundaryCallerPremises.extractedOkOrElse ∧
      MedianSelectionFor kind ∧ PairContent kind p a b) →
    let returns := ConstantReturns p 0 ∧ ConstantReturns p 1 ∧ PairStoreReturns kind p a b
    ∃ ctx limits, EvaluationContext.new = .ok ctx ∧ limitsOf p.environment = .ok limits ∧
      Projects (Program.evaluate p) (Program.evaluate_value p) ∧
      Guarded (RefusesTwo Polls.fixed (start i ctx limits) limits.steps e l r (builtin kind) a b)
        (AggregateRun.EntersTwo Polls.fixed (start i ctx limits) limits.steps)
        i.source.source_id (Program.evaluate p)
        (Publishes p i (builtinName (builtin kind)) a b
          (fun n => Run returns (Program.evaluate p) (· = .Ok (.Value (.Number n))) ∧
            Run returns (Program.evaluate_value p) (· = .Ok (.Number n)))
          (fun d => Run returns (Program.evaluate p) (· = .Ok (.NullWithError d)) ∧
            Run returns (Program.evaluate_value p) (· = .Err (.Diagnostic d))))


def Complete (kind : NumericAggregate) : Prop :=
  Observed kind ∧ ContextResult kind ∧ Basic kind

def Checks.median : Prop :=
  MeanBoundary.MedianContracts → Complete .Median

def Checks.mean : Prop :=
  MeanBoundary.Contracts → Complete .Mean

def Checks.medianFromWords : Prop :=
  MedianCalls → Complete .Median

def Checks.meanFromWords : Prop :=
  MeanCalls → Complete .Mean

def Checks.observed : Prop :=
  ∀ {kind compute}, Operation kind compute → Observed kind

def Checks.observedFromWords : Prop :=
  ∀ {kind compute}, OperationCalls kind compute → Observed kind

def Checks.context : Prop :=
  ∀ {kind compute}, Operation kind compute → ContextResult kind

def Checks.contextFromWords : Prop :=
  ∀ {kind compute}, OperationCalls kind compute → ContextResult kind

def Checks.basic : Prop :=
  ∀ {kind compute}, Operation kind compute → Basic kind

def Checks.basicFromWords : Prop :=
  ∀ {kind compute}, OperationCalls kind compute → Basic kind


private theorem constants_at {p : Program} {index : Nat} :
    ConstantReturns p index ↔ ProgramProof.ConstantReturns p index := by
  constructor
  · intro h handle atIndex
    exact h _ atIndex
  · intro h n atIndex
    cases n with
    | Narrow _ => trivial
    | Wide a => exact h a atIndex

private theorem input_content {kind : NumericAggregate} {p : Program} {a b : Number}
    (content : PairContent kind p a b) :
    (IsNarrow a ∨ WideCopyValue ∧ WideReads) ∧ (IsNarrow b ∨ WideCopyValue ∧ WideReads) := by
  rcases content with ⟨copy, reads, _⟩
  by_cases both : IsNarrow a ∧ IsNarrow b
  · exact ⟨Or.inl both.1, Or.inl both.2⟩
  · have wide := reads.resolve_right both
    exact ⟨Or.inr ⟨copy both, wide⟩, Or.inr ⟨copy both, wide⟩⟩

private def PairOutput (kind : NumericAggregate) (compute : Calculation)
    (p : Program) (a b : Number) : Prop :=
  ∃ k n, DecimalMean.Rounded (toRational (stored a) + toRational (stored b)) 2 (scaleOf p.environment).val k ∧
    toRational (stored n) = DivisionSpec.decimalValue k (-((scaleOf p.environment).val : ℤ)) ∧
    Classified (stored n) ∧ (WideReads ∨ IsNarrow n) ∧
    Run (PairStoreReturns kind p a b) (AggregateSum.result compute p (builtinName (builtin kind)) a b)
      (fun out => out.1 = .Ok (.Number n))

private def BoundedPairAt (kind : NumericAggregate) (compute : Calculation)
    (output : NumericAggregate → Calculation → Program → Number → Number → Prop) : Prop :=
  Operation kind compute → PowerDiagnostics.Text →
    Feelite.PublicClassificationPremises.StorageContracts DecimalClassificationProved.Calls True →
    BoundaryCallerPremises.OkOrElsePremise BoundaryCallerPremises.extractedOkOrElse →
    ∀ (p : Program) (a b : Number),
      Fits 38 (toRational (stored a)) → Fits 38 (toRational (stored b)) →
      (scaleOf p.environment).val ≤ 38 → MedianSelectionFor kind → PairContent kind p a b →
      output kind compute p a b

section

open feelite.number (WideSlots WideNumber NumberStorage)
open BoundarySpec (Span)
open DecimalMean (Rounded)
open private read_slot run_bind run_ok from NumberStorageProof
open private rational_eq_value from BoundaryCommon

private theorem place_empty (w : WideNumber) (create : WideNewValue) (copy : WideCopyValue) :
    Run (StoreReturnsFor w) (NumberStorage.place (.Wide w) emptyWideSlots)
      (fun out => out.1 = .Wide ⟨w⟩) := by
  let a := emptyWideSlots.slots
  have size : a.to_slice.len = 8#usize := rfl
  have cell : a.val[(0#usize).val]? = some none := rfl
  have second : (a.set 0#usize none).val[(0#usize).val]? = some none := rfl
  have advance : (0#usize + 1#usize : Result Usize) = .ok 1#usize := by
    obtain ⟨actual, ran, value⟩ := DivisionProof.checked
      (Usize.add_spec (x := 0#usize) (y := 1#usize) (by scalar_tac))
    have same : actual = 1#usize := UScalar.eq_of_val_eq (by simpa using value)
    exact same ▸ ran
  have modular : (1#usize % 8#usize : Result Usize) = .ok 1#usize := rfl
  change Run _ (Std.bind (WideSlots.store emptyWideSlots w) _) _
  rw [WideSlots.store]
  simp only [lift, Std.bind_ok]
  change Run _ (Std.bind (Std.bind (WideSlots.store_loop 0#usize a w a.to_slice.len 0#usize) _) _) _
  rw [size, Std.bind_assoc, WideSlots.store_loop, Std.loop.eq_1]
  simp only [Std.uncurry_apply_pair, WideSlots.store_loop.body, read_slot _ _ cell, Std.bind_ok,
    advance, modular, Std.bind_assoc]
  change Run _ (Std.bind (newWide w) _) _
  apply run_bind (P := (· = ⟨w⟩)) ⟨create w, fun returns => returns.1⟩
  intro p eq
  subst p
  change Run _ (Std.bind (cloneWide ⟨w⟩) _) _
  apply run_bind (P := (· = ⟨w⟩)) ⟨copy ⟨w⟩, fun returns => returns.2⟩
  intro q _
  have guard : (0#usize : Usize) < 8#usize := by decide
  obtain ⟨out, update, _⟩ := DivisionProof.checked
    (Array.update_spec ((a.set 0#usize none).set 0#usize none) 0#usize (some q) (by decide))
  simp only [massert, guard, ite_true, read_slot _ _ second, update,
    Std.bind_ok, Std.uncurry_apply_pair]
  exact run_ok rfl

private def PairKernelOutput (kind : NumericAggregate) (compute : Calculation)
    (p : Program) (a b : Number) : Prop :=
  let sum := toRational (stored a) + toRational (stored b)
  let scale := (scaleOf p.environment).val
  let op := builtinName (builtin kind)
  let span := p.program.origin.span
  ∃ k d, pairKernel kind p a b = .ok (.Ok d) ∧ Rounded sum 2 scale k ∧
    RestatementView.value (toFixed d) = DivisionSpec.decimalValue k (-(scale : ℤ)) ∧
    AggregateSum.result compute p op a b = SumBoundary.publishSum emptyWideSlots span op (.Ok d)

private abbrev BoundedPairKernel := ∀ {kind compute}, BoundedPairAt kind compute PairKernelOutput

private def MeanKernelCorrect : Prop :=
  MeanBoundary.Contracts → ∀ (input : Slice Value) (scale : feelite.feelite_decnum.DecimalScale)
    (ns : List Number), SumReader.Numbers input ns → 0 < ns.length → ns.length ≤ 2 ^ 20 → scale.val ≤ 38 →
    (∀ n ∈ ns, Fits 76 (toRational (stored n))) → (WideReads ∨ ∀ n ∈ ns, IsNarrow n) →
    let sum := (ns.map (toRational ∘ stored)).sum
    ∃ k r, MeanDispatch.kernelMean input scale = .ok r ∧ Rounded sum ns.length scale.val k ∧
      AggregatePublication.MeanPublication sum ns.length scale.val k (-(scale.val : ℤ)) r

private theorem rounded_pair_value {a b : ℚ} {s : ℕ} {k : ℤ}
    {r : core.result.Result ExactDecimal feelite.feelite_decnum.fixed_exact.normalized.FixedExactError}
    (ha : Fits 38 a) (hb : Fits 38 b) (scaleBound : s ≤ 38)
    (best : Rounded (a + b) 2 s k) (result : AggregatePublication.MeanPublication (a + b) 2 s k (-(s : ℤ)) r) :
    ∃ d, r = .Ok d ∧ RestatementView.value (toFixed d) = DivisionSpec.decimalValue k (-(s : ℤ)) := by
  have size : 38 + s ≤ 76 := by omega
  have absolute : |a + b| ≤ (10 ^ 38 - 1 : ℚ) * (2 : ℕ) := by
    have h := (abs_add_le _ _).trans (add_le_add (DecimalStorage.magnitude_le ha) (DecimalStorage.magnitude_le hb))
    simpa only [Nat.cast_ofNat, mul_two] using h
  have observed := result.1 (Or.inr (DecimalMean.rounded_magnitude best (by decide) size absolute))
  cases r with
  | Err e =>
    exact False.elim (observed (DecimalSum.machine_fits (DecimalMean.rounded_fits best (by decide) size absolute)))
  | Ok d =>
    exact ⟨d, rfl, (SumLink.decimal_value (toFixed d)).symm.trans observed.1⟩

private theorem bounded_mean_kernel (mean : MeanKernelCorrect) :
    BoundedPairAt .Mean MeanDispatch.mean PairKernelOutput := by
  intro which _ _ _ p a b ha hb scaleBound _ content
  cases which
  rename_i lib
  have valid : ∀ n ∈ [a, b], Fits 76 (toRational (stored n)) := by
    intro n mem
    rcases List.mem_pair.mp mem with rfl | rfl
    · exact ha.widen (by decide)
    · exact hb.widen (by decide)
  have reads : WideReads ∨ ∀ n ∈ [a, b], IsNarrow n := content.2.1.imp_right (by
    intro narrow n mem
    rcases List.mem_pair.mp mem with rfl | rfl
    · exact narrow.1
    · exact narrow.2)
  obtain ⟨k, r, call, best, result⟩ := mean lib (pair a b) (scaleOf p.environment) [a, b] rfl
    (show 0 < 2 by decide) (show 2 ≤ 2 ^ 20 by decide) scaleBound valid reads
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Function.comp_apply,
    List.length_cons, List.length_nil] at best result
  obtain ⟨d, rfl, value⟩ := rounded_pair_value ha hb scaleBound best result
  refine ⟨k, d, call, best, value, ?_⟩
  simp only [AggregateSum.result, MeanDispatch.mean, call, Std.bind_ok]

private theorem bounded_median_kernel (even : MeanBoundary.Checks.even) :
    BoundedPairAt .Median MeanDispatch.median PairKernelOutput := by
  intro which _ digits option p a b ha hb scaleBound selection content
  cases which
  rename_i lib
  obtain ⟨choose, left⟩ := selection rfl
  obtain ⟨k, r, call, best, result, evaluated⟩ :=
    MeanPair.median_result even digits option lib choose left p emptyWideSlots
      p.program.origin.span (builtinName (builtin .Median)) a b ha hb scaleBound content.2.1
  obtain ⟨d, rfl, value⟩ := rounded_pair_value ha hb scaleBound best result
  exact ⟨k, d, call, best, value, evaluated⟩

private theorem bounded_pair_kernel (mean : MeanKernelCorrect) (even : MeanBoundary.Checks.even) :
    BoundedPairKernel := by
  intro kind compute which
  cases which with
  | average lib => exact bounded_mean_kernel mean (.average lib)
  | middle lib => exact bounded_median_kernel even (.middle lib)

private theorem bounded_pair_output_of_kernel {kind compute}
    (kernel : BoundedPairAt kind compute PairKernelOutput) : BoundedPairAt kind compute PairOutput := by
  intro which text digits option p a b ha hb scaleBound selection content
  obtain ⟨k, d, raw, best, eq, computeEq⟩ := kernel which text digits option p a b ha hb scaleBound selection content
  let f := toFixed d
  let op := builtinName (builtin kind)
  let span := p.program.origin.span
  have size : 38 + (scaleOf p.environment).val ≤ 76 := by omega
  have absolute : |toRational (stored a) + toRational (stored b)| ≤ (10 ^ 38 - 1 : ℚ) * (2 : ℕ) := by
    have h := (abs_add_le _ _).trans (add_le_add (DecimalStorage.magnitude_le ha) (DecimalStorage.magnitude_le hb))
    simpa only [Nat.cast_ofNat, mul_two] using h
  have fit : Fits 76 (RestatementView.value f) := eq.symm ▸ DecimalMean.rounded_fits best (by decide) size absolute
  have ready : Fits 76 (DecimalStoredNumber.rational f) := (rational_eq_value f).symm ▸ fit
  obtain ⟨classification, allowed, _, selected, _⟩ := DecimalStoredNumber.storage_selected f
    ⟨digits.classification.contracts, fun _ => digits.exponent trivial, digits.branch, digits.fromResidual⟩
  obtain ⟨chosen, storedChosen, fields, pick⟩ := selected ready
  have chosenCall : SumBoundary.storageChoice d = .ok (some chosen) :=
    (DecimalStoredNumber.stored_exact_eq d digits.classification.contracts).trans storedChosen
  let n := NumberStorageSpec.placeResult chosen
  have finalFields : stored n = (f, classification) := by
    cases chosen <;> exact fields
  have valid : Classified (stored n) := finalFields.symm ▸ allowed
  have value : toRational (stored n) = DivisionSpec.decimalValue k (-((scaleOf p.environment).val : ℤ)) := by
    rw [finalFields]
    exact eq
  have body : SumBoundary.publishSum emptyWideSlots span op (.Ok d) =
      Std.bind (NumberStorage.place chosen emptyWideSlots) (fun (out, next) => .ok (.Ok (.Number out), next)) := by
    unfold SumBoundary.publishSum feelite.eval.numeric.store_exact
    change Std.bind (Std.bind (SumBoundary.storageChoice d) _) _ = _
    let callback := feelite.eval.numeric.store_exact.closure.Insts.CoreOpsFunctionFnOnceTupleEvaluationFailure
    have model :
        feelite.core.option.Option.ok_or_else callback (some chosen) (span, op) =
          BoundaryCallerPremises.okOrElseModel callback (some chosen) (span, op) :=
      option callback (some chosen) (span, op)
    erw [chosenCall, Std.bind_ok, model]
    simp only [BoundaryCallerPremises.okOrElseModel, Std.bind_ok, core.result.Result.Insts.CoreOpsTry.branch,
      Std.bind_assoc]
    apply congrArg (Std.bind _)
    funext ⟨n, next⟩
    simp only [Std.bind_ok, Std.uncurry_apply_pair]
  have stable : (WideReads ∨ IsNarrow n) ∧
      Run (PairStoreReturns kind p a b) (NumberStorage.place chosen emptyWideSlots) (fun out => out.1 = n) := by
    dsimp only [n]
    cases storage : chosen with
    | Narrow fixed =>
      exact ⟨Or.inr (by change IsNarrow (.Narrow fixed); trivial), run_ok rfl⟩
    | Wide wide =>
      obtain ⟨refined, known, _, _, width⟩ := NumberStorageProof.selected (digits.exponent trivial) f classification
      have same := Result.ok_injective (known.symm.trans pick)
      have notNarrow (h : SelectsNarrow f) : False := by
        obtain ⟨narrow, shape⟩ := width.mp h
        rw [← same, shape] at storage
        cases storage
      obtain ⟨new, copy, read⟩ := content.2.2 d raw notNarrow
      have call := place_empty wide new copy
      refine ⟨Or.inl read, call.1, ?_⟩
      intro returns
      have supplies := (returns d raw).resolve_left notNarrow
      exact call.2 (supplies wide (storage ▸ chosenCall))
  refine ⟨k, n, best, value, valid, stable.1, ?_⟩
  rw [computeEq, body]
  exact NumberStorageProof.run_map stable.2 (fun _ same => by simp [same])

end

private def ReturnsPair (compute : Calculation) (p : Program) (op : Str) (a b : Number)
    (run : Result α) : Prop :=
  (∃ reply, run = .ok reply) → ∃ reply, AggregateSum.result compute p op a b = .ok reply

private def PairReturnLinks : Prop :=
  ∀ {kind compute}, SumDispatch.Dispatch kind compute →
    BorrowedNone → ClonedNone → CallInstructions.RangeCloned → CallInstructions.AsRefNone →
    ProgramSum.Contracts → ProgramProof.SlotsTake →
    ∀ (p : Program) (i : Inputs p) (e l r : Expr) (a b : Number),
      LinearProgram.lower ⟨e, alloc.vec.Vec.new _⟩ = .ok p.program → e.kind = .Builtin (builtin kind) (binaryArgs l r) →
      l.kind = .Number a → r.kind = .Number b →
      (IsNarrow a ∨ WideCopyValue ∧ WideReads) → (IsNarrow b ∨ WideCopyValue ∧ WideReads) →
      let op := builtinName (builtin kind)
      ∀ (ctx : EvaluationContext) (polls : Polls) (limits : EvaluationLimits),
        limitsOf p.environment = .ok limits → AggregateRun.TwoSteps limits.steps →
        polls 0#u32 ctx = .ok false → polls 1#u32 ctx = .ok false → polls 2#u32 ctx = .ok false →
        ReturnsPair compute p op a b (Program.evaluate_with_context.observed polls p none ctx)


private theorem output_reads {kind compute} {p : Program} {a b : Number}
    (output : PairOutput kind compute p a b) : ProgramSum.CalculationReads compute p (builtinName (builtin kind)) a b := by
  intro handle next call
  obtain ⟨_, n, _, _, _, reads, body⟩ := output
  have eq : (.Ok (.Number (.Wide handle)) : BoundarySpec.Outcome Value) = .Ok (.Number n) := body.1 _ call
  have same := Value.Number.inj (core.result.Result.Ok.inj eq)
  subst n
  exact reads.resolve_right (by unfold IsNarrow; simp)

private theorem publish_full {kind compute} {p : Program} {i : Inputs p} {a b : Number}
    {out : StackDelivery.Returned}
    (pair : PairOutput kind compute p a b)
    (ret : ReturnsPair compute p (builtinName (builtin kind)) a b out)
    (delivery : ProgramSum.FullRun (ProgramProof.ConstantReturns p 0 ∧ ProgramProof.ConstantReturns p 1)
      compute p i (builtinName (builtin kind)) a b out) :
    Run (ConstantReturns p 0 ∧ ConstantReturns p 1 ∧ PairStoreReturns kind p a b) out
      (fun reply => Full p i (builtinName (builtin kind)) a b (.ok reply)) := by
  obtain ⟨k, n, rounded, value, classified, _, body⟩ := pair
  constructor
  · intro reply returned
    obtain ⟨⟨result, slots⟩, call⟩ := ret ⟨reply, returned⟩
    have numeric := body.1 _ call
    dsimp only at numeric
    subst result
    obtain ⟨yes, no⟩ := delivery.2 n slots call classified
    refine ⟨k, rounded, ?_, ?_⟩
    · intro fit
      obtain ⟨m, v, field, same, allowed, domain, observed⟩ := yes (value.symm ▸ fit)
      exact ⟨m, field.symm ▸ same.trans value, field.symm ▸ allowed, field.symm ▸ domain,
        congrArg Result.ok (observed.1 _ returned)⟩
    · intro outside
      obtain ⟨d, report, observed⟩ := no (value.symm ▸ outside)
      exact ⟨d, value ▸ report, congrArg Result.ok (observed.1 _ returned)⟩
  · rintro ⟨c₀, c₁, stores⟩
    obtain ⟨⟨result, slots⟩, call⟩ := body.2 stores
    have numeric := body.1 _ call
    dsimp only at numeric
    subst result
    obtain ⟨yes, no⟩ := delivery.2 n slots call classified
    have constant : ProgramProof.ConstantReturns p 0 ∧ ProgramProof.ConstantReturns p 1 :=
      ⟨constants_at.mp c₀, constants_at.mp c₁⟩
    by_cases fit : Fits 38 (toRational (stored n))
    · obtain ⟨_, _, _, _, _, _, run⟩ := yes fit
      exact run.2 constant
    · obtain ⟨_, _, run⟩ := no fit
      exact run.2 constant

section

open AggregateRun (admitted)
open CallLowering
open CallInstructions
open OutcomeCall.«syntax».names (Builtin)
open PowerBudgetExtract.eval.state (Evaluation)
open LinearAggregateExtract.eval.source_eval (evaluate run_next step)
open StackExtract.eval (eval_builtin_values)
open NumberStorageProof (bind_returned)

private theorem builtin_pair_returned
    (borrowed : BorrowedNone) (cloned : ClonedNone)
    (rangeClone : RangeCloned) (asRef : AsRefNone) (lib : Library)
    (root left right : Expr) (fn : Builtin) (a b : feelite.number.Number)
    (kind : root.kind = .Builtin fn (binaryArgs left right))
    (lhs : left.kind = .Number a) (rhs : right.kind = .Number b)
    (s : Evaluation) (polls : Polls) (steps : Usize) (paid : AggregateRun.TwoSteps steps)
    (first : polls 0#u32 s.context = .ok false) (second : polls 1#u32 s.context = .ok false)
    (third : polls 2#u32 s.context = .ok false)
    (program : LinearProgram) (lowered : LinearProgram.lower ⟨root, alloc.vec.Vec.new _⟩ = .ok program)
    (returned : ∃ reply, evaluate.answer.observed polls s program steps = .ok reply) :
    ∃ reply, eval_builtin_values s root.span fn (builtinName fn)
      ⟨twoArguments (.Number a) (.Number b), 4#u8, none⟩ = .ok reply := by
  let p := builtinTwo root left right fn (.Number a) (.Number b)
  have same : program = p := Result.ok_injective (lowered.symm.trans
    (lower_builtin_two borrowed cloned lib root left right fn a b kind lhs rhs))
  obtain ⟨reply, h⟩ := returned
  rw [same] at h
  have load : At p 0#u32 (.Copy 1#u32 (.Constant 0#u32)) (site left) :=
    ⟨index_vector _ _ rfl rfl, index_vector _ _ rfl rfl⟩
  have loadRight : At p 1#u32 (.Copy 2#u32 (.Constant 1#u32)) (site right) :=
    ⟨index_vector _ _ rfl rfl, index_vector _ _ rfl rfl⟩
  have argLeft : Index p.constants 0#u32 = .ok (.Number a) := index_vector _ _ rfl rfl
  have argRight : Index p.constants 1#u32 = .ok (.Number b) := index_vector _ _ rfl rfl
  have copyArg (n : feelite.number.Number) :
      LinearAggregateExtract.value.Value.Insts.CoreCloneClone.clone (.Number n) = .ok (.Number n) := by
    simp only [LinearAggregateExtract.value.Value.Insts.CoreCloneClone.clone, copy lib, Std.bind_ok]
  obtain ⟨afterLeft, afterRight, afterCall, payL, payR, payC⟩ := paid
  have copyLeft := copy_admitted (next := 1#u32) load argLeft (copyArg a)
    (items := [.Null, .Null, .Null]) (bound := by simp; scalar_tac) (offset := 1) rfl
    (by scalar_tac) (admitted polls 0#u32 s steps afterLeft payL first) rfl
  have copyRight := copy_admitted (next := 2#u32) loadRight argRight (copyArg b)
    (items := [.Null, .Number a, .Null]) (bound := by simp; scalar_tac) (offset := 2) rfl
    (by scalar_tac) (admitted polls 1#u32 s afterLeft afterRight payR second) rfl
  rw [evaluate.answer.observed_start, initial_three (program := p) rfl, initial_budget,
    Std.bind_ok, Std.bind_ok, run_next.answer.observed_next] at h
  rw [copyLeft] at h
  simp only [Std.bind_ok, Std.uncurry_apply_pair, core.result.Result.Insts.CoreOpsTry.branch, List.set] at h
  rw [run_next.answer.observed_next, copyRight] at h
  simp only [Std.bind_ok, Std.uncurry_apply_pair, core.result.Result.Insts.CoreOpsTry.branch, List.set] at h
  have callAt : At p 2#u32 (.Call 0#u32 1#u32 0#u32) (builtinSite root fn) :=
    ⟨index_vector _ _ rfl rfl, index_vector _ _ rfl rfl⟩
  have entry : Index p.calls 0#u32 = .ok ⟨.Builtin fn, 2#u32, none⟩ :=
    index_vector _ _ rfl rfl
  have call := step_builtin (polls := polls) rangeClone asRef s ⟨afterRight⟩
    0#u32 1#u32 0#u32 2#u32 fn (builtinName fn)
    twoWindow (twoArguments (.Number a) (.Number b)) callAt entry rfl
    (double_window 2#u32 .Null (.Number a) (.Number b))
  rw [guarded_admitted (pc := 3#u32)
    (admitted polls 2#u32 s afterRight afterCall payC third) rfl] at call
  rw [run_next.answer.observed_next, call] at h
  obtain ⟨_, callResult, _⟩ := bind_returned h
  unfold callOutcome at callResult
  erw [CallExecution.numeric_pair_kind, Std.bind_ok] at callResult
  obtain ⟨result, found, _⟩ := bind_returned callResult
  exact ⟨result, found⟩

private theorem observed_inner_returned (take : ProgramTake) (polls : Polls)
    (p : Program) (i : Inputs p) (ctx : EvaluationContext) (limits : EvaluationLimits)
    (cost : limitsOf p.environment = .ok limits)
    (returned : ∃ reply, Program.evaluate_with_context.observed polls p none ctx = .ok reply) :
    ∃ reply, evaluate.answer.observed polls (start i ctx limits) p.program limits.steps = .ok reply := by
  obtain ⟨reply, returned⟩ := returned
  have opt := i.borrowed
  unfold Viewed at opt
  simp only [Program.evaluate_with_context.observed, Program.run.observed, core.option.Option.map,
    initial_evaluator, opt, Std.bind_ok, Std.bind_assoc] at returned
  obtain ⟨⟨r, regs, slots⟩, actual, _⟩ := bind_returned returned
  have projected := host take polls p.program none p.environment ctx limits none i.callbacks
    cost rfl i.environment
  change Std.bind (ProgramExtract.eval.evaluate_host_aware.observed polls p.program none
    p.environment ctx (.new _) emptyWideSlots) _ = _ at projected
  rw [actual, Std.bind_ok] at projected
  obtain ⟨_, inner, _⟩ := bind_returned projected.symm
  unfold OutcomeCall.eval.evaluate_host_aware_from_state.observed at inner
  obtain ⟨value, ran, _⟩ := bind_returned inner
  exact ⟨value, ran⟩

private theorem pair_return_links : PairReturnLinks := by
  intro kind compute dispatch borrowed cloned rangeClone asRef c take p i e l r a b compiled shape lhs rhs
    readsA readsB
  dsimp only
  intro ctx polls limits cost paid first second third ret
  let s := start i ctx limits
  have inner := observed_inner_returned (ProgramProof.program_take_of_slots take) polls p i ctx limits cost ret
  obtain ⟨answer, call⟩ := builtin_pair_returned borrowed cloned rangeClone asRef c.library
    e l r (builtin kind) a b shape lhs rhs s polls limits.steps paid first second third p.program compiled inner
  have args : twoArguments (.Number a) (.Number b) = pair a b := rfl
  rw [args] at call
  have free := SumCost.charge c.projection c.fold a b (readsA.imp_right And.right) (readsB.imp_right And.right)
  rw [dispatch c.text c.backing c.transpose, SumCost.bound] at call
  change Std.bind (SumDispatch.cost (pair a b)) _ = .ok answer at call
  rw [free, Std.bind_ok, PowerAccountSpend.zero, Std.bind_ok] at call
  have nonempty : (pair a b).val.length ≠ 0 := by simp [pair]
  simp only [Std.uncurry_apply_pair, ite_eq_right nonempty] at call
  obtain ⟨result, returned, _⟩ := bind_returned call
  have origin := (AggregateSum.pair_origin borrowed cloned c.library p e l r (builtin kind) a b
    compiled shape lhs rhs).1
  exact ⟨result, by simpa only [AggregateSum.result, origin, s, start, initial] using returned⟩

end

private theorem observed_for {kind compute}
    (kernel : BoundedPairAt kind compute PairKernelOutput)
    (borrowed : BorrowedNone) (cloned : ClonedNone)
    (rangeClone : CallInstructions.RangeCloned) (asRef : CallInstructions.AsRefNone)
    (dispatch : SumDispatch.Dispatch kind compute)
    (which : PublicClassificationPremises.StorageContracts DecimalClassificationProved.Calls True → Operation kind compute) :
    Observed kind := by
  intro c take p i ctx e l r a b
    polls x y z compiled shape lhs rhs ha hb scale first second third inputs
  obtain ⟨limits, cost, run⟩ := ProgramSum.observedFor borrowed cloned rangeClone asRef dispatch
    (ProgramProof.program_take_of_slots take) c p i ctx e l r a b polls x y z compiled shape lhs rhs first second third
    (fun hx hy hz lim configured paid => by
      obtain ⟨digits, option, selection, content⟩ := inputs hx hy hz lim configured paid
      obtain ⟨ra, rb⟩ := input_content content
      have pair := bounded_pair_output_of_kernel kernel (which digits) c.text digits option p a b ha hb scale selection content
      exact ⟨ra, rb, output_reads pair⟩)
  refine ⟨limits, cost, ?_⟩
  rcases run with stopped | limited | ⟨_, _, _, _, full⟩
  · exact .inl stopped
  · exact .inr (.inl limited)
  refine pairChecked borrowed cloned kind (ProgramProof.program_take_of_slots take) p i ctx e l r a b
    polls x y z limits cost c compiled shape lhs rhs first second third (fun hx hy hz paid => ?_)
  obtain ⟨digits, option, selection, content⟩ := inputs hx hy hz limits cost paid
  obtain ⟨ra, rb⟩ := input_content content
  have pair := bounded_pair_output_of_kernel kernel (which digits) c.text digits option p a b ha hb scale selection content
  have ret := pair_return_links dispatch borrowed cloned rangeClone asRef c take p i e l r a b
    compiled shape lhs rhs ra rb ctx polls limits cost paid (hx ▸ first) (hy ▸ second hx) (hz ▸ third hx hy)
  exact publish_full pair ret full

private theorem context_for {kind compute}
    (kernel : BoundedPairAt kind compute PairKernelOutput)
    (borrowed : BorrowedNone) (cloned : ClonedNone)
    (rangeClone : CallInstructions.RangeCloned) (asRef : CallInstructions.AsRefNone)
    (dispatch : SumDispatch.Dispatch kind compute)
    (which : PublicClassificationPremises.StorageContracts DecimalClassificationProved.Calls True → Operation kind compute) :
    ContextResult kind := by
  intro c take p i ctx reply e l r a b
    compiled shape lhs rhs ha hb scale poll inputs
  have run := observed_for kernel borrowed cloned rangeClone asRef dispatch which c take p i ctx e l r a b
    Polls.fixed reply reply reply compiled shape lhs rhs ha hb scale poll (fun _ => poll) (fun _ _ => poll)
    (fun h _ _ => inputs h)
  rw [fixed_program] at run
  exact run

private theorem basic_for {kind compute}
    (kernel : BoundedPairAt kind compute PairKernelOutput)
    (borrowed : BorrowedNone) (cloned : ClonedNone)
    (rangeClone : CallInstructions.RangeCloned) (asRef : CallInstructions.AsRefNone)
    (dispatch : SumDispatch.Dispatch kind compute)
    (which : PublicClassificationPremises.StorageContracts DecimalClassificationProved.Calls True → Operation kind compute) :
    Basic kind := by
  intro c take unset view heap p i e l r a b
    compiled shape lhs rhs ha hb scale inputs
  obtain ⟨ctx, limits, created, cost, projects, routed⟩ := ProgramSum.basicFor borrowed cloned rangeClone asRef dispatch
    (ProgramProof.program_take_of_slots take) c unset view heap p i e l r a b compiled shape lhs rhs (fun lim configured paid => by
      obtain ⟨digits, option, selection, content⟩ := inputs lim configured paid
      obtain ⟨readsA, readsB⟩ := input_content content
      have pair := bounded_pair_output_of_kernel kernel (which digits) c.text digits option p a b ha hb scale selection content
      exact ⟨readsA, readsB, output_reads pair⟩)
  refine ⟨ctx, limits, created, cost, projects, ?_⟩
  rcases routed with stopped | limited | ⟨_, delivery⟩
  · exact .inl stopped
  · exact .inr (.inl limited)
  obtain ⟨freshCtx, freshRun, _, poll⟩ := fresh unset view heap
  have same := Result.ok_injective (freshRun.symm.trans created)
  subst ctx
  have evaluated : Program.evaluate p = Program.evaluate_with_context.observed Polls.fixed p none freshCtx := by
    rw [fixed_program]
    simp only [Program.evaluate, created, Std.bind_ok]
  rw [evaluated]
  refine pairChecked borrowed cloned kind (ProgramProof.program_take_of_slots take) p i freshCtx e l r a b
    Polls.fixed false false false limits cost c compiled shape lhs rhs poll (fun _ => poll) (fun _ _ => poll)
    (fun _ _ _ paid => ?_)
  rw [← evaluated]
  obtain ⟨digits, option, selection, content⟩ := inputs limits cost paid
  obtain ⟨readsA, readsB⟩ := input_content content
  have pair := bounded_pair_output_of_kernel kernel (which digits) c.text digits option p a b ha hb scale selection content
  have observed := pair_return_links dispatch borrowed cloned rangeClone asRef c take p i e l r a b
    compiled shape lhs rhs readsA readsB freshCtx Polls.fixed limits cost paid poll poll poll
  have direct : ReturnsPair compute p (builtinName (builtin kind)) a b (Program.evaluate p) :=
    fun r => observed (evaluated ▸ r)
  have projected : ReturnsPair compute p (builtinName (builtin kind)) a b (Program.evaluate_value p) := by
    rintro ⟨reply, returned⟩
    unfold Program.evaluate_value at returned
    obtain ⟨r, call, _⟩ := NumberStorageProof.bind_returned returned
    exact direct ⟨r, call⟩
  obtain ⟨k, n, rounded, value, classified, readsOut, body⟩ := pair
  refine ⟨k, rounded, ?_⟩
  by_cases call : ∃ actual, AggregateSum.result compute p (builtinName (builtin kind)) a b = .ok actual
  · obtain ⟨⟨result, slots⟩, call⟩ := call
    have numeric := body.1 _ call
    dsimp only at numeric
    subst result
    obtain ⟨yes, no⟩ := delivery.2 n slots call classified
    have limit {α : Type} {r : Result α} {post : α → Prop}
        (h : Run (ProgramProof.ConstantReturns p 0 ∧ ProgramProof.ConstantReturns p 1) r post) :
        Run (ConstantReturns p 0 ∧ ConstantReturns p 1 ∧ PairStoreReturns kind p a b) r post :=
      ⟨h.1, fun c => h.2 ⟨constants_at.mp c.1, constants_at.mp c.2.1⟩⟩
    constructor
    · intro fit
      obtain ⟨m, v, field, same, allowed, domain, full, short⟩ := yes (value.symm ▸ fit)
      exact ⟨m, field.symm ▸ same.trans value, field.symm ▸ allowed, field.symm ▸ domain,
        limit full, limit short⟩
    · intro outside
      obtain ⟨d, report, full, short⟩ := no (value.symm ▸ outside)
      exact ⟨d, value ▸ report, limit full, limit short⟩
  · have impossible {α : Type} {r : Result α} (back : ReturnsPair compute p (builtinName (builtin kind)) a b r)
        {post : α → Prop} : Run (ConstantReturns p 0 ∧ ConstantReturns p 1 ∧ PairStoreReturns kind p a b) r post :=
      ⟨fun reply h => (call (back ⟨reply, h⟩)).elim, fun returns => (call (body.2 returns.2.2)).elim⟩
    have held : Holds (stored n) (toRational (stored n)) := ⟨valueEq _, classified⟩
    constructor
    · intro fit
      exact ⟨n, value, classified, (ExactStack.classifies held).mpr (value.symm ▸ fit),
        impossible direct, impossible projected⟩
    · intro outside
      obtain ⟨why, _, allowed, _⟩ := ExactStack.explanation c.projection c.text p.program.origin.span
        (builtinName (builtin kind)) n (toRational (stored n)) held (value.symm ▸ outside) readsOut
      let d := mark i.source.source_id ⟨p.program.origin.span, .Borrowed (toStr "NUMBER_OVERFLOW"),
        builtinName (builtin kind), ExactStack.reason why, none, toStr "DMN-1.6/numeric-semantics"⟩
      have report : RangeReport d (builtinName (builtin kind)) i.source.source_id p.program.origin.span why :=
        (Reports.of_borrowed rfl).range rfl
      exact ⟨d, ⟨why, value ▸ allowed, report⟩, impossible direct, impossible projected⟩

private theorem observed_of_outputs (kernel : BoundedPairKernel)
    (borrowed : BorrowedNone) (cloned : ClonedNone)
    (rangeClone : CallInstructions.RangeCloned) (asRef : CallInstructions.AsRefNone) :
    Checks.observed := by
  intro kind compute which
  exact observed_for (@kernel kind compute) borrowed cloned rangeClone asRef (MeanPair.dispatch which) (fun _ => which)

theorem observed (borrowed : BorrowedNone) (cloned : ClonedNone)
    (rangeClone : CallInstructions.RangeCloned) (asRef : CallInstructions.AsRefNone) : Checks.observed := by
  refine fun which => observed_of_outputs (bounded_pair_kernel MeanBoundary.kernel_mean MeanBoundary.even) borrowed cloned rangeClone asRef which

private theorem context_of_outputs (kernel : BoundedPairKernel)
    (borrowed : BorrowedNone) (cloned : ClonedNone)
    (rangeClone : CallInstructions.RangeCloned) (asRef : CallInstructions.AsRefNone) :
    Checks.context := by
  intro kind compute which
  exact context_for (@kernel kind compute) borrowed cloned rangeClone asRef (MeanPair.dispatch which) (fun _ => which)

theorem context (borrowed : BorrowedNone) (cloned : ClonedNone)
    (rangeClone : CallInstructions.RangeCloned) (asRef : CallInstructions.AsRefNone) : Checks.context := by
  refine fun which => context_of_outputs (bounded_pair_kernel MeanBoundary.kernel_mean MeanBoundary.even) borrowed cloned rangeClone asRef which

private theorem basic_of_outputs (kernel : BoundedPairKernel)
    (borrowed : BorrowedNone) (cloned : ClonedNone)
    (rangeClone : CallInstructions.RangeCloned) (asRef : CallInstructions.AsRefNone) :
    Checks.basic := by
  intro kind compute which
  exact basic_for (@kernel kind compute) borrowed cloned rangeClone asRef (MeanPair.dispatch which) (fun _ => which)

theorem basic (borrowed : BorrowedNone) (cloned : ClonedNone)
    (rangeClone : CallInstructions.RangeCloned) (asRef : CallInstructions.AsRefNone) : Checks.basic := by
  refine fun which => basic_of_outputs (bounded_pair_kernel MeanBoundary.kernel_mean MeanBoundary.even) borrowed cloned rangeClone asRef which

private theorem complete_with_kernel {kind compute} (kernel : BoundedPairAt kind compute PairKernelOutput)
    (borrowed : BorrowedNone) (cloned : ClonedNone)
    (rangeClone : CallInstructions.RangeCloned) (asRef : CallInstructions.AsRefNone)
    (dispatch : SumDispatch.Dispatch kind compute)
    (which : PublicClassificationPremises.StorageContracts DecimalClassificationProved.Calls True → Operation kind compute) :
    Complete kind :=
  ⟨observed_for kernel borrowed cloned rangeClone asRef dispatch which,
    context_for kernel borrowed cloned rangeClone asRef dispatch which,
    basic_for kernel borrowed cloned rangeClone asRef dispatch which⟩

theorem mean (borrowed : BorrowedNone) (cloned : ClonedNone)
    (rangeClone : CallInstructions.RangeCloned) (asRef : CallInstructions.AsRefNone) : Checks.mean := by
  intro contracts
  apply complete_with_kernel (bounded_mean_kernel MeanBoundary.kernel_mean) borrowed cloned rangeClone asRef
    MeanDispatch.meanDispatch (fun _ => .average contracts)

theorem median (borrowed : BorrowedNone) (cloned : ClonedNone)
    (rangeClone : CallInstructions.RangeCloned) (asRef : CallInstructions.AsRefNone) : Checks.median := by
  intro contracts
  exact complete_with_kernel (bounded_median_kernel MeanBoundary.even) borrowed cloned rangeClone asRef
    MeanDispatch.medianDispatch (fun _ => .middle contracts)

theorem observedFromWords (borrowed : BorrowedNone) (cloned : ClonedNone)
    (rangeClone : CallInstructions.RangeCloned) (asRef : CallInstructions.AsRefNone) : Checks.observedFromWords := by
  intro kind compute which
  apply observed_for (bounded_pair_kernel MeanBoundary.kernel_mean MeanBoundary.even) borrowed cloned rangeClone asRef which.dispatch (fun digits => which.operation digits)

theorem contextFromWords (borrowed : BorrowedNone) (cloned : ClonedNone)
    (rangeClone : CallInstructions.RangeCloned) (asRef : CallInstructions.AsRefNone) : Checks.contextFromWords := by
  intro kind compute which
  apply context_for (bounded_pair_kernel MeanBoundary.kernel_mean MeanBoundary.even) borrowed cloned rangeClone asRef which.dispatch (fun digits => which.operation digits)

theorem basicFromWords (borrowed : BorrowedNone) (cloned : ClonedNone)
    (rangeClone : CallInstructions.RangeCloned) (asRef : CallInstructions.AsRefNone) : Checks.basicFromWords := by
  intro kind compute which
  apply basic_for (bounded_pair_kernel MeanBoundary.kernel_mean MeanBoundary.even) borrowed cloned rangeClone asRef which.dispatch (fun digits => which.operation digits)

theorem meanFromWords (borrowed : BorrowedNone) (cloned : ClonedNone)
    (rangeClone : CallInstructions.RangeCloned) (asRef : CallInstructions.AsRefNone) : Checks.meanFromWords := by
  intro calls
  let op := OperationCalls.average calls
  apply complete_with_kernel (bounded_mean_kernel MeanBoundary.kernel_mean) borrowed cloned rangeClone asRef
    op.dispatch (fun digits => op.operation digits)

theorem medianFromWords (borrowed : BorrowedNone) (cloned : ClonedNone)
    (rangeClone : CallInstructions.RangeCloned) (asRef : CallInstructions.AsRefNone) : Checks.medianFromWords := by
  intro calls
  let op := OperationCalls.middle calls
  exact complete_with_kernel (bounded_median_kernel MeanBoundary.even) borrowed cloned rangeClone asRef
    op.dispatch (fun digits => op.operation digits)

end
end Feelite.MeanResult

#print axioms Feelite.MeanPair.answer
#print axioms Feelite.MeanPair.stored
#print axioms Feelite.MeanResult.observed
#print axioms Feelite.MeanResult.context
#print axioms Feelite.MeanResult.basic
#print axioms Feelite.MeanResult.mean
#print axioms Feelite.MeanResult.median
#print axioms Feelite.MeanPair.answerFromWords
#print axioms Feelite.MeanPair.storedFromWords
#print axioms Feelite.MeanResult.observedFromWords
#print axioms Feelite.MeanResult.contextFromWords
#print axioms Feelite.MeanResult.basicFromWords
#print axioms Feelite.MeanResult.meanFromWords
#print axioms Feelite.MeanResult.medianFromWords
