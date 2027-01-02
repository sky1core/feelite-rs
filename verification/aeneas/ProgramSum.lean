import ProgramSource
import SumBoundary
import AggregateSum
import AggregatePublic
import CallLowering
import RestatementView

namespace Feelite.ProgramSum

open Aeneas Aeneas.Std BoundarySpec RestatementView
open DecimalStorage (Fits)
open AggregateRestatement (toRational)
open PowerBudgetExtract (Polls)
open OutcomeCall.«syntax».ast (Expr)
open OutcomeCall.«syntax».names (NumericAggregate)
open ProgramExtract.program (Program)
open ProgramExtract.evaluation_context (EvaluationContext CancellationSignal)
open ProgramProof
open CallLowering (binaryArgs builtinName BorrowedNone ClonedNone)
open SumDispatch (Dispatch)
open BandSplitExtract.eval.builtin_aggregate (SumPurpose)
open LinearAggregateExtract.eval.linear (LinearProgram)
open OperandCall.value (Value)
open feelite.number (WideSlots)
open feelite.feelite_decnum (DecimalScale)
open SumCost (builtin pair)
open PowerDiagnostics (numeric)
open AggregateRun (RefusesTwo)
open AggregateSum (Guarded WithSteps)
open AggregateRun (TwoSteps)

noncomputable section

open feelite.feelite_decnum.fixed_exact.normalized (ExactDecimal FixedExactError)
open ExactOperators (Projection)
open PowerDiagnostics (Text)
open SumCost (Fold)

structure Contracts : Prop where
  library : CallLowering.Library
  transpose : SumDispatch.Transpose
  text : Text
  projection : Projection
  backing : SumArguments.Backing
  fold : Fold

abbrev Contracts.dispatch (c : Contracts) : AggregateSum.DispatchContracts :=
  ⟨c.text, c.backing, c.transpose, c.projection⟩

abbrev result := AggregateSum.result

abbrev SlotCalculation := WideSlots → Slice Value → DecimalScale → Span → Str → SlotOutcome Value

def CalculationReads (compute : SlotCalculation) (p : Program) (op : Str) (a b : Number) : Prop :=
  ∀ handle next,
    compute emptyWideSlots (pair a b) (scaleOf p.environment) p.program.origin.span op =
      .ok (.Ok (.Number (.Wide handle)), next) → WideReads

def Publishes (p : Program) (i : Inputs p) (op : Str) (q : ℚ)
    (accept : Number → Prop) (reject : feelite.diagnostic.Diagnostic → Prop) : Prop :=
  (Fits 38 q → ∃ n v, RestatementView.stored n = v ∧ toRational v = q ∧ Classified v ∧ v.2 = .Ok () ∧ accept n) ∧
  (¬ Fits 38 q → ∃ d, OutsideRange q d op i.source.source_id p.program.origin.span ∧ reject d)

def Delivers (compute : SlotCalculation) (p : Program) (i : Inputs p) (op : Str) (a b : Number)
    (accept : Number → Prop) (reject : feelite.diagnostic.Diagnostic → Prop) : Prop :=
  let run := compute emptyWideSlots (pair a b) (scaleOf p.environment) p.program.origin.span op
  (∀ code msg next, run = .ok (.Err (numeric p.program.origin.span op code msg), next) →
    ∃ d, Reports d op i.source.source_id p.program.origin.span code ∧ d.message = msg ∧ reject d) ∧
  (∀ n next, run = .ok (.Ok (.Number n), next) → Classified (stored n) →
    Publishes p i op (toRational (stored n)) accept reject)


def KernelReturnsAt (s : WideSlots)
    (run : Result (core.result.Result ExactDecimal FixedExactError)) : Prop :=
  ∀ d, run = .ok (.Ok d) → SumBoundary.StorageReturnsAt s d

def KernelPublicationReads (run : Result (core.result.Result ExactDecimal FixedExactError)) : Prop :=
  ∀ d w, run = .ok (.Ok d) → SumBoundary.storageChoice d = .ok (some (.Wide w)) → WideReads

def KernelContent (run : Result (core.result.Result ExactDecimal FixedExactError)) : Prop :=
  ∀ d, run = .ok (.Ok d) →
    SumBoundary.StorageContractsFor d ∧ (∀ w, SumBoundary.storageChoice d = .ok (some (.Wide w)) → StoreValue)

def EmptyKernelContent (run : Result (core.result.Result ExactDecimal FixedExactError)) : Prop :=
  ∀ d, run = .ok (.Ok d) →
    SumBoundary.StorageContractsFor d ∧
      (∀ w, SumBoundary.storageChoice d = .ok (some (.Wide w)) → WideNewValue ∧ WideCopyValue)

def Full (compute : SlotCalculation) (p : Program) (i : Inputs p)
    (op : Str) (a b : Number) (out : StackDelivery.Returned) : Prop :=
  Delivers compute p i op a b
    (fun n => out = .ok (.Ok (.Value (.Number n))))
    (fun d => out = .ok (.Ok (.NullWithError d)))

def Both (compute : SlotCalculation) (p : Program) (i : Inputs p)
    (op : Str) (a b : Number) : Prop :=
  Delivers compute p i op a b
    (fun n => Program.evaluate p = .ok (.Ok (.Value (.Number n))) ∧
      Program.evaluate_value p = .ok (.Ok (.Number n)))
    (fun d => Program.evaluate p = .ok (.Ok (.NullWithError d)) ∧
      Program.evaluate_value p = .ok (.Err (.Diagnostic d)))

def FullRun (returns : Prop) (compute : SlotCalculation) (p : Program) (i : Inputs p)
    (op : Str) (a b : Number) (out : StackDelivery.Returned) : Prop :=
  Delivers compute p i op a b
    (fun n => Run returns out (· = .Ok (.Value (.Number n))))
    (fun d => Run returns out (· = .Ok (.NullWithError d)))

def BothRun (returns : Prop) (compute : SlotCalculation) (p : Program) (i : Inputs p)
    (op : Str) (a b : Number) : Prop :=
  Delivers compute p i op a b
    (fun n => Run returns (Program.evaluate p) (· = .Ok (.Value (.Number n))) ∧
      Run returns (Program.evaluate_value p) (· = .Ok (.Number n)))
    (fun d => Run returns (Program.evaluate p) (· = .Ok (.NullWithError d)) ∧
      Run returns (Program.evaluate_value p) (· = .Err (.Diagnostic d)))

def Observed (kind : NumericAggregate) (compute : SlotCalculation) : Prop :=
  ProgramTake → Contracts → ∀ (p : Program) (i : Inputs p) (ctx : EvaluationContext)
    (e l r : Expr) (a b : Number) (polls : Polls) (x y z : Bool),
    LinearProgram.lower ⟨e, alloc.vec.Vec.new _⟩ = .ok p.program →
    e.kind = .Builtin (builtin kind) (binaryArgs l r) →
    l.kind = .Number a → r.kind = .Number b →
    polls 0#u32 ctx = .ok x → (x = false → polls 1#u32 ctx = .ok y) →
    (x = false → y = false → polls 2#u32 ctx = .ok z) →
    (x = false → y = false → z = false → WithSteps p TwoSteps (
      (IsNarrow a ∨ WideCopyValue ∧ WideReads) ∧ (IsNarrow b ∨ WideCopyValue ∧ WideReads) ∧
        CalculationReads compute p (builtinName (builtin kind)) a b)) →
    let out := Program.evaluate_with_context.observed polls p none ctx
    ∃ limits, limitsOf p.environment = .ok limits ∧
      Guarded (RefusesTwo polls (start i ctx limits) limits.steps e l r (builtin kind) a b)
        (AggregateRun.EntersTwo polls (start i ctx limits) limits.steps) i.source.source_id out
        (x = false ∧ y = false ∧ z = false ∧ FullRun (ConstantReturns p 0 ∧ ConstantReturns p 1) compute p i (builtinName (builtin kind)) a b out)

def ContextResult (kind : NumericAggregate) (compute : SlotCalculation) : Prop :=
  ProgramTake → Contracts → ∀ (p : Program) (i : Inputs p) (ctx : EvaluationContext) (reply : Bool)
    (e l r : Expr) (a b : Number),
    LinearProgram.lower ⟨e, alloc.vec.Vec.new _⟩ = .ok p.program →
    e.kind = .Builtin (builtin kind) (binaryArgs l r) →
    l.kind = .Number a → r.kind = .Number b → EvaluationContext.is_cancelled ctx = .ok reply →
    (reply = false → WithSteps p TwoSteps (
      (IsNarrow a ∨ WideCopyValue ∧ WideReads) ∧ (IsNarrow b ∨ WideCopyValue ∧ WideReads) ∧
        CalculationReads compute p (builtinName (builtin kind)) a b)) →
    let out := Program.evaluate_with_context p none ctx
    ∃ limits, limitsOf p.environment = .ok limits ∧
      Guarded (RefusesTwo Polls.fixed (start i ctx limits) limits.steps e l r (builtin kind) a b)
        (AggregateRun.EntersTwo Polls.fixed (start i ctx limits) limits.steps) i.source.source_id out
        (reply = false ∧ FullRun (ConstantReturns p 0 ∧ ConstantReturns p 1) compute p i (builtinName (builtin kind)) a b out)

def Basic (kind : NumericAggregate) (compute : SlotCalculation) : Prop :=
  ProgramTake → Contracts → Unset → Viewed (none : Option CancellationSignal) → (∃ a, DefaultStorage = .ok a) →
  ∀ (p : Program) (i : Inputs p) (e l r : Expr) (a b : Number),
    LinearProgram.lower ⟨e, alloc.vec.Vec.new _⟩ = .ok p.program →
    e.kind = .Builtin (builtin kind) (binaryArgs l r) →
    l.kind = .Number a → r.kind = .Number b →
    WithSteps p TwoSteps ((IsNarrow a ∨ WideCopyValue ∧ WideReads) ∧
      (IsNarrow b ∨ WideCopyValue ∧ WideReads) ∧ CalculationReads compute p (builtinName (builtin kind)) a b) →
    ∃ ctx limits, EvaluationContext.new = .ok ctx ∧ limitsOf p.environment = .ok limits ∧
      Projects (Program.evaluate p) (Program.evaluate_value p) ∧
      Guarded (RefusesTwo Polls.fixed (start i ctx limits) limits.steps e l r (builtin kind) a b)
        (AggregateRun.EntersTwo Polls.fixed (start i ctx limits) limits.steps)
        i.source.source_id (Program.evaluate p)
        (BothRun (ConstantReturns p 0 ∧ ConstantReturns p 1) compute p i (builtinName (builtin kind)) a b)

def ObservedRun : Prop :=
  ProgramTake → Contracts → ∀ (p : Program) (i : Inputs p) (ctx : EvaluationContext)
    (e l r : Expr) (a b : Number) (polls : Polls) (x y z : Bool),
    LinearProgram.lower ⟨e, alloc.vec.Vec.new _⟩ = .ok p.program →
    e.kind = .Builtin (builtin .Sum) (binaryArgs l r) →
    l.kind = .Number a → r.kind = .Number b →
    polls 0#u32 ctx = .ok x → (x = false → polls 1#u32 ctx = .ok y) →
    (x = false → y = false → polls 2#u32 ctx = .ok z) →
    let kernel := SumDispatch.kernel (pair a b) .Exact (scaleOf p.environment)
    (x = false → y = false → z = false → WithSteps p TwoSteps (
      (IsNarrow a ∧ IsNarrow b ∨ WideCopyValue ∧ WideReads) ∧ EmptyKernelContent kernel ∧ KernelPublicationReads kernel)) →
    let out := Program.evaluate_with_context.observed polls p none ctx
    ∃ limits, limitsOf p.environment = .ok limits ∧
      Guarded (RefusesTwo polls (start i ctx limits) limits.steps e l r (builtin .Sum) a b)
        (AggregateRun.EntersTwo polls (start i ctx limits) limits.steps) i.source.source_id out
        (x = false ∧ y = false ∧ z = false ∧
          FullRun (ConstantReturns p 0 ∧ ConstantReturns p 1 ∧ KernelReturnsAt emptyWideSlots kernel)
          SumDispatch.sum p i (builtinName (builtin .Sum)) a b out)

def ContextResultRun : Prop :=
  ProgramTake → Contracts → ∀ (p : Program) (i : Inputs p) (ctx : EvaluationContext) (reply : Bool)
    (e l r : Expr) (a b : Number),
    LinearProgram.lower ⟨e, alloc.vec.Vec.new _⟩ = .ok p.program →
    e.kind = .Builtin (builtin .Sum) (binaryArgs l r) →
    l.kind = .Number a → r.kind = .Number b → EvaluationContext.is_cancelled ctx = .ok reply →
    let kernel := SumDispatch.kernel (pair a b) .Exact (scaleOf p.environment)
    (reply = false → WithSteps p TwoSteps (
      (IsNarrow a ∧ IsNarrow b ∨ WideCopyValue ∧ WideReads) ∧ EmptyKernelContent kernel ∧ KernelPublicationReads kernel)) →
    let out := Program.evaluate_with_context p none ctx
    ∃ limits, limitsOf p.environment = .ok limits ∧
      Guarded (RefusesTwo Polls.fixed (start i ctx limits) limits.steps e l r (builtin .Sum) a b)
        (AggregateRun.EntersTwo Polls.fixed (start i ctx limits) limits.steps) i.source.source_id out
        (reply = false ∧ FullRun (ConstantReturns p 0 ∧ ConstantReturns p 1 ∧ KernelReturnsAt emptyWideSlots kernel)
          SumDispatch.sum p i (builtinName (builtin .Sum)) a b out)

def BasicRun : Prop :=
  ProgramTake → Contracts → Unset → Viewed (none : Option CancellationSignal) → (∃ a, DefaultStorage = .ok a) →
  ∀ (p : Program) (i : Inputs p) (e l r : Expr) (a b : Number),
    LinearProgram.lower ⟨e, alloc.vec.Vec.new _⟩ = .ok p.program →
    e.kind = .Builtin (builtin .Sum) (binaryArgs l r) →
    l.kind = .Number a → r.kind = .Number b →
    let kernel := SumDispatch.kernel (pair a b) .Exact (scaleOf p.environment)
    WithSteps p TwoSteps ((IsNarrow a ∧ IsNarrow b ∨ WideCopyValue ∧ WideReads) ∧ EmptyKernelContent kernel ∧ KernelPublicationReads kernel) →
    ∃ ctx limits, EvaluationContext.new = .ok ctx ∧ limitsOf p.environment = .ok limits ∧
      Projects (Program.evaluate p) (Program.evaluate_value p) ∧
      Guarded (RefusesTwo Polls.fixed (start i ctx limits) limits.steps e l r (builtin .Sum) a b)
        (AggregateRun.EntersTwo Polls.fixed (start i ctx limits) limits.steps)
        i.source.source_id (Program.evaluate p)
        (BothRun (ConstantReturns p 0 ∧ ConstantReturns p 1 ∧ KernelReturnsAt emptyWideSlots kernel)
          SumDispatch.sum p i (builtinName (builtin .Sum)) a b)

private theorem valueEq (d : RestatementView.StoredValue) : BoundarySpec.value d = toRational d := by
  unfold BoundarySpec.value toRational
  rw [BoundaryCommon.valueOf_eq]
  unfold RestatementView.value RestatementView.coefficientValue PublicClassificationSpec.coefficientValue
  cases d.1.negative <;> simp

private theorem readsNumber (n : Number) (read : ∀ handle, n = .Wide handle → WideReads) :
    WideReads ∨ IsNarrow n := by
  cases n with
  | Narrow n => exact Or.inr trivial
  | Wide handle => exact Or.inl (read handle rfl)

private theorem holdsClassified (n : Number) (classified : Classified (stored n)) :
    Holds (stored n) (toRational (stored n)) := by
  exact ⟨valueEq (stored n), classified⟩

private theorem run_of_eq {α : Type} {ret : Prop} {result : Result α} {v : α}
    (eq : result = .ok v) : Run ret result (· = v) :=
  ⟨fun _ good => Result.ok_injective (good.symm.trans eq), fun _ => ⟨v, eq⟩⟩

private theorem deliversRun (p : Program) (i : Inputs p) (op : Str) (a b : Number)
    (compute : SlotCalculation) (read : CalculationReads compute p op a b)
    {accept : Number → Prop} {reject : feelite.diagnostic.Diagnostic → Prop}
    {acceptRun : Number → Prop} {rejectRun : feelite.diagnostic.Diagnostic → Prop}
    (delivers : AggregateSum.Delivers compute p i op a b accept reject)
    (yes : ∀ n, accept n → acceptRun n)
    (no : ∀ d, reject d → rejectRun d) :
    Delivers compute p i op a b acceptRun rejectRun := by
  constructor
  · intro code msg next bad
    obtain ⟨d, reports, message, rejected⟩ := delivers.1 code msg next bad
    exact ⟨d, reports, message, no d rejected⟩
  · intro n next good classified
    have reads := readsNumber n (fun handle eq => read handle next (eq ▸ good))
    obtain ⟨yesPub, noPub⟩ := delivers.2 n (toRational (stored n)) next good
      (holdsClassified n classified) reads
    constructor
    · intro fit
      obtain ⟨m, holds, allowed, accepted⟩ := yesPub fit
      have rational : toRational (stored m) = toRational (stored n) := (valueEq (stored m)).symm.trans holds.1
      exact ⟨m, stored m, rfl, rational, holds.2, allowed, yes m accepted⟩
    · intro outside
      obtain ⟨d, report, rejected⟩ := noPub outside
      exact ⟨d, report, no d rejected⟩

private theorem fullRun {ret : Prop}
    {p : Program} {i : Inputs p} {op : Str} {a b : Number} {compute : SlotCalculation}
    {out : StackDelivery.Returned}
    (read : CalculationReads compute p op a b) (full : AggregateSum.Full compute p i op a b out) :
    FullRun ret compute p i op a b out :=
  deliversRun p i op a b compute read full (fun _ eq => run_of_eq eq) (fun _ eq => run_of_eq eq)

private theorem bothRun {ret : Prop}
    {p : Program} {i : Inputs p} {op : Str} {a b : Number} {compute : SlotCalculation}
    (read : CalculationReads compute p op a b) (both : AggregateSum.Both compute p i op a b) :
    BothRun ret compute p i op a b :=
  deliversRun p i op a b compute read both
    (fun _ eq => ⟨run_of_eq eq.1, run_of_eq eq.2⟩)
    (fun _ eq => ⟨run_of_eq eq.1, run_of_eq eq.2⟩)

private theorem inputReads {n : Number} :
    IsNarrow n ∨ WideCopyValue ∧ WideReads → IsNarrow n ∨ WideReads :=
  Or.imp_right And.right

theorem observedFor (borrowed : BorrowedNone) (cloned : ClonedNone)
    (rangeClone : CallInstructions.RangeCloned) (asRef : CallInstructions.AsRefNone)
    {kind : NumericAggregate} {compute : SlotCalculation}
    (dispatch : Dispatch kind compute) : Observed kind compute := by
  intro take c p i ctx e l r a b polls x y z compiled shape lhs rhs first second third reads
  have valid hx hy hz limits configured paid := reads hx hy hz limits configured paid
  obtain ⟨limits, config, run⟩ := AggregateSum.numeric_pair_observed borrowed cloned rangeClone asRef
    c.library take dispatch c.dispatch c.fold p i ctx e l r a b polls x y z compiled shape lhs rhs first second third
    (fun hx hy hz limits configured paid =>
      ⟨inputReads (valid hx hy hz limits configured paid).1, inputReads (valid hx hy hz limits configured paid).2.1⟩)
  exact ⟨limits, config, run.map (fun entered ⟨hx, hy, hz, full⟩ => ⟨hx, hy, hz, fullRun (valid hx hy hz limits config entered.2.2.2).2.2 full⟩)⟩

theorem contextFor (borrowed : BorrowedNone) (cloned : ClonedNone)
    (rangeClone : CallInstructions.RangeCloned) (asRef : CallInstructions.AsRefNone)
    {kind : NumericAggregate} {compute : SlotCalculation}
    (dispatch : Dispatch kind compute) : ContextResult kind compute := by
  intro take c p i ctx reply e l r a b compiled shape lhs rhs poll reads
  obtain ⟨limits, config, run⟩ := AggregateSum.numeric_pair_context borrowed cloned rangeClone asRef
    c.library take dispatch c.dispatch c.fold p i ctx e l r a b reply compiled shape lhs rhs poll
    (fun h limits configured paid =>
      ⟨inputReads (reads h limits configured paid).1, inputReads (reads h limits configured paid).2.1⟩)
  exact ⟨limits, config, run.map (fun entered ⟨h, full⟩ => ⟨h, fullRun (reads h limits config entered.2.2.2).2.2 full⟩)⟩

theorem basicFor (borrowed : BorrowedNone) (cloned : ClonedNone)
    (rangeClone : CallInstructions.RangeCloned) (asRef : CallInstructions.AsRefNone)
    {kind : NumericAggregate} {compute : SlotCalculation}
    (dispatch : Dispatch kind compute) : Basic kind compute := by
  intro take c unset view heap p i e l r a b compiled shape lhs rhs reads
  obtain ⟨ctx, limits, made, config, projects, run⟩ := AggregateSum.numeric_pair_basic borrowed cloned rangeClone asRef
    c.library take dispatch c.dispatch c.fold
    p i e l r a b compiled shape lhs rhs
    (fun limits configured paid =>
      ⟨inputReads (reads limits configured paid).1, inputReads (reads limits configured paid).2.1⟩) unset view heap
  exact ⟨ctx, limits, made, config, projects, run.map (fun entered => bothRun (reads limits config entered.2.2.2).2.2)⟩

private theorem sumReads (p : Program) (op : Str) (a b : Number)
    (content : EmptyKernelContent (SumDispatch.kernel (pair a b) .Exact (scaleOf p.environment)))
    (reads : KernelPublicationReads (SumDispatch.kernel (pair a b) .Exact (scaleOf p.environment))) :
    CalculationReads SumDispatch.sum p op a b := by
  intro handle next good
  unfold SumDispatch.sum at good
  obtain ⟨result, run, good⟩ := NumberStorageProof.bind_returned good
  cases result with
  | Err e =>
    cases e
    simp only [SumBoundary.publishSum] at good
    obtain ⟨_, _, wrong⟩ := NumberStorageProof.bind_returned good
    cases Result.ok_injective wrong
  | Ok d =>
    simp only [SumBoundary.publishSum] at good
    obtain ⟨⟨r, slots⟩, storedRun, mapped⟩ := NumberStorageProof.bind_returned good
    cases r with
    | Err err => cases Result.ok_injective mapped
    | Ok n =>
      have option : BoundaryCallerPremises.OkOrElsePremise @feelite.core.option.Option.ok_or_else :=
        (content d run).1.2
      unfold feelite.eval.numeric.store_exact at storedRun
      change Std.bind (SumBoundary.storageChoice d) _ = _ at storedRun
      obtain ⟨choice, selected, finish⟩ := NumberStorageProof.bind_returned storedRun
      erw [option] at finish
      cases choice with
      | none =>
        simp only [BoundaryCallerPremises.okOrElseModel,
          feelite.eval.numeric.store_exact.closure.Insts.CoreOpsFunctionFnOnceTupleEvaluationFailure.call_once,
          Std.uncurry_apply_pair, Std.bind_assoc, Std.bind_ok, core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from, bind_tc_eq] at finish
        obtain ⟨_, _, wrong⟩ := NumberStorageProof.bind_returned finish
        cases Result.ok_injective wrong
      | some storage =>
        cases storage with
        | Narrow narrow =>
          simp only [BoundaryCallerPremises.okOrElseModel, Std.bind_ok, Std.uncurry_apply_pair,
            core.result.Result.Insts.CoreOpsTry.branch, feelite.number.NumberStorage.place] at finish
          cases Result.ok_injective finish
          cases Result.ok_injective mapped
        | Wide w =>
          exact reads d w run selected

private theorem withKernel {kernel : Result (core.result.Result ExactDecimal FixedExactError)}
    {result : Result α} {post : α → Prop} {first second : Prop} (run : Run (first ∧ second) result post) :
    Run (first ∧ second ∧ KernelReturnsAt emptyWideSlots kernel) result post :=
  ⟨run.1, fun returns => run.2 ⟨returns.1, returns.2.1⟩⟩

private theorem mapDelivery
    {compute : SlotCalculation} {p : Program} {i : Inputs p} {op : Str} {a b : Number}
    {accept accept' : Number → Prop} {reject reject' : feelite.diagnostic.Diagnostic → Prop}
    (delivery : Delivers compute p i op a b accept reject)
    (accepted : ∀ n, accept n → accept' n) (rejected : ∀ d, reject d → reject' d) :
    Delivers compute p i op a b accept' reject' := by
  constructor
  · intro code msg next bad
    obtain ⟨d, fields, message, no⟩ := delivery.1 code msg next bad
    exact ⟨d, fields, message, rejected d no⟩
  · intro n next good classified
    obtain ⟨yes, no⟩ := delivery.2 n next good classified
    constructor
    · intro fit
      obtain ⟨m, v, storedEq, valueEq, allowed, domain, result⟩ := yes fit
      exact ⟨m, v, storedEq, valueEq, allowed, domain, accepted m result⟩
    · intro outside
      obtain ⟨d, fields, result⟩ := no outside
      exact ⟨d, fields, rejected d result⟩

private theorem sumFull {kernel : Result (core.result.Result ExactDecimal FixedExactError)}
    {p : Program} {i : Inputs p} {op : Str} {a b : Number} {out : StackDelivery.Returned}
    (full : FullRun (ConstantReturns p 0 ∧ ConstantReturns p 1) SumDispatch.sum p i op a b out) :
    FullRun (ConstantReturns p 0 ∧ ConstantReturns p 1 ∧ KernelReturnsAt emptyWideSlots kernel)
      SumDispatch.sum p i op a b out :=
  mapDelivery full (fun _ run => withKernel run) (fun _ run => withKernel run)

private theorem sumBoth {kernel : Result (core.result.Result ExactDecimal FixedExactError)}
    {p : Program} {i : Inputs p} {op : Str} {a b : Number}
    (both : BothRun (ConstantReturns p 0 ∧ ConstantReturns p 1) SumDispatch.sum p i op a b) :
    BothRun (ConstantReturns p 0 ∧ ConstantReturns p 1 ∧ KernelReturnsAt emptyWideSlots kernel)
      SumDispatch.sum p i op a b :=
  mapDelivery both (fun _ run => ⟨withKernel run.1, withKernel run.2⟩)
    (fun _ run => ⟨withKernel run.1, withKernel run.2⟩)

private theorem sumInputReads {a b : Number}
    (inputs : IsNarrow a ∧ IsNarrow b ∨ WideCopyValue ∧ WideReads) :
    (IsNarrow a ∨ WideCopyValue ∧ WideReads) ∧ (IsNarrow b ∨ WideCopyValue ∧ WideReads) :=
  inputs.elim (fun narrow => ⟨Or.inl narrow.1, Or.inl narrow.2⟩)
    (fun wide => ⟨Or.inr wide, Or.inr wide⟩)

theorem observed :
    BorrowedNone → ClonedNone → CallInstructions.RangeCloned → CallInstructions.AsRefNone → ObservedRun := by
  intro borrowed cloned rangeClone asRef take c p i ctx e l r a b polls x y z compiled shape lhs rhs first second third
    kernel inputs
  obtain ⟨limits, config, run⟩ := observedFor borrowed cloned rangeClone asRef SumDispatch.dispatch take c p i ctx e l r a b
    polls x y z compiled shape lhs rhs first second third (fun hx hy hz limits configured paid => by
      obtain ⟨reads, content, read⟩ := inputs hx hy hz limits configured paid
      obtain ⟨ha, hb⟩ := sumInputReads reads
      exact ⟨ha, hb, sumReads p _ a b content read⟩)
  exact ⟨limits, config, run.map (fun _ ⟨hx, hy, hz, full⟩ => ⟨hx, hy, hz, sumFull full⟩)⟩

theorem context :
    BorrowedNone → ClonedNone → CallInstructions.RangeCloned → CallInstructions.AsRefNone → ContextResultRun := by
  intro borrowed cloned rangeClone asRef take c p i ctx reply e l r a b compiled shape lhs rhs poll kernel inputs
  obtain ⟨limits, config, run⟩ := contextFor borrowed cloned rangeClone asRef SumDispatch.dispatch take c p i ctx reply
    e l r a b compiled shape lhs rhs poll (fun h limits configured paid => by
      obtain ⟨reads, content, read⟩ := inputs h limits configured paid
      obtain ⟨ha, hb⟩ := sumInputReads reads
      exact ⟨ha, hb, sumReads p _ a b content read⟩)
  exact ⟨limits, config, run.map (fun _ ⟨h, full⟩ => ⟨h, sumFull full⟩)⟩

theorem basic :
    BorrowedNone → ClonedNone → CallInstructions.RangeCloned → CallInstructions.AsRefNone → BasicRun := by
  intro borrowed cloned rangeClone asRef take c unset view heap p i e l r a b compiled shape lhs rhs kernel inputs
  obtain ⟨ctx, limits, made, config, projects, run⟩ := basicFor borrowed cloned rangeClone asRef SumDispatch.dispatch take c unset view heap
    p i e l r a b compiled shape lhs rhs (fun limits configured paid => by
      obtain ⟨reads, content, publication⟩ := inputs limits configured paid
      obtain ⟨ha, hb⟩ := sumInputReads reads
      exact ⟨ha, hb, sumReads p _ a b content publication⟩)
  exact ⟨ctx, limits, made, config, projects, run.map (fun _ => sumBoth)⟩

end
end Feelite.ProgramSum

#print axioms Feelite.SumCost.charge
#print axioms Feelite.ProgramSum.observed
#print axioms Feelite.ProgramSum.context
#print axioms Feelite.ProgramSum.basic
