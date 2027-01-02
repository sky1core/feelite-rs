import ProgramSum
import AggregatePublication
import AggregateFields
import AggregatePairProgram
import Batteries.Tactic.OpenPrivate

namespace Feelite.SumResult

noncomputable section

open CallLowering (BorrowedNone ClonedNone)

open Aeneas Aeneas.Std BoundarySpec RestatementView
open AggregateRestatement (toRational)
open DecimalStorage (Fits)
open PowerBudgetExtract (Polls)
open OutcomeCall.syntax.ast (Expr)
open OutcomeCall.syntax.names (NumericAggregate)
open ProgramExtract.program (Program)
open ProgramExtract.evaluation_context (EvaluationContext CancellationSignal)
open ProgramProof (ProgramTake ConstantReturns emptyWideSlots Inputs scaleOf Unset Viewed DefaultStorage)
open CallLowering (binaryArgs builtinName)
open LinearAggregateExtract.eval.linear (LinearProgram)
open OperandCall.value (Value)
open SumCost (builtin pair)
open feelite.number (WideSlots)
open AggregatePairProgram (Kernel Publishes)
open AggregateSum (Guarded WithSteps)
open AggregateRun (RefusesTwo TwoSteps)
open ProgramProof (limitsOf start Projects)
open ProgramExtract.environment (EvaluationLimits)

def PairObserved (kind : NumericAggregate) (combine : ℚ → ℚ → ℚ) (kernel : Kernel) : Prop :=
  ProgramTake → ∀ (p : Program) (i : Inputs p) (ctx : EvaluationContext)
    (e l r : Expr) (a b : Number) (polls : Polls) (x y z : Bool),
    LinearProgram.lower ⟨e, alloc.vec.Vec.new _⟩ = .ok p.program →
    e.kind = .Builtin (builtin kind) (binaryArgs l r) →
    l.kind = .Number a → r.kind = .Number b →
    Fits 38 (toRational (stored a)) → Fits 38 (toRational (stored b)) →
    polls 0#u32 ctx = .ok x → (x = false → polls 1#u32 ctx = .ok y) →
    (x = false → y = false → polls 2#u32 ctx = .ok z) →
    (x = false → y = false → z = false → WithSteps p TwoSteps (
      (IsNarrow a ∨ WideCopyValue ∧ WideReads) ∧ (IsNarrow b ∨ WideCopyValue ∧ WideReads) ∧
      ProgramSum.EmptyKernelContent (kernel p a b) ∧ ProgramSum.KernelPublicationReads (kernel p a b))) →
    let out := Program.evaluate_with_context.observed polls p none ctx
    ∃ limits, limitsOf p.environment = .ok limits ∧
      Guarded (RefusesTwo polls (start i ctx limits) limits.steps e l r (builtin kind) a b)
        (AggregateRun.EntersTwo polls (start i ctx limits) limits.steps)
        i.source.source_id out (x = false ∧ y = false ∧ z = false ∧
      Run (ConstantReturns p 0 ∧ ConstantReturns p 1 ∧
        ProgramSum.KernelReturnsAt emptyWideSlots (kernel p a b)) out (fun reply =>
        Publishes combine p i (builtinName (builtin kind)) a b
          (fun n => reply = .Ok (.Value (.Number n)))
          (fun d => reply = .Ok (.NullWithError d))))

def PairContextResult (kind : NumericAggregate) (combine : ℚ → ℚ → ℚ) (kernel : Kernel) : Prop :=
  ProgramTake → ∀ (p : Program) (i : Inputs p) (ctx : EvaluationContext) (reply : Bool)
    (e l r : Expr) (a b : Number),
    LinearProgram.lower ⟨e, alloc.vec.Vec.new _⟩ = .ok p.program →
    e.kind = .Builtin (builtin kind) (binaryArgs l r) →
    l.kind = .Number a → r.kind = .Number b →
    Fits 38 (toRational (stored a)) → Fits 38 (toRational (stored b)) →
    EvaluationContext.is_cancelled ctx = .ok reply →
    (reply = false → WithSteps p TwoSteps (
      (IsNarrow a ∨ WideCopyValue ∧ WideReads) ∧ (IsNarrow b ∨ WideCopyValue ∧ WideReads) ∧
      ProgramSum.EmptyKernelContent (kernel p a b) ∧ ProgramSum.KernelPublicationReads (kernel p a b))) →
    let out := Program.evaluate_with_context p none ctx
    ∃ limits, limitsOf p.environment = .ok limits ∧
      Guarded (RefusesTwo Polls.fixed (start i ctx limits) limits.steps e l r (builtin kind) a b)
        (AggregateRun.EntersTwo Polls.fixed (start i ctx limits) limits.steps)
        i.source.source_id out (reply = false ∧
      Run (ConstantReturns p 0 ∧ ConstantReturns p 1 ∧
        ProgramSum.KernelReturnsAt emptyWideSlots (kernel p a b)) out (fun r =>
        Publishes combine p i (builtinName (builtin kind)) a b
          (fun n => r = .Ok (.Value (.Number n)))
          (fun d => r = .Ok (.NullWithError d))))

def PairBasic (kind : NumericAggregate) (combine : ℚ → ℚ → ℚ) (kernel : Kernel) : Prop :=
  ProgramTake → Unset → Viewed (none : Option CancellationSignal) → (∃ a, DefaultStorage = .ok a) →
  ∀ (p : Program) (i : Inputs p) (e l r : Expr) (a b : Number),
    LinearProgram.lower ⟨e, alloc.vec.Vec.new _⟩ = .ok p.program →
    e.kind = .Builtin (builtin kind) (binaryArgs l r) →
    l.kind = .Number a → r.kind = .Number b →
    Fits 38 (toRational (stored a)) → Fits 38 (toRational (stored b)) →
    WithSteps p TwoSteps ((IsNarrow a ∨ WideCopyValue ∧ WideReads) ∧
      (IsNarrow b ∨ WideCopyValue ∧ WideReads) ∧
      ProgramSum.EmptyKernelContent (kernel p a b) ∧ ProgramSum.KernelPublicationReads (kernel p a b)) →
    let returns := ConstantReturns p 0 ∧ ConstantReturns p 1 ∧
        ProgramSum.KernelReturnsAt emptyWideSlots (kernel p a b)
    ∃ ctx limits, EvaluationContext.new = .ok ctx ∧ limitsOf p.environment = .ok limits ∧
      Projects (Program.evaluate p) (Program.evaluate_value p) ∧
      Guarded (RefusesTwo Polls.fixed (start i ctx limits) limits.steps e l r (builtin kind) a b)
        (AggregateRun.EntersTwo Polls.fixed (start i ctx limits) limits.steps)
        i.source.source_id (Program.evaluate p)
        (Publishes combine p i (builtinName (builtin kind)) a b
      (fun n => Run returns (Program.evaluate p) (· = .Ok (.Value (.Number n))) ∧
        Run returns (Program.evaluate_value p) (· = .Ok (.Number n)))
      (fun d => Run returns (Program.evaluate p) (· = .Ok (.NullWithError d)) ∧
        Run returns (Program.evaluate_value p) (· = .Err (.Diagnostic d))))

def Checks.observed : Prop :=
  ProgramSum.Contracts → SumBoundary.Contracts →
  PairObserved .Sum (· + ·) AggregatePairProgram.sumKernel

def Checks.observedFromWords : Prop :=
  ProgramSum.Contracts →
  SumBoundary.FromWords (PairObserved .Sum (· + ·) AggregatePairProgram.sumKernel)

def Checks.context : Prop :=
  ProgramSum.Contracts → SumBoundary.Contracts →
  PairContextResult .Sum (· + ·) AggregatePairProgram.sumKernel

def Checks.contextFromWords : Prop :=
  ProgramSum.Contracts →
  SumBoundary.FromWords (PairContextResult .Sum (· + ·) AggregatePairProgram.sumKernel)

def Checks.basic : Prop :=
  ProgramSum.Contracts → SumBoundary.Contracts →
  PairBasic .Sum (· + ·) AggregatePairProgram.sumKernel

def Checks.basicFromWords : Prop :=
  ProgramSum.Contracts →
  SumBoundary.FromWords (PairBasic .Sum (· + ·) AggregatePairProgram.sumKernel)


open AggregateRestatement (StoredAs)

def Pair (compute : ProgramSum.SlotCalculation)
    (combine : ℚ → ℚ → ℚ) (kernel : AggregatePairProgram.Kernel) : Prop :=
  ∀ (slots : WideSlots) (p : Program) (op : Str) (a b : Number),
    ValidSlots slots → Fits 38 (toRational (stored a)) → Fits 38 (toRational (stored b)) →
    (WideReads ∨ IsNarrow a ∧ IsNarrow b) → ProgramSum.KernelContent (kernel p a b) →
    Run (∀ d, kernel p a b = .ok (.Ok d) →
        SelectsNarrow (toFixed d) ∨ SumBoundary.StorageReturnsAt slots d)
      (compute slots (SumCost.pair a b) (scaleOf p.environment) p.program.origin.span op)
      (fun (out, next) => ValidSlots next ∧ ∃ n,
        out = .Ok (.Number n) ∧
        StoredAs n (combine (toRational (stored a)) (toRational (stored b)))
          (fun v => DivisionNormalizeCanonical.Canonical (SumLink.decimal v)))

def Checks.pair : Prop :=
  SumBoundary.Contracts → PowerDiagnostics.Text →
    Pair SumDispatch.sum (· + ·) AggregatePairProgram.sumKernel

def Checks.pairFromWords : Prop :=
  SumBoundary.FromWords (PowerDiagnostics.Text →
    Pair SumDispatch.sum (· + ·) AggregatePairProgram.sumKernel)

end
end Feelite.SumResult

namespace Feelite.SumResult

open Aeneas Aeneas.Std BoundarySpec RestatementView
open AggregateRestatement (toRational)
open DecimalStorage (Fits)
open BandSplitExtract.eval.builtin_aggregate (SumPurpose)
open OperandCall.value (Value)
open feelite.number (WideSlots)
open feelite.feelite_decnum (DecimalScale)
open feelite.feelite_decnum.fixed_exact.normalized (ExactDecimal FixedExactError)
open ProgramProof (scaleOf)
open SumBoundary (StoredView)

private def ExactSumKernel : Prop :=
  SumBoundary.Contracts →
  ∀ (xs : Slice Value) (ns : List Number) (scale : DecimalScale),
    SumReader.Numbers xs ns → ns.length ≤ 2 ^ 20 →
    (∀ n ∈ ns, Fits 76 (toRational (stored n))) →
    (WideReads ∨ ∀ n ∈ ns, IsNarrow n) →
    ∃ r, SumDispatch.kernel xs .Exact scale = .ok r ∧
      StoredView (ns.map (toRational ∘ stored)).sum r

private theorem boundaryValue (n : Number) : BoundarySpec.value (stored n) = toRational (stored n) := by
  unfold BoundarySpec.value toRational
  rw [BoundaryCommon.valueOf_eq]
  unfold RestatementView.value RestatementView.coefficientValue PublicClassificationSpec.coefficientValue
  cases (stored n).1.negative <;> simp

private theorem publicationContent {d : ExactDecimal}
    (fit : Fits 76 (RestatementView.value (toFixed d)))
    (contracts : SumBoundary.StorageContractsFor d)
    (onWide : ∀ w, SumBoundary.storageChoice d = .ok (some (.Wide w)) → StoreValue) :
    ¬ SelectsNarrow (toFixed d) → StoreValue := by
  intro notNarrow
  let f := toFixed d
  have rationalEq : DecimalStoredNumber.rational f = RestatementView.value f := by
    unfold DecimalStoredNumber.rational RestatementView.value
      RestatementView.coefficientValue PublicClassificationSpec.coefficientValue
    cases f.negative <;> simp
  have rationalFit : Fits 76 (DecimalStoredNumber.rational f) := rationalEq.symm ▸ fit
  have lib : PublicClassificationPremises.StorageContracts PublicClassificationPremises.Contracts
      (Fits 76 (DecimalStoredNumber.rational f)) := by
    rw [rationalEq]
    exact ⟨contracts.1.classification.contracts, contracts.1.exponent,
      contracts.1.branch, contracts.1.fromResidual⟩
  obtain ⟨classification, _, _, selected, _⟩ := DecimalStoredNumber.storage_selected f lib
  obtain ⟨choice, returned, _, selection⟩ := selected rationalFit
  cases choice with
  | Narrow n =>
    obtain ⟨_, selectedRun, _, _, width⟩ := NumberStorageProof.selected (contracts.1.exponent fit) f classification
    exact (notNarrow (width.mpr ⟨n, Result.ok_injective (selectedRun.symm.trans selection)⟩)).elim
  | Wide w =>
    exact onWide w ((DecimalStoredNumber.stored_exact_eq d contracts.1.classification.contracts).trans returned)

private theorem pair_of_kernel (kernel : ExactSumKernel) : Checks.pair := by
  intro lib text slots p op a b valid ha hb reads content
  obtain ⟨numbers, bounded⟩ := SumCost.numbers a b (by rwa [boundaryValue]) (by rwa [boundaryValue])
  have inputs : WideReads ∨ ∀ n ∈ [a, b], IsNarrow n := by
    rcases reads with wide | narrow
    · exact Or.inl wide
    · exact Or.inr (by simpa using narrow)
  obtain ⟨result, run, observed⟩ := kernel lib (SumCost.pair a b) [a, b] (scaleOf p.environment)
    numbers (by change (2 : Nat) ≤ 2 ^ 20; decide) (by simpa only [boundaryValue] using bounded) inputs
  have fits := DecimalStorage.add ha hb
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Function.comp_apply, add_zero] at observed
  cases result with
  | Err e =>
    cases e
    exact (observed (DecimalSum.machine_fits fits)).elim
  | Ok d =>
    have spec := content d run
    have fitValue : Fits 76 (RestatementView.value (toFixed d)) := by
      have eq : DivisionSpec.exactValue (SumLink.decimal (toFixed d)) =
          toRational (stored a) + toRational (stored b) := observed.1
      rw [← SumLink.decimal_value, eq]
      exact fits
    have exactStore : NumberStorageSpec.ExactStoreContracts PublicClassificationPremises.Contracts :=
      ⟨fun _ => ⟨lib.digits.classification.contracts, fun _ => lib.digits.exponent trivial,
        lib.digits.branch, lib.digits.fromResidual⟩, spec.1.2⟩
    obtain ⟨_, published⟩ := AggregatePublication.stored exactStore slots p.program.origin.span op _
      (.Ok d) observed
    have output := (published fits valid (fun d' eq => by
      cases eq
      exact publicationContent fitValue spec.1 spec.2)).2
    change Run _ (SumDispatch.sum slots (SumCost.pair a b) (scaleOf p.environment)
      p.program.origin.span op) _
    simp only [SumDispatch.sum, run, Std.bind_ok]
    exact ⟨fun reply returned => by
      obtain ⟨validNext, n, out, q, classified, canonical⟩ := output.1 reply returned
      exact ⟨validNext, n, out, stored n, rfl, q, classified, canonical⟩,
      fun returns => output.2 (fun d' eq => by
        cases eq
        exact returns d run)⟩

private theorem pairFromWords_of_kernel (kernel : ExactSumKernel) : Checks.pairFromWords :=
  SumBoundary.viaWords (pair_of_kernel kernel)

end Feelite.SumResult

namespace Feelite.SumResult

open Aeneas Aeneas.Std BoundarySpec RestatementView
open AggregateRestatement (toRational)
open DecimalStorage (Fits)
open PowerBudgetExtract (Polls)
open OutcomeCall.«syntax».ast (Expr)
open ProgramExtract.program (Program)
open ProgramExtract.evaluation_context (EvaluationContext)
open ProgramProof (ProgramTake ConstantReturns emptyWideSlots Inputs scaleOf OutsideRange)
open CallLowering (binaryArgs builtinName BorrowedNone ClonedNone)
open LinearAggregateExtract.eval.linear (LinearProgram)
open OperandCall.value (Value)
open SumCost (builtin pair)
open feelite.number (WideSlots)
open AggregatePairProgram (Publishes)

private abbrev sumName : Str := builtinName (builtin .Sum)
local notation "sumKernel" => AggregatePairProgram.sumKernel

noncomputable def calculate (p : Program) (a b : Number) :=
  SumDispatch.sum emptyWideSlots (pair a b) (scaleOf p.environment) p.program.origin.span sumName

private def returns (p : Program) (a b : Number) : Prop :=
  ConstantReturns p 0 ∧ ConstantReturns p 1 ∧ ProgramSum.KernelReturnsAt emptyWideSlots (sumKernel p a b)

private def EmptySumRun : Prop :=
  SumBoundary.Contracts → PowerDiagnostics.Text →
  ∀ (p : Program) (a b : Number),
    Fits 38 (toRational (stored a)) → Fits 38 (toRational (stored b)) →
    (WideReads ∨ IsNarrow a ∧ IsNarrow b) → ProgramSum.EmptyKernelContent (sumKernel p a b) →
    Run (ProgramSum.KernelReturnsAt emptyWideSlots (sumKernel p a b)) (calculate p a b)
      (fun result => ∃ n, result.1 = .Ok (.Number n) ∧
        toRational (stored n) = toRational (stored a) + toRational (stored b) ∧ Classified (stored n))

private def PublicationWitness : Prop :=
  SumBoundary.Contracts →
  ∀ (p : Program) (i : Inputs p) (a b : Number),
    Fits 38 (toRational (stored a)) → Fits 38 (toRational (stored b)) →
    (WideReads ∨ IsNarrow a ∧ IsNarrow b) →
    Publishes (· + ·) p i sumName a b (fun _ => True) (fun _ => True)

open AggregateSum (Guarded WithSteps)
open AggregateRun (RefusesTwo TwoSteps)
open ProgramProof (limitsOf start Projects)
open ProgramExtract.environment (EvaluationLimits)

private def ObservedStrict : Prop :=
  BorrowedNone → ClonedNone → CallInstructions.RangeCloned → CallInstructions.AsRefNone →
  ProgramTake → ProgramSum.Contracts →
  ∀ (p : Program) (_i : Inputs p) (ctx : EvaluationContext) (e l r : Expr) (a b : Number) (polls : Polls)
    (limits : EvaluationLimits),
    limitsOf p.environment = .ok limits → TwoSteps limits.steps →
    LinearProgram.lower ⟨e, alloc.vec.Vec.new _⟩ = .ok p.program →
    e.kind = .Builtin (builtin .Sum) (binaryArgs l r) → l.kind = .Number a → r.kind = .Number b →
    polls 0#u32 ctx = .ok false → polls 1#u32 ctx = .ok false → polls 2#u32 ctx = .ok false →
    (IsNarrow a ∧ IsNarrow b ∨ WideReads) →
    (∃ reply, Program.evaluate_with_context.observed polls p none ctx = .ok reply) →
    ∃ result, calculate p a b = .ok result

private theorem publicationWitness_of_kernel (kernel : ExactSumKernel) : PublicationWitness := by
  intro lib p i a b ha hb reads
  obtain ⟨numbers, bounded⟩ := SumCost.numbers a b (by rwa [boundaryValue]) (by rwa [boundaryValue])
  have inputs : WideReads ∨ ∀ n ∈ [a, b], IsNarrow n := by
    rcases reads with wide | narrow
    · exact Or.inl wide
    · exact Or.inr (by simpa using narrow)
  obtain ⟨result, _, observed⟩ := kernel lib (pair a b) [a, b] (scaleOf p.environment)
    numbers (by change (2 : Nat) ≤ 2 ^ 20; decide) (by simpa only [boundaryValue] using bounded) inputs
  have fit76 := DecimalStorage.add ha hb
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Function.comp_apply, add_zero] at observed
  cases result with
  | Err e =>
    cases e
    exact (observed (DecimalSum.machine_fits fit76)).elim
  | Ok d =>
    let f := toFixed d
    have valueEq : RestatementView.value f = toRational (stored a) + toRational (stored b) :=
      (SumLink.decimal_value f).symm.trans observed.1
    obtain ⟨classification, classified, _⟩ :=
      classifyNumber_holds lib.digits.classification.contracts f.coefficient f.exponent
    let n := encode (f, classification)
    have fields : stored n = (f, classification) :=
      NumberStorageProof.encoded_fields (lib.digits.exponent trivial) f classification
    have held : Holds (stored n) (toRational (stored a) + toRational (stored b)) := by
      refine ⟨(boundaryValue n).trans ?_, ?_⟩
      · simpa only [toRational, fields] using valueEq
      · simpa only [Classified, fields] using classified
    constructor
    · intro fits
      exact ⟨n, held, (ExactStack.classifies held).mpr fits, trivial⟩
    · intro outside
      have domain := ExactStack.allowed held
      cases tag : (stored n).2 with
      | Ok u =>
        cases u
        exact (outside ((ExactStack.classifies held).mp tag)).elim
      | Err why =>
        let d : feelite.diagnostic.Diagnostic :=
          ⟨p.program.origin.span, .Borrowed (toStr "NUMBER_OVERFLOW"),
            sumName, ExactStack.reason why, i.source.source_id, toStr "DMN-1.6/numeric-semantics"⟩
        exact ⟨d, ⟨why, (by simpa only [tag] using domain), (ProgramProof.Reports.of_borrowed rfl).range rfl⟩, trivial⟩

private theorem transferPublication {p : Program} {i : Inputs p} {a b : Number}
    {accept : Number → Prop} {reject : feelite.diagnostic.Diagnostic → Prop}
    (computed : Run (ProgramSum.KernelReturnsAt emptyWideSlots (sumKernel p a b)) (calculate p a b)
      (fun result => ∃ n, result.1 = .Ok (.Number n) ∧
        toRational (stored n) = toRational (stored a) + toRational (stored b) ∧ Classified (stored n)))
    (delivery : ProgramSum.Delivers SumDispatch.sum p i sumName a b accept reject)
    (witness : Publishes (· + ·) p i sumName a b (fun _ => True) (fun _ => True))
    (missing : (¬ ∃ result, calculate p a b = .ok result) →
      ((∀ n, accept n) ∧ (∀ d, reject d))) :
    Publishes (· + ·) p i sumName a b accept reject := by
  classical
  by_cases returned : ∃ result, calculate p a b = .ok result
  · obtain ⟨⟨result, next⟩, run⟩ := returned
    obtain ⟨n, rfl, eq, classified⟩ := computed.1 _ run
    have published := delivery.2 n next run classified
    rw [eq] at published
    constructor
    · intro fits
      obtain ⟨chosen, value, storedEq, valueEq, domain, allowed, accepted⟩ := published.1 fits
      subst value
      exact ⟨chosen, ⟨(boundaryValue chosen).trans valueEq, domain⟩, allowed, accepted⟩
    · exact published.2
  · obtain ⟨yes, no⟩ := missing returned
    constructor
    · intro fits
      obtain ⟨n, holds, allowed, _⟩ := witness.1 fits
      exact ⟨n, holds, allowed, yes n⟩
    · intro outside
      obtain ⟨d, diagnostic, _⟩ := witness.2 outside
      exact ⟨d, diagnostic, no d⟩

private theorem runPublication {α : Type} {ret : Prop} {output : Result α}
    {p : Program} {i : Inputs p} {a b : Number}
    {accept : Number → α → Prop} {reject : feelite.diagnostic.Diagnostic → α → Prop}
    (published : Publishes (· + ·) p i sumName a b
      (fun n => Run ret output (accept n)) (fun d => Run ret output (reject d))) :
    Run ret output (fun reply =>
      Publishes (· + ·) p i sumName a b (fun n => accept n reply) (fun d => reject d reply)) := by
  constructor
  · intro reply call
    constructor
    · intro fits
      obtain ⟨n, holds, allowed, run⟩ := published.1 fits
      exact ⟨n, holds, allowed, run.1 reply call⟩
    · intro outside
      obtain ⟨d, report, run⟩ := published.2 outside
      exact ⟨d, report, run.1 reply call⟩
  · intro ready
    by_cases fits : Fits 38 (toRational (stored a) + toRational (stored b))
    · obtain ⟨_, _, _, run⟩ := published.1 fits
      exact run.2 ready
    · obtain ⟨_, _, run⟩ := published.2 fits
      exact run.2 ready

private theorem noReturn {α : Type} {post : α → Prop} {run : Result α}
    {p : Program} {a b : Number}
    (absent : ¬ ∃ result, calculate p a b = .ok result)
    (prevents : returns p a b → ∃ result, calculate p a b = .ok result)
    (strict : (∃ reply, run = .ok reply) → ∃ result, calculate p a b = .ok result) :
    Run (returns p a b) run post :=
  ⟨fun reply call => (absent (strict ⟨reply, call⟩)).elim, fun ready => (absent (prevents ready)).elim⟩

private theorem inputReads {a b : Number}
    (aReads : IsNarrow a ∨ WideCopyValue ∧ WideReads)
    (bReads : IsNarrow b ∨ WideCopyValue ∧ WideReads) :
    (IsNarrow a ∧ IsNarrow b ∨ WideCopyValue ∧ WideReads) ∧
    (WideReads ∨ IsNarrow a ∧ IsNarrow b) := by
  rcases aReads with na | wide
  · rcases bReads with nb | wide
    · exact ⟨Or.inl ⟨na, nb⟩, Or.inr ⟨na, nb⟩⟩
    · exact ⟨Or.inr wide, Or.inl wide.2⟩
  · exact ⟨Or.inr wide, Or.inl wide.2⟩

open private cancelled_two from AggregateSum

private theorem pairChecked (borrowed : BorrowedNone) (cloned : ClonedNone)
    (kind : OutcomeCall.syntax.names.NumericAggregate) (take : ProgramTake) (p : Program) (i : Inputs p) (ctx : EvaluationContext)
    (e l r : Expr) (a b : Number) (polls : Polls) (x y z : Bool) (limits : EvaluationLimits)
    (config : limitsOf p.environment = .ok limits)
    (lib : ProgramSum.Contracts)
    (compiled : LinearProgram.lower ⟨e, alloc.vec.Vec.new _⟩ = .ok p.program)
    (shape : e.kind = .Builtin (builtin kind) (binaryArgs l r))
    (lhs : l.kind = .Number a) (rhs : r.kind = .Number b)
    (first : polls 0#u32 ctx = .ok x) (second : x = false → polls 1#u32 ctx = .ok y)
    (third : x = false → y = false → polls 2#u32 ctx = .ok z) {post : Prop}
    (deliver : x = false → y = false → z = false → TwoSteps limits.steps → post) :
    Guarded (RefusesTwo polls (start i ctx limits) limits.steps e l r (builtin kind) a b)
        (AggregateRun.EntersTwo polls (start i ctx limits) limits.steps)
      i.source.source_id (Program.evaluate_with_context.observed polls p none ctx) post := by
  rcases AggregateRun.observe_two_guards lib.text polls (start i ctx limits) limits.steps
    e l r (builtin kind) a b x y z first second third with cancelled | ⟨d, refused⟩ | ⟨hx, hy, hz, paid⟩
  · exact .inl ⟨cancelled, cancelled_two borrowed cloned lib.library take p i ctx limits config
      e l r (builtin kind) a b polls compiled shape lhs rhs cancelled⟩
  · exact .inr (.inl ⟨d, refused, AggregatePublic.refused_two borrowed cloned lib.library take p i ctx
      limits config e l r (builtin kind) a b polls compiled shape lhs rhs d refused⟩)
  · exact .inr (.inr ⟨AggregateRun.enters_two first second third hx hy hz paid, deliver hx hy hz paid⟩)

private theorem observed_of_boundary
    (empty : EmptySumRun) (witness : PublicationWitness) (strict : ObservedStrict)
    (borrowed : BorrowedNone) (cloned : ClonedNone)
    (rangeClone : CallInstructions.RangeCloned) (asRef : CallInstructions.AsRefNone) :
    Checks.observed := by
  intro c lib take p i ctx e l r a b polls x y z compiled shape lhs rhs ha hb first second third inputs
  obtain ⟨limits, config, evaluation⟩ :=
    ProgramSum.observed borrowed cloned rangeClone asRef take c p i ctx e l r a b
      polls x y z compiled shape lhs rhs first second third (fun hx hy hz lim configured paid => by
        obtain ⟨ar, br, content, publication⟩ := inputs hx hy hz lim configured paid
        exact ⟨(inputReads ar br).1, content, publication⟩)
  refine ⟨limits, config, ?_⟩
  rcases evaluation with stopped | limited | ⟨_, _, _, _, full⟩
  · exact .inl stopped
  · exact .inr (.inl limited)
  refine pairChecked borrowed cloned .Sum take p i ctx e l r a b polls x y z limits config c
    compiled shape lhs rhs first second third (fun hx hy hz paid => ?_)
  obtain ⟨ar, br, content, _⟩ := inputs hx hy hz limits config paid
  have access := (inputReads ar br).2
  refine ⟨hx, hy, hz, runPublication ?_⟩
  have computed := empty lib c.text p a b ha hb access content
  apply transferPublication computed full (witness lib p i a b ha hb access)
  intro absent
  have strictRun := strict borrowed cloned rangeClone asRef take c p i ctx e l r a b polls limits config paid
    compiled shape lhs rhs (hx ▸ first) (hy ▸ second hx) (hz ▸ third hx hy) (or_comm.mp access)
  exact ⟨fun _ => noReturn absent (fun ready => computed.2 ready.2.2) strictRun,
    fun _ => noReturn absent (fun ready => computed.2 ready.2.2) strictRun⟩

private theorem context_of_boundary
    (empty : EmptySumRun) (witness : PublicationWitness) (strict : ObservedStrict)
    (borrowed : BorrowedNone) (cloned : ClonedNone)
    (rangeClone : CallInstructions.RangeCloned) (asRef : CallInstructions.AsRefNone) :
    Checks.context := by
  intro c lib take p i ctx reply e l r a b compiled shape lhs rhs ha hb poll inputs
  obtain ⟨limits, config, run⟩ := observed_of_boundary empty witness strict borrowed cloned rangeClone asRef
    c lib take p i ctx e l r a b Polls.fixed reply reply reply compiled shape lhs rhs ha hb
    poll (fun _ => poll) (fun _ _ => poll) (fun h _ _ => inputs h)
  rw [ProgramProof.fixed_program] at run
  exact ⟨limits, config, run.map (fun _ ⟨h, _, _, full⟩ => ⟨h, full⟩)⟩

private theorem basic_of_boundary
    (empty : EmptySumRun) (witness : PublicationWitness) (strict : ObservedStrict)
    (borrowed : BorrowedNone) (cloned : ClonedNone)
    (rangeClone : CallInstructions.RangeCloned) (asRef : CallInstructions.AsRefNone) :
    Checks.basic := by
  intro c lib take unset viewed heap p i e l r a b compiled shape lhs rhs
    ha hb inputs
  obtain ⟨ctx, limits, made, config, projects, evaluation⟩ := ProgramSum.basic borrowed cloned rangeClone asRef take c
    unset viewed heap p i e l r a b compiled shape lhs rhs (fun lim configured paid => by
      obtain ⟨ar, br, content, publication⟩ := inputs lim configured paid
      exact ⟨(inputReads ar br).1, content, publication⟩)
  refine ⟨ctx, limits, made, config, projects, ?_⟩
  rcases evaluation with stopped | limited | ⟨_, both⟩
  · exact .inl stopped
  · exact .inr (.inl limited)
  obtain ⟨fresh, freshRun, _, poll⟩ := ProgramProof.fresh unset viewed heap
  have eq := Result.ok_injective (freshRun.symm.trans made)
  subst ctx
  have evaluated : Program.evaluate p = Program.evaluate_with_context.observed Polls.fixed p none fresh := by
    rw [ProgramProof.fixed_program]
    simp only [Program.evaluate, made, Std.bind_ok]
  rw [evaluated]
  refine pairChecked borrowed cloned .Sum take p i fresh e l r a b Polls.fixed false false false limits config c
    compiled shape lhs rhs poll (fun _ => poll) (fun _ _ => poll) (fun _ _ _ paid => ?_)
  obtain ⟨ar, br, content, _⟩ := inputs limits config paid
  have access := (inputReads ar br).2
  have computed := empty lib c.text p a b ha hb access content
  rw [← evaluated]
  apply transferPublication computed both (witness lib p i a b ha hb access)
  intro absent
  have strictRun := strict borrowed cloned rangeClone asRef take c p i fresh e l r a b Polls.fixed limits config paid
    compiled shape lhs rhs poll poll poll (or_comm.mp access)
  have direct : (∃ reply, Program.evaluate p = .ok reply) → ∃ result, calculate p a b = .ok result :=
    fun h => strictRun (evaluated ▸ h)
  have projected : (∃ reply, Program.evaluate_value p = .ok reply) → ∃ result, calculate p a b = .ok result := by
    rintro ⟨reply, call⟩
    unfold Program.evaluate_value at call
    obtain ⟨out, run, _⟩ := NumberStorageProof.bind_returned call
    exact direct ⟨out, run⟩
  have prevents (ready : returns p a b) := computed.2 ready.2.2
  exact ⟨fun _ => ⟨noReturn absent prevents direct, noReturn absent prevents projected⟩,
    fun _ => ⟨noReturn absent prevents direct, noReturn absent prevents projected⟩⟩

private theorem observedFromWords_of_boundary
    (empty : EmptySumRun) (witness : PublicationWitness) (strict : ObservedStrict)
    (borrowed : BorrowedNone) (cloned : ClonedNone)
    (rangeClone : CallInstructions.RangeCloned) (asRef : CallInstructions.AsRefNone) :
    Checks.observedFromWords := by
  intro c
  exact SumBoundary.viaWords (fun lib => observed_of_boundary empty witness strict borrowed cloned rangeClone asRef c lib)

private theorem contextFromWords_of_boundary
    (empty : EmptySumRun) (witness : PublicationWitness) (strict : ObservedStrict)
    (borrowed : BorrowedNone) (cloned : ClonedNone)
    (rangeClone : CallInstructions.RangeCloned) (asRef : CallInstructions.AsRefNone) :
    Checks.contextFromWords := by
  intro c
  exact SumBoundary.viaWords (fun lib => context_of_boundary empty witness strict borrowed cloned rangeClone asRef c lib)

private theorem basicFromWords_of_boundary
    (empty : EmptySumRun) (witness : PublicationWitness) (strict : ObservedStrict)
    (borrowed : BorrowedNone) (cloned : ClonedNone)
    (rangeClone : CallInstructions.RangeCloned) (asRef : CallInstructions.AsRefNone) :
    Checks.basicFromWords := by
  intro c
  exact SumBoundary.viaWords (fun lib => basic_of_boundary empty witness strict borrowed cloned rangeClone asRef c lib)

end Feelite.SumResult

namespace Feelite.SumResult

open Aeneas Aeneas.Std BoundarySpec RestatementView
open AggregateRestatement (toRational)
open DecimalStorage (Fits)
open BandSplitExtract.eval.builtin_aggregate (SumPurpose)
open OperandCall.value (Value)
open ProgramProof (emptyWideSlots scaleOf)
open feelite.number (WideNumber WideSlots NumberStorage)
open SumCost (builtin pair)
open CallLowering (builtinName)
open DivisionProof (checked)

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
  obtain ⟨added, add, addVal⟩ :=
    DivisionProof.checked (Usize.add_spec (x := 0#usize) (y := 1#usize) (by scalar_tac))
  have add_eq : added = 1#usize := UScalar.eq_of_val_eq (by simpa using addVal)
  obtain ⟨reduced, rem, remVal⟩ :=
    DivisionProof.checked (Usize.rem_spec (x := 1#usize) (y := 8#usize) (by decide))
  have rem_eq : reduced = 1#usize := UScalar.eq_of_val_eq (by simpa using remVal)
  have initial : emptyWideSlots.next = 0#usize := rfl
  rw [initial]
  simp only [WideSlots.store_loop.body, empty, Std.bind_ok, Std.uncurry_apply_pair, same,
    add, add_eq, rem, rem_eq, newWide, cloneWide,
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

private theorem emptySum_of_kernel (kernel : ExactSumKernel) : EmptySumRun := by
  intro lib _ p a b ha hb reads content
  obtain ⟨numbers, bounded⟩ := SumCost.numbers a b (by rwa [boundaryValue]) (by rwa [boundaryValue])
  have inputs : WideReads ∨ ∀ n ∈ [a, b], IsNarrow n := by
    rcases reads with wide | narrow
    · exact Or.inl wide
    · exact Or.inr (by simpa using narrow)
  obtain ⟨result, run, observed⟩ := kernel lib (pair a b) [a, b] (scaleOf p.environment)
    numbers (by change (2 : Nat) ≤ 2 ^ 20; decide) (by simpa only [boundaryValue] using bounded) inputs
  have fit76 := DecimalStorage.add ha hb
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Function.comp_apply, add_zero] at observed
  cases result with
  | Err e =>
    cases e
    exact (observed (DecimalSum.machine_fits fit76)).elim
  | Ok d =>
    let f := toFixed d
    have valueEq : RestatementView.value f = toRational (stored a) + toRational (stored b) :=
      (SumLink.decimal_value f).symm.trans observed.1
    have rationalEq : DecimalStoredNumber.rational f = RestatementView.value f := by
      unfold DecimalStoredNumber.rational RestatementView.value
        RestatementView.coefficientValue PublicClassificationSpec.coefficientValue
      cases f.negative <;> simp
    have fitValue : Fits 76 (RestatementView.value f) := valueEq.symm ▸ fit76
    have fitRational : Fits 76 (DecimalStoredNumber.rational f) := rationalEq.symm ▸ fitValue
    have ready := content d run
    have contracts : PublicClassificationPremises.StorageContracts PublicClassificationPremises.Contracts
        (Fits 76 (DecimalStoredNumber.rational f)) := by
      rw [rationalEq]
      exact ⟨ready.1.1.classification.contracts, ready.1.1.exponent, ready.1.1.branch, ready.1.1.fromResidual⟩
    obtain ⟨classification, _, classified, selected, _⟩ := DecimalStoredNumber.storage_selected f contracts
    obtain ⟨choice, chosen, fields, select⟩ := selected fitRational
    have choiceEq : SumBoundary.storageChoice d = .ok (some choice) :=
      (DecimalStoredNumber.stored_exact_eq d contracts.classification).trans chosen
    have storageFields (n : Number) (hn : n = NumberStorageSpec.placeResult choice) :
        stored n = (f, classification) := by
      obtain ⟨selected, selectedRun, encoding, _, _⟩ :=
        NumberStorageProof.selected (ready.1.1.exponent fitValue) f classification
      have eq := Result.ok_injective (select.symm.trans selectedRun)
      rw [hn, eq, encoding, NumberStorageProof.encoded_fields (ready.1.1.exponent fitValue)]
    have execute :
        SumDispatch.sum emptyWideSlots (pair a b) (scaleOf p.environment) p.program.origin.span
          (builtinName (builtin .Sum)) =
          Std.bind (NumberStorage.place choice emptyWideSlots)
            (fun (n, next) => .ok (.Ok (.Number n), next)) := by
      simp only [SumDispatch.sum, run, Std.bind_ok, SumBoundary.publishSum]
      unfold feelite.eval.numeric.store_exact
      change Std.bind (Std.bind (SumBoundary.storageChoice d) _) _ = _
      simp only [choiceEq, Std.bind_ok]
      erw [ready.1.2]
      simp only [BoundaryCallerPremises.okOrElseModel, Std.bind_ok,
        core.result.Result.Insts.CoreOpsTry.branch, Std.bind_assoc]
      apply congrArg (Std.bind _)
      funext ⟨n, slots⟩
      simp only [Std.bind_ok, Std.uncurry_apply_pair]
    change Run _ (SumDispatch.sum emptyWideSlots (pair a b) (scaleOf p.environment) p.program.origin.span
      (builtinName (builtin .Sum))) _
    rw [execute]
    have placement : Run (ProgramSum.KernelReturnsAt emptyWideSlots (AggregatePairProgram.sumKernel p a b))
        (NumberStorage.place choice emptyWideSlots)
        (fun (n, _) => n = NumberStorageSpec.placeResult choice) := by
      cases choice with
      | Narrow n =>
        exact ⟨fun _ eq => congrArg Prod.fst (Result.ok_injective eq).symm, fun _ => ⟨_, rfl⟩⟩
      | Wide w =>
        have storedRun := empty_place w (ready.2 w choiceEq).1
        exact ⟨fun out h => (storedRun.1 out h).1,
          fun enough => storedRun.2 (enough d run w choiceEq)⟩
    exact NumberStorageProof.run_map placement (fun ⟨n, _⟩ h => by
      have eq := storageFields n h
      exact ⟨n, rfl, by rw [toRational, eq]; exact valueEq, by rwa [Classified, eq]⟩)

end Feelite.SumResult

namespace Feelite.SumResult

open Aeneas Aeneas.Std BoundarySpec RestatementView
open PowerBudgetExtract (Polls)
open ProgramExtract.program (Program)
open ProgramProof
open OperandCall.value (Value)
open LinearAggregateExtract.eval.linear (LinearProgram)
open LinearAggregateExtract.eval.source_eval (evaluate run_next argument_kinds)
open LinearAggregateExtract.eval (eval_builtin_values)
open LinearAggregateExtract.eval.state (StepBudget)
open CallInstructions
open CallLowering
open SumCost (builtin pair)

private theorem observed_strict : ObservedStrict := by
  intro borrowed cloned rangeClone asRef take c p i ctx root left right a b polls
    units cost ⟨afterLeft, afterRight, afterCall, payL, payR, payC⟩
    compiled shape lhs rhs first second third reads returned
  let fn := builtin .Sum
  let op := builtinName fn
  let s := start i ctx units
  obtain ⟨reply, done⟩ := returned
  have opt := i.borrowed
  unfold Viewed at opt
  simp only [Program.evaluate_with_context.observed, initial_evaluator, Std.bind_ok] at done
  obtain ⟨⟨_, _⟩, run, _⟩ := NumberStorageProof.bind_returned done
  simp only [Program.run.observed, core.option.Option.map, opt, Std.bind_ok] at run
  obtain ⟨⟨response, registers, slots⟩, hostRun, _⟩ := NumberStorageProof.bind_returned run
  have linked := host take polls p.program none p.environment ctx units none i.callbacks
    cost rfl i.environment
  rw [hostRun] at linked
  simp only [bind_tc_ok] at linked
  obtain ⟨innerReply, replyCall, _⟩ := NumberStorageProof.bind_returned linked.symm
  unfold OutcomeCall.eval.evaluate_host_aware_from_state.observed at replyCall
  obtain ⟨answer, answerCall, _⟩ := NumberStorageProof.bind_returned replyCall
  change evaluate.answer.observed polls s p.program units.steps = .ok answer at answerCall
  have model := Result.ok_injective (compiled.symm.trans
    (lower_builtin_two borrowed cloned c.library root left right fn a b shape lhs rhs))
  let program := builtinTwo root left right fn (.Number a) (.Number b)
  have load : At program 0#u32 (.Copy 1#u32 (.Constant 0#u32)) (site left) :=
    ⟨index_vector _ _ rfl rfl, index_vector _ _ rfl rfl⟩
  have loadRight : At program 1#u32 (.Copy 2#u32 (.Constant 1#u32)) (site right) :=
    ⟨index_vector _ _ rfl rfl, index_vector _ _ rfl rfl⟩
  have argLeft : Index program.constants 0#u32 = .ok (.Number a) := index_vector _ _ rfl rfl
  have argRight : Index program.constants 1#u32 = .ok (.Number b) := index_vector _ _ rfl rfl
  have copied (n : feelite.number.Number) :
      LinearAggregateExtract.value.Value.Insts.CoreCloneClone.clone (.Number n) = .ok (.Number n) := by
    simp only [LinearAggregateExtract.value.Value.Insts.CoreCloneClone.clone, copy c.library, Std.bind_ok]
  have guard₁ := AggregateRun.admitted polls 0#u32 s units.steps afterLeft payL first
  have guard₂ := AggregateRun.admitted polls 1#u32 s afterLeft afterRight payR second
  have guard₃ := AggregateRun.admitted polls 2#u32 s afterRight afterCall payC third
  have copyLeft := copy_admitted (next := 1#u32) load argLeft (copied a) (items := [.Null, .Null, .Null])
    (bound := by simp; scalar_tac) (offset := 1) rfl (by scalar_tac) guard₁ (by rfl)
  have copyRight := copy_admitted (next := 2#u32) loadRight argRight (copied b) (items := [.Null, .Number a, .Null])
    (bound := by simp; scalar_tac) (offset := 2) rfl (by scalar_tac) guard₂ (by rfl)
  rw [show p.program = program from model, evaluate.answer.observed_start,
    initial_three (program := program) rfl, initial_budget, Std.bind_ok, Std.bind_ok] at answerCall
  rw [run_next.answer.observed_next] at answerCall
  simp only [copyLeft, List.set, Std.bind_ok, Std.uncurry_apply_pair,
    core.result.Result.Insts.CoreOpsTry.branch] at answerCall
  rw [run_next.answer.observed_next] at answerCall
  simp only [copyRight, List.set, Std.bind_ok, Std.uncurry_apply_pair,
    core.result.Result.Insts.CoreOpsTry.branch] at answerCall
  rw [run_next.answer.observed_next] at answerCall
  obtain ⟨stepResult, stepRun, _⟩ := NumberStorageProof.bind_returned answerCall
  have callAt : At program 2#u32 (.Call 0#u32 1#u32 0#u32) (builtinSite root fn) :=
    ⟨index_vector _ _ rfl rfl, index_vector _ _ rfl rfl⟩
  have entry : Index program.calls 0#u32 = .ok ⟨.Builtin fn, 2#u32, none⟩ :=
    index_vector _ _ rfl rfl
  have stepCall := step_builtin (polls := polls) rangeClone asRef s ⟨afterRight⟩
    0#u32 1#u32 0#u32 2#u32 fn op twoWindow (twoArguments (.Number a) (.Number b)) callAt entry (by rfl)
    (double_window 2#u32 .Null (.Number a) (.Number b))
  rw [stepCall, guarded_admitted (pc := 3#u32) guard₃ (by rfl)] at stepRun
  have numeric : Std.bind (argument_kinds (twoArguments (.Number a) (.Number b))) (fun mask =>
      eval_builtin_values s (builtinSite root fn).span fn op ⟨twoArguments (.Number a) (.Number b), mask, none⟩) =
      eval_builtin_values s (builtinSite root fn).span fn op ⟨twoArguments (.Number a) (.Number b), 4#u8, none⟩ := by
    erw [CallExecution.numeric_pair_kind, Std.bind_ok]
  erw [numeric] at stepRun
  unfold callOutcome at stepRun
  obtain ⟨invocation, called, _⟩ := NumberStorageProof.bind_returned stepRun
  have charged := SumCost.charge c.projection c.fold a b
    (reads.elim (fun nb => Or.inl nb.1) Or.inr) (reads.elim (fun nb => Or.inl nb.2) Or.inr)
  change StackExtract.eval.eval_builtin_values s root.span fn op ⟨pair a b, 4#u8, none⟩ = .ok invocation at called
  rw [SumDispatch.dispatch c.text c.backing c.transpose, SumCost.bound, charged] at called
  simp only [PowerAccountSpend.zero, Std.bind_ok, Std.uncurry_apply_pair, pair, Slice.from_val, List.length_cons,
    List.length_nil, Nat.reduceAdd, Nat.succ_ne_zero, ↓reduceIte] at called
  obtain ⟨sum, sumCall, _⟩ := NumberStorageProof.bind_returned called
  obtain ⟨span, _⟩ := AggregateSum.pair_origin borrowed cloned c.library p root left right fn a b compiled shape lhs rhs
  exact ⟨sum, by simpa only [calculate, span, s, start, initial, pair] using sumCall⟩

end Feelite.SumResult

namespace Feelite.SumResult

open private scalar_exact kernel_of_scalar from SumBoundary

private theorem exactSumKernel : ExactSumKernel := by
  intro lib
  exact kernel_of_scalar (scalar_exact lib) lib

theorem pair : Checks.pair :=
  pair_of_kernel exactSumKernel

theorem pairFromWords : Checks.pairFromWords :=
  pairFromWords_of_kernel exactSumKernel

theorem observed (borrowed : CallLowering.BorrowedNone) (cloned : CallLowering.ClonedNone)
    (rangeClone : CallInstructions.RangeCloned) (asRef : CallInstructions.AsRefNone) : Checks.observed :=
  observed_of_boundary (emptySum_of_kernel exactSumKernel)
    (publicationWitness_of_kernel exactSumKernel) observed_strict borrowed cloned rangeClone asRef

theorem context (borrowed : CallLowering.BorrowedNone) (cloned : CallLowering.ClonedNone)
    (rangeClone : CallInstructions.RangeCloned) (asRef : CallInstructions.AsRefNone) : Checks.context :=
  context_of_boundary (emptySum_of_kernel exactSumKernel)
    (publicationWitness_of_kernel exactSumKernel) observed_strict borrowed cloned rangeClone asRef

theorem basic (borrowed : CallLowering.BorrowedNone) (cloned : CallLowering.ClonedNone)
    (rangeClone : CallInstructions.RangeCloned) (asRef : CallInstructions.AsRefNone) : Checks.basic :=
  basic_of_boundary (emptySum_of_kernel exactSumKernel)
    (publicationWitness_of_kernel exactSumKernel) observed_strict borrowed cloned rangeClone asRef

theorem observedFromWords (borrowed : CallLowering.BorrowedNone) (cloned : CallLowering.ClonedNone)
    (rangeClone : CallInstructions.RangeCloned) (asRef : CallInstructions.AsRefNone) : Checks.observedFromWords :=
  observedFromWords_of_boundary (emptySum_of_kernel exactSumKernel)
    (publicationWitness_of_kernel exactSumKernel) observed_strict borrowed cloned rangeClone asRef

theorem contextFromWords (borrowed : CallLowering.BorrowedNone) (cloned : CallLowering.ClonedNone)
    (rangeClone : CallInstructions.RangeCloned) (asRef : CallInstructions.AsRefNone) : Checks.contextFromWords :=
  contextFromWords_of_boundary (emptySum_of_kernel exactSumKernel)
    (publicationWitness_of_kernel exactSumKernel) observed_strict borrowed cloned rangeClone asRef

theorem basicFromWords (borrowed : CallLowering.BorrowedNone) (cloned : CallLowering.ClonedNone)
    (rangeClone : CallInstructions.RangeCloned) (asRef : CallInstructions.AsRefNone) : Checks.basicFromWords :=
  basicFromWords_of_boundary (emptySum_of_kernel exactSumKernel)
    (publicationWitness_of_kernel exactSumKernel) observed_strict borrowed cloned rangeClone asRef

end Feelite.SumResult

#print axioms Feelite.SumReader.read
#print axioms Feelite.SumReader.prepared
#print axioms Feelite.SumReader.preparedFromWords
#print axioms Feelite.SumBoundary.stored
#print axioms Feelite.SumBoundary.calculated
#print axioms Feelite.SumBoundary.evaluate
#print axioms Feelite.SumBoundary.delivered
#print axioms Feelite.SumResult.pair
#print axioms Feelite.SumResult.observed
#print axioms Feelite.SumResult.context
#print axioms Feelite.SumResult.basic
#print axioms Feelite.SumBoundary.fromWords
#print axioms Feelite.SumResult.pairFromWords
#print axioms Feelite.SumResult.observedFromWords
#print axioms Feelite.SumResult.contextFromWords
#print axioms Feelite.SumResult.basicFromWords
