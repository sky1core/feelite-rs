import Batteries.Tactic.OpenPrivate
import ExactPublication
import BoundaryCallerPremises
import ProgramSum
import RestatementView
import AggregateFields
import NumberStorageProof
import PublicClassificationPremises
import DecimalClassificationProved

namespace Feelite.SingleAggregate

open Aeneas Aeneas.Std RestatementView
open BoundarySpec (Span Holds)
open feelite.number (Number)
open OperandCall.value (Value)
open feelite.number (WideSlots)
open DecimalStorage (Fits)
open AggregateRestatement (toRational)
open PowerBudgetExtract (Polls)
open OutcomeCall.«syntax».ast (Expr)
open OutcomeCall.«syntax».names (NumericAggregate)
open ProgramExtract.program (Program)
open ProgramExtract.evaluation_context (EvaluationContext CancellationSignal)
open ProgramProof (ProgramTake ConstantReturns Inputs scaleOf Unset Viewed DefaultStorage limits_available limitsOf start Projects emptyWideSlots fixed_program fresh value_only)
open CallLowering (binaryArgs unaryArgs builtinName BorrowedNone ClonedNone)
open LinearAggregateExtract.eval.linear (LinearProgram)
open AggregateSum (Guarded WithSteps)
open AggregateRun (RefusesOne OneSteps)
open private cancelled_one from AggregateSum
open SumCost (builtin single pair OneFold)
open SumDispatch (Dispatch)
open feelite.feelite_decnum.fixed_exact.normalized (ExactDecimal FixedExactError FixedExactDecimal)

noncomputable section

abbrev Output := Program → StoredValue → Value → Prop

def same : Output := fun _ a v =>
  ∃ n, v = .Number n ∧
    AggregateRestatement.StoredAs n (toRational a)
      (fun d => DivisionNormalizeCanonical.Canonical (SumLink.decimal d)) ∧
    (stored n).2 = .Ok ()

def rounded : Output := fun p a v =>
  let s := (scaleOf p.environment).val
  ∃ k, DecimalMean.Rounded (toRational a) 1 s k ∧
    let q := DivisionSpec.decimalValue k (-(s : ℤ))
    Fits 38 q ∧ ∃ n, v = .Number n ∧
      AggregateRestatement.StoredAs n q (fun d => DivisionNormalizeCanonical.Canonical (SumLink.decimal d)) ∧
      (stored n).2 = .Ok ()

def Full (post : Output) (p : Program) (a : Number) (out : StackDelivery.Returned) : Prop :=
  ∃ v, post p (stored a) v ∧ out = .ok (.Ok (.Value v))

def Both (post : Output) (p : Program) (a : Number) : Prop :=
  ∃ v, post p (stored a) v ∧ Program.evaluate p = .ok (.Ok (.Value v)) ∧
    Program.evaluate_value p = .ok (.Ok v)

def ObservedAt (kind : NumericAggregate) (post : Output) (p : Program) : Prop :=
  ∀ (i : Inputs p) (ctx : EvaluationContext)
    (e l : Expr) (a : Number) (polls : Polls) (x y : Bool),
    LinearProgram.lower ⟨e, alloc.vec.Vec.new _⟩ = .ok p.program →
    e.kind = .Builtin (builtin kind) (unaryArgs l) →
    l.kind = .Number a → Fits 38 (toRational (stored a)) →
    polls 0#u32 ctx = .ok x → (x = false → polls 1#u32 ctx = .ok y) →
    (x = false → y = false → WithSteps p OneSteps (IsNarrow a ∨ WideCopyValue ∧ WideReads)) →
    (x = false → y = false → WithSteps p OneSteps (BoundaryCallerPremises.OkOrElsePremise @feelite.core.option.Option.ok_or_else)) →
    let out := Program.evaluate_with_context.observed polls p none ctx
    ∃ limits, limitsOf p.environment = .ok limits ∧
      Guarded (RefusesOne polls (start i ctx limits) limits.steps e l (builtin kind) a)
        (AggregateRun.EntersOne polls (start i ctx limits) limits.steps)
        i.source.source_id out (x = false ∧ y = false ∧
          Run (ConstantReturns p 0) out (fun r => Full post p a (.ok r)))

def Observed (kind : NumericAggregate) (post : Output) : Prop :=
  ProgramTake → ∀ p : Program, ObservedAt kind post p

def ContextAt (kind : NumericAggregate) (post : Output) (p : Program) : Prop :=
  ∀ (i : Inputs p) (ctx : EvaluationContext)
    (e l : Expr) (a : Number) (reply : Bool),
    LinearProgram.lower ⟨e, alloc.vec.Vec.new _⟩ = .ok p.program →
    e.kind = .Builtin (builtin kind) (unaryArgs l) →
    l.kind = .Number a → Fits 38 (toRational (stored a)) →
    EvaluationContext.is_cancelled ctx = .ok reply →
    (reply = false → WithSteps p OneSteps (IsNarrow a ∨ WideCopyValue ∧ WideReads)) →
    (reply = false → WithSteps p OneSteps (BoundaryCallerPremises.OkOrElsePremise @feelite.core.option.Option.ok_or_else)) →
    let out := Program.evaluate_with_context p none ctx
    ∃ limits, limitsOf p.environment = .ok limits ∧
      Guarded (RefusesOne Polls.fixed (start i ctx limits) limits.steps e l (builtin kind) a)
        (AggregateRun.EntersOne Polls.fixed (start i ctx limits) limits.steps)
        i.source.source_id out (reply = false ∧
          Run (ConstantReturns p 0) out (fun r => Full post p a (.ok r)))

def ContextResult (kind : NumericAggregate) (post : Output) : Prop :=
  ProgramTake → ∀ p : Program, ContextAt kind post p

def BasicAt (kind : NumericAggregate) (post : Output) (p : Program) : Prop :=
  ∀ (i : Inputs p) (e l : Expr) (a : Number),
    LinearProgram.lower ⟨e, alloc.vec.Vec.new _⟩ = .ok p.program →
    e.kind = .Builtin (builtin kind) (unaryArgs l) →
    l.kind = .Number a → Fits 38 (toRational (stored a)) →
    WithSteps p OneSteps (IsNarrow a ∨ WideCopyValue ∧ WideReads) →
    WithSteps p OneSteps (BoundaryCallerPremises.OkOrElsePremise @feelite.core.option.Option.ok_or_else) →
    let returns := ConstantReturns p 0
    ∃ ctx limits, EvaluationContext.new = .ok ctx ∧ limitsOf p.environment = .ok limits ∧
      Projects (Program.evaluate p) (Program.evaluate_value p) ∧
      Guarded (RefusesOne Polls.fixed (start i ctx limits) limits.steps e l (builtin kind) a)
        (AggregateRun.EntersOne Polls.fixed (start i ctx limits) limits.steps)
        i.source.source_id (Program.evaluate p)
        (Run returns (Program.evaluate p) (fun r => Full post p a (.ok r)) ∧
        Run returns (Program.evaluate_value p) (fun r => ∃ v, post p (stored a) v ∧ r = .Ok v) ∧
        ((∃ r, Program.evaluate p = .ok r) → (∃ r, Program.evaluate_value p = .ok r) → Both post p a))

def Basic (kind : NumericAggregate) (post : Output) : Prop :=
  ProgramTake → Unset → Viewed (none : Option CancellationSignal) → (∃ a, DefaultStorage = .ok a) →
  ∀ p : Program, BasicAt kind post p

def AcceptedAt (compute : ProgramSum.SlotCalculation) (post : Output) (slots : WideSlots) (p : Program) : Prop :=
  ∀ (op : Str) (a : Number),
    ValidSlots slots → Fits 38 (toRational (stored a)) → (IsNarrow a ∨ WideReads) →
    BoundaryCallerPremises.OkOrElsePremise @feelite.core.option.Option.ok_or_else →
    ∃ v next, compute slots (single a) (scaleOf p.environment) p.program.origin.span op =
      .ok (.Ok v, next) ∧ ValidSlots next ∧ post p (stored a) v ∧
        OutcomeCall.eval.publication.validate v p.program.origin.span op = .ok (.Ok ())

def Accepted (compute : ProgramSum.SlotCalculation) (post : Output) : Prop :=
  ∀ (slots : WideSlots) (p : Program), AcceptedAt compute post slots p

theorem observedAt (borrowed : BorrowedNone) (cloned : ClonedNone)
    (rangeClone : CallInstructions.RangeCloned) (asRef : CallInstructions.AsRefNone)
    {kind : NumericAggregate} {compute : ProgramSum.SlotCalculation} {post : Output}
    (dispatch : Dispatch kind compute) (c : ProgramSum.Contracts)
    (fold : OneFold) (take : ProgramTake) {p : Program}
    (calculate : AcceptedAt compute post emptyWideSlots p) : ObservedAt kind post p := by
  intro i ctx e l a polls x y compiled shape lhs fit first second reads option
  obtain ⟨limits, config⟩ := limits_available p.environment
  let s := start i ctx limits
  let fn := builtin kind
  let op := builtinName fn
  refine ⟨limits, config, ?_⟩
  rcases AggregateRun.observe_one_guards c.text polls s limits.steps e l fn a x y first second
    with cancelled | ⟨d, limited⟩ | ⟨hx, hy, afterLoad, afterCall, loadPaid, callPaid⟩
  · exact .inl ⟨cancelled, cancelled_one borrowed cloned c.library take p i ctx limits config e l fn a
      polls compiled shape lhs cancelled⟩
  · exact .inr (.inl ⟨d, limited, AggregatePublic.refused_one borrowed cloned c.library take p i ctx limits config
      e l fn a polls compiled shape lhs d limited⟩)
  · have paid : OneSteps limits.steps := ⟨afterLoad, afterCall, loadPaid, callPaid⟩
    have read : IsNarrow a ∨ WideReads := (reads hx hy limits config paid).imp_right And.right
    have empty : ValidSlots emptyWideSlots := by unfold ValidSlots emptyWideSlots; scalar_tac
    obtain ⟨v, next, computation, _, output, publication⟩ :=
      calculate op a empty fit read (option hx hy limits config paid)
    obtain ⟨span, origin⟩ := AggregateSum.one_origin borrowed cloned c.library p e l fn a compiled shape lhs
    rw [span] at computation
    have run := AggregatePublic.observe_one borrowed cloned rangeClone asRef c.library p i ctx limits
      e l fn a afterLoad afterCall loadPaid callPaid compiled shape lhs polls x y first second
      (.Ok v) {s with wide_slots := next} (fun _ _ => AggregateSum.compute_one dispatch c.dispatch fold
        s e.span op a (.Ok v) next read computation)
    simp only [hx, hy, Bool.false_or, Bool.false_eq_true, ↓reduceIte] at run
    have returned := AggregatePublic.accepted take config run rfl origin publication
    exact .inr (.inr ⟨AggregateRun.enters_one first second hx hy ⟨afterLoad, afterCall, loadPaid, callPaid⟩, hx, hy, (fun _ eq =>
      ⟨v, output, congrArg Result.ok (Result.ok_injective (eq.symm.trans returned))⟩),
      fun _ => ⟨_, returned⟩⟩)

theorem observedWith (borrowed : BorrowedNone) (cloned : ClonedNone)
    (rangeClone : CallInstructions.RangeCloned) (asRef : CallInstructions.AsRefNone)
    {kind : NumericAggregate} {compute : ProgramSum.SlotCalculation} {post : Output}
    (dispatch : Dispatch kind compute) (c : ProgramSum.Contracts)
    (fold : OneFold) (calculate : Accepted compute post) : Observed kind post :=
  fun take p =>
    observedAt borrowed cloned rangeClone asRef dispatch c fold take (calculate emptyWideSlots p)

theorem contextAt {kind post p} (checked : ObservedAt kind post p) : ContextAt kind post p := by
  intro i ctx e l a reply compiled root lhs fit poll reads option
  obtain ⟨limits, config, run⟩ := checked i ctx e l a Polls.fixed reply reply compiled root lhs fit
    poll (fun _ => poll) (fun h _ => reads h) (fun h _ => option h)
  rw [fixed_program] at run
  exact ⟨limits, config, run.map (fun _ ⟨h, _, full⟩ => ⟨h, full⟩)⟩

theorem contextFor {kind post} (checked : Observed kind post) : ContextResult kind post :=
  fun take p => contextAt (checked take p)

theorem basicAt {kind post p} (unset : Unset) (signal : Viewed (none : Option CancellationSignal))
    (heap : ∃ a, DefaultStorage = .ok a) (checked : ContextAt kind post p) : BasicAt kind post p := by
  intro i e l a compiled root lhs fit reads option
  obtain ⟨ctx, made, _, run⟩ := fresh unset signal heap
  obtain ⟨limits, config, checked⟩ := checked i ctx e l a false compiled root lhs fit run
    (fun _ => reads) (fun _ => option)
  have evaluated : Program.evaluate p = Program.evaluate_with_context p none ctx := by
    simp only [Program.evaluate, made, Std.bind_ok]
  rw [← evaluated] at checked
  refine ⟨ctx, limits, made, config, value_only p, ?_⟩
  rcases checked with cancelled | limited | ⟨entered, _, full⟩
  · exact .inl cancelled
  · exact .inr (.inl limited)
  refine .inr (.inr ⟨entered, ?_⟩)
  have both (r) (returned : Program.evaluate p = .ok r) : Both post p a := by
    obtain ⟨v, correct, answer⟩ := full.1 r returned
    have value := returned.trans answer
    exact ⟨v, correct, value, (value_only p).1 _ value⟩
  refine ⟨full, ⟨?_, ?_⟩, ?_⟩
  · intro r returned
    have hasResult : ∃ x, Program.evaluate p = .ok x := by
      unfold Program.evaluate_value at returned
      obtain ⟨x, run, _⟩ := NumberStorageProof.bind_returned returned
      exact ⟨x, run⟩
    obtain ⟨x, run⟩ := hasResult
    obtain ⟨v, correct, _, value⟩ := both x run
    exact ⟨v, correct, Result.ok_injective (returned.symm.trans value)⟩
  · intro returns
    obtain ⟨x, run⟩ := full.2 returns
    obtain ⟨v, _, _, value⟩ := both x run
    exact ⟨.Ok v, value⟩
  · rintro ⟨x, run⟩ _
    exact both x run

theorem basicFor {kind post} (checked : ContextResult kind post) : Basic kind post :=
  fun take unset signal heap p => basicAt unset signal heap (checked take p)

def Checks.observed : Prop :=
  ProgramSum.Contracts → OneFold → SumBoundary.Contracts → Observed .Sum same

def Checks.context : Prop :=
  ProgramSum.Contracts → OneFold → SumBoundary.Contracts → ContextResult .Sum same

def Checks.basic : Prop :=
  ProgramSum.Contracts → OneFold → SumBoundary.Contracts → Basic .Sum same

def Checks.observedFromWords : Prop :=
  ProgramSum.Contracts → OneFold → SumBoundary.FromWords (Observed .Sum same)

def Checks.contextFromWords : Prop :=
  ProgramSum.Contracts → OneFold → SumBoundary.FromWords (ContextResult .Sum same)

def Checks.basicFromWords : Prop :=
  ProgramSum.Contracts → OneFold → SumBoundary.FromWords (Basic .Sum same)

def Calculated (compute : ProgramSum.SlotCalculation) : Prop :=
  ∀ (slots : WideSlots) (p : Program) (op : Str) (a : Number),
    ValidSlots slots → Fits 38 (toRational (stored a)) → (IsNarrow a ∨ WideReads) →
    BoundaryCallerPremises.OkOrElsePremise @feelite.core.option.Option.ok_or_else →
    ∃ n next, compute slots (single a) (scaleOf p.environment) p.program.origin.span op =
      .ok (.Ok (.Number n), next) ∧ ValidSlots next ∧
      AggregateRestatement.StoredAs n (toRational (stored a))
        (fun d => DivisionNormalizeCanonical.Canonical (SumLink.decimal d))

open DivisionSpec (exactValue)
open DivisionProof (signedCoefficient)

theorem canonical_narrow (d : FixedExactDecimal)
    (normal : DivisionNormalizeCanonical.Canonical (SumLink.decimal d))
    (fit : Fits 38 (RestatementView.value d)) : SelectsNarrow d := by
  let c := DivisionSpec.coefficientValue d.coefficient
  let m := DivisionProof.signedCoefficient c d.negative
  let e := d.exponent.val
  have abs : m.natAbs = c := DivisionProof.signedCoefficient_natAbs c d.negative
  have fit' : Fits 38 ((m : ℚ) * 10 ^ e) := by
    rw [← SumLink.decimal_value] at fit
    rw [DivisionSpec.exactValue, DivisionProof.decimalValue_eq] at fit
    exact fit
  have bounds : c < 2 ^ 128 ∧ -(2 ^ 31 : Int) ≤ e ∧ e < 2 ^ 31 := by
    by_cases hz : c = 0
    · have exp : e = 0 := (normal.zero hz).1
      rw [hz, exp]
      decide
    · have nonzero : m ≠ 0 := by
        intro eq
        apply hz
        simpa only [eq, Int.natAbs_zero] using abs.symm
      have upper : e < 38 := DecimalStorage.exponent_lt nonzero fit'
      have notMax : e ≠ 2 ^ 63 - 1 := by omega
      have reduced : ¬ (10 : Int) ∣ m := normal.reduced hz notMax
      obtain ⟨small, lower, _⟩ := (DecimalStorage.normalized reduced 38).mp fit'
      rw [abs] at small
      exact ⟨small.trans (by decide), by omega, by omega⟩
  obtain ⟨a, b, c₂, c₃, words⟩ := DivisionProof.four_words d.coefficient.val d.coefficient.property
  have magnitude : c = a.val + 2 ^ 64 * b.val + 2 ^ 128 * (c₂.val + 2 ^ 64 * c₃.val) := by
    dsimp only [c]
    rw [DivisionSpec.coefficientValue, words]
    simp only [List.foldr_cons, List.foldr_nil]
    ring
  have zero₂ : c₂ = 0#u64 := by
    apply UScalar.eq_of_val_eq
    have := bounds.1
    rw [magnitude] at this
    change c₂.val = 0
    omega
  have zero₃ : c₃ = 0#u64 := by
    apply UScalar.eq_of_val_eq
    have := bounds.1
    rw [magnitude] at this
    change c₃.val = 0
    omega
  unfold SelectsNarrow
  rw [words, zero₂, zero₃]
  exact ⟨rfl, rfl, bounds.2⟩

theorem published (c : ProgramSum.Contracts) (p : Program) (op : Str) (n : Number) {q : ℚ}
    (hs : AggregateRestatement.StoredAs n q (fun d => DivisionNormalizeCanonical.Canonical (SumLink.decimal d)))
    (narrow : IsNarrow n) (fit : Fits 38 q) :
    (stored n).2 = .Ok () ∧
    OutcomeCall.eval.publication.validate (.Number n) p.program.origin.span op = .ok (.Ok ()) := by
  obtain ⟨v, fields, val, classified, _⟩ := hs
  subst v
  have holds : Holds (stored n) q := ⟨(BoundaryFinalStatementTypes.storage_value_eq _).symm.trans val, classified⟩
  exact ⟨(ExactStack.classifies holds).mpr fit,
    (ExactOperators.publish c.projection c.text p.program.origin.span op n holds (.inr narrow)).1 fit⟩

theorem publishNarrow (storage : PublicClassificationPremises.StorageContracts DecimalClassificationProved.Calls True)
    (opt : BoundaryCallerPremises.OkOrElsePremise @feelite.core.option.Option.ok_or_else)
    (slots : WideSlots) (valid : ValidSlots slots) (span : Span) (op : Str) {q : ℚ}
    (fit : Fits 38 q) (r : core.result.Result ExactDecimal FixedExactError)
    (observed : SumBoundary.StoredView q r) :
    ∃ n next, SumBoundary.publishSum slots span op r = .ok (.Ok (.Number n), next) ∧
      ValidSlots next ∧ IsNarrow n ∧
      AggregateRestatement.StoredAs n q (fun d => DivisionNormalizeCanonical.Canonical (SumLink.decimal d)) := by
  have fits := fit.widen (show 38 ≤ 76 by decide)
  cases r with
  | Err e => cases e; exact (observed (DecimalSum.machine_fits fits)).elim
  | Ok d =>
    let f := toFixed d
    have view : exactValue (SumLink.decimal f) = q ∧
        DivisionNormalizeCanonical.Canonical (SumLink.decimal f) := by cases d <;> exact observed
    have val : RestatementView.value f = q := (SumLink.decimal_value f).symm.trans view.1
    have narrow := canonical_narrow f view.2 (val ▸ fit)
    have validFit : Fits 76 (RestatementView.value f) := val.symm ▸ fits
    have lib : PublicClassificationPremises.StorageContracts PublicClassificationPremises.Contracts (Fits 76 (RestatementView.value f)) :=
      ⟨storage.classification.contracts, fun _ => storage.exponent trivial, storage.branch, storage.fromResidual⟩
    have saved := (BoundaryCommon.store_exact opt slots span op d lib).1 validFit valid (fun h => (h narrow).elim)
    obtain ⟨⟨out, next⟩, returned⟩ := saved.2 (.inl narrow)
    obtain ⟨n, rfl, cls, encoded, validNext, _, classified⟩ := saved.1 (out, next) returned
    change n = encode (f, cls) at encoded
    have fields : stored n = (f, cls) := by
      rw [encoded, NumberStorageProof.encoded_fields (lib.exponent validFit)]
    have isNarrow : IsNarrow n := by
      rw [encoded]
      simp [RestatementView.encode, narrow, IsNarrow]
    refine ⟨n, next, ?_, validNext, isNarrow, (f, cls), fields, val, classified, view.2⟩
    simp only [SumBoundary.publishSum, returned, Std.bind_ok, Std.uncurry_apply_pair]

def Checks.sum : Prop := SumBoundary.Contracts → PowerDiagnostics.Text → Calculated SumDispatch.sum

def Checks.sumFromWords : Prop :=
  SumBoundary.FromWords (PowerDiagnostics.Text → Calculated SumDispatch.sum)

def SumKernel : Prop :=
  SumBoundary.Contracts → ∀ (a : Number) (scale : feelite.feelite_decnum.DecimalScale),
    Fits 38 (toRational (stored a)) → (IsNarrow a ∨ WideReads) →
    ∃ r, SumDispatch.kernel (single a) .Exact scale = .ok r ∧
      SumBoundary.StoredView (toRational (stored a)) r

private theorem sum_run_of_kernel (kernel : SumKernel) (lib : SumBoundary.Contracts)
    (text : PowerDiagnostics.Text)
    (slots : WideSlots) (p : Program) (op : Str) (a : Number) (valid : ValidSlots slots)
    (fit : Fits 38 (toRational (stored a))) (reads : IsNarrow a ∨ WideReads)
    (option : BoundaryCallerPremises.OkOrElsePremise @feelite.core.option.Option.ok_or_else) :
    ∃ n next, SumDispatch.sum slots (single a) (scaleOf p.environment) p.program.origin.span op =
      .ok (.Ok (.Number n), next) ∧ ValidSlots next ∧ IsNarrow n ∧
      AggregateRestatement.StoredAs n (toRational (stored a))
        (fun d => DivisionNormalizeCanonical.Canonical (SumLink.decimal d)) := by
  have fits := fit.widen (show 38 ≤ 76 by decide)
  have each : ∀ n ∈ [a], Fits 76 (toRational (stored n)) := by
    simpa only [List.mem_singleton, forall_eq] using fits
  have ready : WideReads ∨ ∀ n ∈ [a], IsNarrow n := by
    simpa only [List.mem_singleton, forall_eq] using reads.symm
  have checked := SumBoundary.calculated lib text slots (single a) (scaleOf p.environment)
    p.program.origin.span op [a] rfl (show 1 ≤ 2 ^ 20 by decide) each ready (fun _ => option)
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    Function.comp_apply] at checked
  obtain ⟨d, computed, delivered⟩ := checked.2 fits
  obtain ⟨r, call, correct⟩ := kernel lib a (scaleOf p.environment) fit reads
  have shape : r = .Ok d := Result.ok_injective (call.symm.trans computed)
  subst r
  have facts : exactValue (SumLink.decimal (toFixed d)) = toRational (stored a) ∧
      DivisionNormalizeCanonical.Canonical (SumLink.decimal (toFixed d)) := correct
  have value := (SumLink.decimal_value (toFixed d)).symm.trans facts.1
  have selected := canonical_narrow (toFixed d) facts.2 (value ▸ fit)
  obtain ⟨n, next, saved, _, narrow, _⟩ :=
    publishNarrow lib.digits option slots valid p.program.origin.span op fit (.Ok d) correct
  have run : SumDispatch.sum slots (single a) (scaleOf p.environment) p.program.origin.span op =
      .ok (.Ok (.Number n), next) := by
    simpa only [SumDispatch.sum, computed, Std.bind_ok] using saved
  obtain ⟨validNext, m, same, equal, classified, normal⟩ :=
    (delivered valid (fun other => (other selected).elim)).2.1 _ run
  cases same
  exact ⟨n, next, run, validNext, narrow, stored n, rfl, equal, classified, normal⟩

open private kernel_of_scalar scalar_exact from SumBoundary

theorem singleton_kernel (scalar : SumBoundary.Contracts → SumBoundary.ScalarExact) :
    SumKernel := by
  intro lib a scale fit reads
  have all : ∀ n ∈ [a], Fits 76 (toRational (stored n)) := by
    simpa only [List.mem_singleton, forall_eq] using fit.widen (show 38 ≤ 76 by decide)
  have ready : WideReads ∨ ∀ n ∈ [a], IsNarrow n := by
    simpa only [List.mem_singleton, forall_eq] using reads.symm
  have result := kernel_of_scalar (scalar lib) lib (single a) [a] scale rfl
    (show 1 ≤ 2 ^ 20 by decide) all ready
  simpa only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    Function.comp_apply] using result

theorem sum_of_kernel (kernel : SumKernel) : Checks.sum := by
  intro lib text slots p op a valid fit reads option
  obtain ⟨n, next, run, validNext, _, fields⟩ :=
    sum_run_of_kernel kernel lib text slots p op a valid fit reads option
  exact ⟨n, next, run, validNext, fields⟩

private theorem observed_of_kernel (kernel : SumKernel)
    (borrowed : BorrowedNone) (cloned : ClonedNone)
    (rangeClone : CallInstructions.RangeCloned) (asRef : CallInstructions.AsRefNone) : Checks.observed := by
  intro c fold lib
  apply observedWith borrowed cloned rangeClone asRef SumDispatch.dispatch c fold
  intro slots p op a valid fit reads option
  obtain ⟨n, next, run, validNext, narrow, fields⟩ :=
    sum_run_of_kernel kernel lib c.text slots p op a valid fit reads option
  obtain ⟨allowed, publication⟩ := published c p op n fields narrow fit
  exact ⟨.Number n, next, run, validNext, ⟨n, rfl, fields, allowed⟩, publication⟩

private theorem sumKernel : SumKernel :=
  singleton_kernel scalar_exact

theorem sum : Checks.sum :=
  sum_of_kernel sumKernel

theorem observed (borrowed : BorrowedNone) (cloned : ClonedNone)
    (rangeClone : CallInstructions.RangeCloned) (asRef : CallInstructions.AsRefNone) : Checks.observed :=
  observed_of_kernel sumKernel borrowed cloned rangeClone asRef

theorem context (borrowed : BorrowedNone) (cloned : ClonedNone)
    (rangeClone : CallInstructions.RangeCloned) (asRef : CallInstructions.AsRefNone) : Checks.context :=
  fun c fold lib => contextFor (observed borrowed cloned rangeClone asRef c fold lib)

theorem basic (borrowed : BorrowedNone) (cloned : ClonedNone)
    (rangeClone : CallInstructions.RangeCloned) (asRef : CallInstructions.AsRefNone) : Checks.basic :=
  fun c fold lib => basicFor (context borrowed cloned rangeClone asRef c fold lib)

theorem sumFromWords : Checks.sumFromWords :=
  SumBoundary.viaWords sum

theorem observedFromWords (borrowed : BorrowedNone) (cloned : ClonedNone)
    (rangeClone : CallInstructions.RangeCloned) (asRef : CallInstructions.AsRefNone) : Checks.observedFromWords :=
  fun c fold => SumBoundary.viaWords (observed borrowed cloned rangeClone asRef c fold)

theorem contextFromWords (borrowed : BorrowedNone) (cloned : ClonedNone)
    (rangeClone : CallInstructions.RangeCloned) (asRef : CallInstructions.AsRefNone) : Checks.contextFromWords :=
  fun c fold => SumBoundary.viaWords (context borrowed cloned rangeClone asRef c fold)

theorem basicFromWords (borrowed : BorrowedNone) (cloned : ClonedNone)
    (rangeClone : CallInstructions.RangeCloned) (asRef : CallInstructions.AsRefNone) : Checks.basicFromWords :=
  fun c fold => SumBoundary.viaWords (basic borrowed cloned rangeClone asRef c fold)

end
end Feelite.SingleAggregate

#print axioms Feelite.SingleAggregate.sum
#print axioms Feelite.SingleAggregate.observed
#print axioms Feelite.SingleAggregate.context
#print axioms Feelite.SingleAggregate.basic
#print axioms Feelite.SingleAggregate.sumFromWords
#print axioms Feelite.SingleAggregate.observedFromWords
#print axioms Feelite.SingleAggregate.contextFromWords
#print axioms Feelite.SingleAggregate.basicFromWords
