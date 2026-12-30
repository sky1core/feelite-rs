import ProgramDivision
import DivisionStorage
import CoreWorld.ExactDecimalArithmeticCanonical

namespace Feelite.ProgramDivision

open Aeneas Aeneas.Std
open BoundarySpec
open ExactOperators (Projection)
open LinearExactExtract.eval.linear (LinearProgram)
open PowerBudgetExtract (Polls)
open PowerDiagnostics (Text)
open ProgramExtract
open program (Program)
open evaluation_context (EvaluationContext CancellationSignal)
open OutcomeCall.«syntax».ast (Expr)
open ProgramProof

noncomputable section

open LinearExactExtract.eval.source_eval (evaluate step run_next)
open PowerBudgetExtract.eval.state (MAX_OPERATION_UNITS)
open private start_machine start_budget machineAt cast_zero vec_index from ExactStack

theorem cancelled_before_operands (take : ProgramTake) (p : Program) (i : Inputs p)
    (ctx : EvaluationContext) (n : Usize) (cost : MAX_OPERATION_UNITS = .ok n)
    (e l r : Expr) (a b : Number) (poll : Polls)
    (compiled : LinearProgram.lower e = .ok p.program)
    (root : e.kind = .Binary .Divide l r) (lhs : l.kind = .Number a)
    (rhs : r.kind = .Number b) (check : poll ctx = .ok true) :
    Program.evaluate_with_context.observed poll p none ctx = .ok (.Err .Cancelled) := by
  rw [ExactStack.lowering e l r .Divide (toStr "/") a b root lhs rhs rfl] at compiled
  let copy := LinearExactExtract.number.Number.Insts.CoreCloneClone.clone
  change Std.bind (copy a) (fun a' =>
    Std.bind (copy b) (fun b' => .ok (ExactStack.binaryProgram e.span .Divide (toStr "/") a' b'))) =
      .ok p.program at compiled
  obtain ⟨a', _, rest⟩ := NumberStorageProof.bind_returned compiled
  obtain ⟨b', _, packed⟩ := NumberStorageProof.bind_returned rest
  have program := (Result.ok_injective packed).symm
  let s := start i ctx n
  have raw : evaluate.answer.observed poll s p.program =
      .ok (.Err (.Runtime .Cancelled), s) := by
    rw [program, evaluate.answer.observed_start, start_machine, start_budget]
    simp only [Std.bind_ok]
    rw [run_next.answer.observed_next]
    simp only [step.observed, ExactStack.binaryProgram, machineAt, cast_zero, Std.lift, Std.bind_ok,
      vec_index, show (0#usize).val = 0 by scalar_tac, List.getElem?_cons_zero,
      LinearExactExtract.eval.state.StepBudget.spend_step.observed, show poll s.context = .ok true from check, ite_true,
      Std.uncurry_apply_pair, ExactStack.refusal_cancelled, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from,
      bind_tc_ok]
  exact (returned take poll p i ctx n cost).2.2.2 (StackDelivery.stopped raw)

open ExactStack (lowering binaryProgram)
open BinaryExtract.eval (operate_binary)
open OperandCall.value (Value)
open PowerDiagnostics (numeric)
open RestatementView (IsNarrow WideCopyValue Run WideNewValue StoreReturnsFor ValidSlots newWide cloneWide)
open feelite.number (NumberStorage WideNumber WideSlots Repr)
open feelite.diagnostic (Diagnostic)
open private Feelite.NumberStorageProof.read_slot Feelite.NumberStorageProof.next_index from NumberStorageProof

private theorem literal_copy_returned (a a' : Number)
    (copy : LinearExactExtract.number.Number.Insts.CoreCloneClone.clone a = .ok a')
    (content : IsNarrow a ∨ WideCopyValue) :
    LinearExactExtract.number.Number.Insts.CoreCloneClone.clone a = .ok a := by
  cases a with
  | Narrow a => exact ExactStack.copy (.Narrow a)
  | Wide a =>
    have same := (ExactStack.copy (.Wide a) (content.resolve_left (fun h => h))).1 a' copy
    rwa [same] at copy

private theorem literal_division {p : Program} {e l r : Expr} {a b : Number}
    (compiled : LinearProgram.lower e = .ok p.program)
    (root : e.kind = .Binary .Divide l r) (lhs : l.kind = .Number a)
    (rhs : r.kind = .Number b) (copies : WideCopyValue ∨ IsNarrow a ∧ IsNarrow b) :
    p.program = binaryProgram e.span .Divide (toStr "/") a b ∧
      LinearExactExtract.number.Number.Insts.CoreCloneClone.clone a = .ok a ∧
      LinearExactExtract.number.Number.Insts.CoreCloneClone.clone b = .ok b := by
  rw [lowering e l r .Divide (toStr "/") a b root lhs rhs rfl] at compiled
  let clone := LinearExactExtract.number.Number.Insts.CoreCloneClone.clone
  change Std.bind (clone a) (fun a' =>
    Std.bind (clone b) (fun b' => .ok (binaryProgram e.span .Divide (toStr "/") a' b'))) = .ok p.program at compiled
  obtain ⟨a', left, remaining⟩ := NumberStorageProof.bind_returned compiled
  obtain ⟨b', right, packed⟩ := NumberStorageProof.bind_returned remaining
  have sameA := literal_copy_returned a a' left (copies.elim Or.inr (fun h => Or.inl h.1))
  have sameB := literal_copy_returned b b' right (copies.elim Or.inr (fun h => Or.inl h.2))
  have ea := Result.ok_injective (left.symm.trans sameA)
  have eb := Result.ok_injective (right.symm.trans sameB)
  exact ⟨by simpa only [ea, eb] using (Result.ok_injective packed).symm, sameA, sameB⟩

theorem rejected_division (take : ProgramTake) (p : Program) (i : Inputs p)
    (ctx : EvaluationContext) (n : Usize) (cost : MAX_OPERATION_UNITS = .ok n)
    {e l r : Expr} {a b : Number} (poll : Polls)
    (compiled : LinearProgram.lower e = .ok p.program)
    (root : e.kind = .Binary .Divide l r) (lhs : l.kind = .Number a)
    (rhs : r.kind = .Number b) (entered : poll ctx = .ok false)
    (copies : WideCopyValue ∨ IsNarrow a ∧ IsNarrow b)
    (code message : Str)
    (rejected : operate_binary (start i ctx n) p.program.origin.span .Divide (.Number a) (.Number b) =
      .ok (.Err (numeric p.program.origin.span (toStr "/") code message), start i ctx n)) :
    ∃ d, ProgramProof.Reports d (toStr "/") i.source.source_id p.program.origin.span code ∧
      Program.evaluate_with_context.observed poll p none ctx = .ok (.Ok (.NullWithError d)) := by
  obtain ⟨layout, left, right⟩ := literal_division compiled root lhs rhs copies
  have span : p.program.origin.span = e.span := by rw [layout]; rfl
  have step : evaluate.answer.observed poll (start i ctx n) p.program =
      .ok (.Err (numeric p.program.origin.span (toStr "/") code message), start i ctx n) := by
    conv => lhs; rw [layout, ExactStack.compute_copied poll _ _ _ _ _ _ entered left right, ← span]
    exact rejected
  have result := (StackDelivery.failed step).1
  let raw : Diagnostic :=
    ⟨p.program.origin.span, .Borrowed code, toStr "/", message, none, toStr "DMN-1.6/numeric-semantics"⟩
  have inner : OutcomeCall.eval.evaluate_host_aware_from_state.observed poll (start i ctx n) p.program =
      .ok (.Ok (.NullWithError raw)) := by
    simpa [OutcomeDelivery.withError, start, ProgramProof.initial, raw] using result
  exact ⟨ProgramProof.mark i.source.source_id raw, ⟨rfl, rfl, rfl, rfl⟩, (returned take poll p i ctx n cost).2.1 _ inner⟩

private def firstSlot (value : RestatementView.Pointer) : WideSlots :=
  ⟨Array.make 8#usize (some value :: List.replicate 7 none), 1#usize⟩

private theorem first_store_body (w : WideNumber) :
    NumberStorage.place (.Wide w) ProgramProof.emptyWideSlots = (do
      let ptr ← newWide w
      let retained ← cloneWide ptr
      .ok (Repr.Wide ptr, firstSlot retained)) := by
  have count : Slice.len ProgramProof.emptyWideSlots.slots.to_slice = 8#usize := rfl
  have atEmpty : Array.index_mut_usize ProgramProof.emptyWideSlots.slots 0#usize = .ok (none, ProgramProof.emptyWideSlots.slots.set 0#usize) := Feelite.NumberStorageProof.read_slot _ _ rfl
  have clear : ProgramProof.emptyWideSlots.slots.set 0#usize none = ProgramProof.emptyWideSlots.slots := rfl
  obtain ⟨inc, next, advance, wrap, nextVal⟩ :=
    Feelite.NumberStorageProof.next_index 0#usize (by decide)
  have nextOne : next = 1#usize := by
    apply UScalar.eq_of_val_eq
    simpa using nextVal
  subst next
  have fits : 0#usize < 8#usize := by decide
  have write (p : RestatementView.Pointer) :
      Array.update ProgramProof.emptyWideSlots.slots 0#usize (some p) = .ok (firstSlot p).slots := rfl
  unfold NumberStorage.place WideSlots.store
  simp only [Std.lift, Std.bind_ok, count, show ProgramProof.emptyWideSlots.next = 0#usize from rfl]
  rw [WideSlots.store_loop, Std.loop.eq_1]
  simp only [WideSlots.store_loop.body, atEmpty, Std.bind_ok, advance, wrap, massert, fits,
    ite_true, clear, write, Std.uncurry_apply_pair, Std.bind_assoc]
  rfl

theorem first_store (w : WideNumber) (newValue : WideNewValue) (copyValue : WideCopyValue) :
    Run (StoreReturnsFor w) (NumberStorage.place (.Wide w) ProgramProof.emptyWideSlots)
      (fun (n, slots) => n = .Wide ⟨w⟩ ∧ ValidSlots slots) := by
  rw [first_store_body]
  constructor
  · intro result returned
    obtain ⟨p, created, copied⟩ := NumberStorageProof.bind_returned
      (by simpa only [bind_tc_eq] using returned)
    obtain ⟨q, shared, output⟩ := NumberStorageProof.bind_returned
      (by simpa only [bind_tc_eq] using copied)
    cases newValue _ _ created
    cases copyValue _ _ shared
    cases Result.ok_injective output
    refine ⟨rfl, ?_⟩
    change (1#usize).val < 8
    decide
  · rintro ⟨⟨p, created⟩, ⟨q, copied⟩⟩
    cases newValue _ _ created
    refine ⟨(.Wide ⟨w⟩, firstSlot q), ?_⟩
    change Std.bind (newWide w) (fun ptr =>
      Std.bind (cloneWide ptr) (fun retained => .ok (Repr.Wide ptr, firstSlot retained))) = _
    simp only [created, copied, Std.bind_ok]

open RestatementView (stored WideReads SelectsNarrow toFixed)
open BoundaryDivisionProof (fitsQuotient)
open DecimalStorage (Fits)
open private Feelite.BoundaryCommon.rational_eq_value from BoundaryCommon

def ProgramResult (p : Program) (i : Inputs p) (a b : Number)
    (accept : Number → Prop) (reject : feelite.diagnostic.Diagnostic → Prop) : Prop :=
  let op := toStr "/"
  let id := i.source.source_id
  let span := p.program.origin.span
  let kind := mode p
  let q := RestatementView.value (stored a).1 / RestatementView.value (stored b).1
  (RestatementView.value (stored b).1 = 0 → ∃ d, Reports d op id span (toStr "DIVISION_BY_ZERO") ∧ reject d) ∧
  (RestatementView.value (stored b).1 ≠ 0 → kind = .Exact → ¬ Terminating q →
    ∃ d, Reports d op id span (toStr "INVALID_NUMBER") ∧ reject d) ∧
  (RestatementView.value (stored b).1 ≠ 0 → (kind = .Exact → Terminating q) →
    ∃ r, Quotient kind q r ∧
      (fitsQuotient kind q r → ((Fits 38 r → ∃ n v, stored n = v ∧ RestatementView.value v.1 = r ∧ BoundarySpec.Classified v ∧ v.2 = .Ok () ∧ accept n) ∧
        (¬ Fits 38 r → ∃ d, OutsideRange r d op id span ∧ reject d))) ∧
      (¬ fitsQuotient kind q r → ∃ d, RangeReport d op id span .Overflow ∧ reject d))

private theorem programResult_iff {p i a b accept reject} :
    ProgramResult p i a b accept reject ↔ ResultFor i.source.source_id p.program.origin.span (mode p) a b accept reject := by
  unfold ProgramResult ResultFor ResultAt
  simp only [BoundarySpec.value, BoundaryFinalStatementTypes.storage_value_eq]
  constructor <;> intro result
  all_goals
    refine ⟨result.1, result.2.1, ?_⟩
    intro nonzero finite
    obtain ⟨r, value, inside, outside⟩ := result.2.2 nonzero finite
    refine ⟨r, value, ?_, outside⟩
    intro fit
    refine ⟨?_, (inside fit).2⟩
    intro publicFit
  · obtain ⟨n, v, rfl, value, classified, tag, accepted⟩ := (inside fit).1 publicFit
    exact ⟨n, ⟨value, classified⟩, tag, accepted⟩
  · obtain ⟨n, ⟨value, classified⟩, tag, accepted⟩ := (inside fit).1 publicFit
    exact ⟨n, stored n, rfl, value, classified, tag, accepted⟩

def QuotientReturns (p : Program) (a b : Number) : Prop :=
  ExactStack.constantReturns p.program.constants.val 0 ∧ ExactStack.constantReturns p.program.constants.val 1 ∧
    ∀ d, BinaryArithmetic.divisionKernel (mode p) a b = .ok (.Ok d) →
      SelectsNarrow (toFixed d) ∨
        (∀ w, SumBoundary.storageChoice d = .ok (some (.Wide w)) → StoreReturnsFor w)

def Checks.observed : Prop :=
  ProgramProof.SlotsTake →
  feelite.Feelite.DivisionCorePremises.Contracts →
  NumberStorageSpec.ExactStoreContracts DecimalClassificationProved.Calls →
  Text → Projection →
  ∀ (p : Program) (i : Inputs p) (ctx : EvaluationContext)
    (e l r : Expr) (a b : Number) (poll : Polls) (reply : Bool),
    (scaleOf p.environment).val ≤ 38 →
    LinearProgram.lower e = .ok p.program →
    e.kind = .Binary .Divide l r → l.kind = .Number a → r.kind = .Number b →
    poll ctx = .ok reply →
    let out := Program.evaluate_with_context.observed poll p none ctx
    match reply with
    | false =>
      (WideReads ∨ IsNarrow a ∧ IsNarrow b) → (WideCopyValue ∨ IsNarrow a ∧ IsNarrow b) →
      (∀ d, Feelite.BinaryArithmetic.divisionKernel (mode p) a b = .ok (.Ok d) →
        ¬ SelectsNarrow (toFixed d) → WideNewValue ∧ WideCopyValue ∧ WideReads) →
        ProgramResult p i a b
          (fun n => Run (QuotientReturns p a b) out (· = .Ok (.Value (.Number n))))
          (fun d => Run (QuotientReturns p a b) out (· = .Ok (.NullWithError d)))
    | true => out = .ok (.Err .Cancelled)

def Checks.context : Prop :=
  ProgramProof.SlotsTake →
  feelite.Feelite.DivisionCorePremises.Contracts →
  NumberStorageSpec.ExactStoreContracts DecimalClassificationProved.Calls →
  Text → Projection →
  ∀ (p : Program) (i : Inputs p) (ctx : EvaluationContext) (reply : Bool)
    (e l r : Expr) (a b : Number),
    (scaleOf p.environment).val ≤ 38 →
    LinearProgram.lower e = .ok p.program →
    e.kind = .Binary .Divide l r → l.kind = .Number a → r.kind = .Number b →
    EvaluationContext.is_cancelled ctx = .ok reply →
    let out := Program.evaluate_with_context p none ctx
    match reply with
    | false =>
      (WideReads ∨ IsNarrow a ∧ IsNarrow b) → (WideCopyValue ∨ IsNarrow a ∧ IsNarrow b) →
      (∀ d, Feelite.BinaryArithmetic.divisionKernel (mode p) a b = .ok (.Ok d) →
        ¬ SelectsNarrow (toFixed d) → WideNewValue ∧ WideCopyValue ∧ WideReads) →
        ProgramResult p i a b
          (fun n => Run (QuotientReturns p a b) out (· = .Ok (.Value (.Number n))))
          (fun d => Run (QuotientReturns p a b) out (· = .Ok (.NullWithError d)))
    | true => out = .ok (.Err .Cancelled)

def Checks.basic : Prop :=
  ProgramProof.SlotsTake →
  feelite.Feelite.DivisionCorePremises.Contracts →
  NumberStorageSpec.ExactStoreContracts DecimalClassificationProved.Calls →
  Text → Projection →
  Unset → Viewed (none : Option CancellationSignal) → (∃ a, DefaultStorage = .ok a) →
  ∀ (p : Program) (i : Inputs p) (e l r : Expr) (a b : Number),
    (scaleOf p.environment).val ≤ 38 →
    LinearProgram.lower e = .ok p.program →
    e.kind = .Binary .Divide l r → l.kind = .Number a → r.kind = .Number b →
    (WideReads ∨ IsNarrow a ∧ IsNarrow b) → (WideCopyValue ∨ IsNarrow a ∧ IsNarrow b) →
    (∀ d, Feelite.BinaryArithmetic.divisionKernel (mode p) a b = .ok (.Ok d) →
      ¬ SelectsNarrow (toFixed d) → WideNewValue ∧ WideCopyValue ∧ WideReads) →
    ProgramResult p i a b
      (fun n => Run (QuotientReturns p a b) (Program.evaluate p) (· = .Ok (.Value (.Number n))) ∧
        Run (QuotientReturns p a b) (Program.evaluate_value p) (· = .Ok (.Number n)))
      (fun d => Run (QuotientReturns p a b) (Program.evaluate p) (· = .Ok (.NullWithError d)) ∧
        Run (QuotientReturns p a b) (Program.evaluate_value p) (· = .Err (.Diagnostic d)))

def Checks.observedFromWords : Prop :=
  ProgramProof.SlotsTake →
  DivisionStorage.Core.Calls →
  Text → Projection → NumberStorageSpec.ExactStoreContracts DecimalClassificationProved.Calls →
  ∀ (p : Program) (i : Inputs p) (ctx : EvaluationContext)
    (e l r : Expr) (a b : Number) (poll : Polls) (reply : Bool),
    (scaleOf p.environment).val ≤ 38 →
    LinearProgram.lower e = .ok p.program →
    e.kind = .Binary .Divide l r → l.kind = .Number a → r.kind = .Number b →
    poll ctx = .ok reply →
    let out := Program.evaluate_with_context.observed poll p none ctx
    match reply with
    | false =>
      (WideReads ∨ IsNarrow a ∧ IsNarrow b) → (WideCopyValue ∨ IsNarrow a ∧ IsNarrow b) →
      (∀ d, Feelite.BinaryArithmetic.divisionKernel (mode p) a b = .ok (.Ok d) →
        ¬ SelectsNarrow (toFixed d) → WideNewValue ∧ WideCopyValue ∧ WideReads) →
        ProgramResult p i a b
          (fun n => Run (QuotientReturns p a b) out (· = .Ok (.Value (.Number n))))
          (fun d => Run (QuotientReturns p a b) out (· = .Ok (.NullWithError d)))
    | true => out = .ok (.Err .Cancelled)

def Checks.contextFromWords : Prop :=
  ProgramProof.SlotsTake →
  DivisionStorage.Core.Calls →
  Text → Projection → NumberStorageSpec.ExactStoreContracts DecimalClassificationProved.Calls →
  ∀ (p : Program) (i : Inputs p) (ctx : EvaluationContext) (reply : Bool)
    (e l r : Expr) (a b : Number),
    (scaleOf p.environment).val ≤ 38 →
    LinearProgram.lower e = .ok p.program →
    e.kind = .Binary .Divide l r → l.kind = .Number a → r.kind = .Number b →
    EvaluationContext.is_cancelled ctx = .ok reply →
    let out := Program.evaluate_with_context p none ctx
    match reply with
    | false =>
      (WideReads ∨ IsNarrow a ∧ IsNarrow b) → (WideCopyValue ∨ IsNarrow a ∧ IsNarrow b) →
      (∀ d, Feelite.BinaryArithmetic.divisionKernel (mode p) a b = .ok (.Ok d) →
        ¬ SelectsNarrow (toFixed d) → WideNewValue ∧ WideCopyValue ∧ WideReads) →
        ProgramResult p i a b
          (fun n => Run (QuotientReturns p a b) out (· = .Ok (.Value (.Number n))))
          (fun d => Run (QuotientReturns p a b) out (· = .Ok (.NullWithError d)))
    | true => out = .ok (.Err .Cancelled)

def Checks.basicFromWords : Prop :=
  ProgramProof.SlotsTake →
  DivisionStorage.Core.Calls →
  Text → Projection → NumberStorageSpec.ExactStoreContracts DecimalClassificationProved.Calls →
  Unset → Viewed (none : Option CancellationSignal) → (∃ a, DefaultStorage = .ok a) →
  ∀ (p : Program) (i : Inputs p) (e l r : Expr) (a b : Number),
    (scaleOf p.environment).val ≤ 38 →
    LinearProgram.lower e = .ok p.program →
    e.kind = .Binary .Divide l r → l.kind = .Number a → r.kind = .Number b →
    (WideReads ∨ IsNarrow a ∧ IsNarrow b) → (WideCopyValue ∨ IsNarrow a ∧ IsNarrow b) →
    (∀ d, Feelite.BinaryArithmetic.divisionKernel (mode p) a b = .ok (.Ok d) →
      ¬ SelectsNarrow (toFixed d) → WideNewValue ∧ WideCopyValue ∧ WideReads) →
    ProgramResult p i a b
      (fun n => Run (QuotientReturns p a b) (Program.evaluate p) (· = .Ok (.Value (.Number n))) ∧
        Run (QuotientReturns p a b) (Program.evaluate_value p) (· = .Ok (.Number n)))
      (fun d => Run (QuotientReturns p a b) (Program.evaluate p) (· = .Ok (.NullWithError d)) ∧
        Run (QuotientReturns p a b) (Program.evaluate_value p) (· = .Err (.Diagnostic d)))

private theorem ResultAt.map {op id span k a b accept reject accept' reject'}
    (h : ResultAt op id span k a b accept reject)
    (yes : ∀ n, accept n → accept' n) (no : ∀ d, reject d → reject' d) :
    ResultAt op id span k a b accept' reject' := by
  refine ⟨?_, ?_, ?_⟩
  · intro zero
    obtain ⟨d, report, rejected⟩ := h.1 zero
    exact ⟨d, report, no d rejected⟩
  · intro nz exactMode infinite
    obtain ⟨d, report, rejected⟩ := h.2.1 nz exactMode infinite
    exact ⟨d, report, no d rejected⟩
  · intro nz finite
    obtain ⟨r, quotient, pub, overflow⟩ := h.2.2 nz finite
    refine ⟨r, quotient, ?_, ?_⟩
    · intro fits
      have result := pub fits
      constructor
      · intro small
        obtain ⟨n, holds, tag, accepted⟩ := result.1 small
        exact ⟨n, holds, tag, yes n accepted⟩
      · intro large
        obtain ⟨d, report, rejected⟩ := result.2 large
        exact ⟨d, report, no d rejected⟩
    · intro large
      obtain ⟨d, fields, rejected⟩ := overflow large
      exact ⟨d, fields, no d rejected⟩

private theorem wide_of_selected {d : feelite.feelite_decnum.fixed_exact.normalized.ExactDecimal}
    {w : WideNumber} (storage : NumberStorageSpec.ExactStoreContracts DecimalClassificationProved.Calls)
    (wide : SumBoundary.storageChoice d = .ok (some (.Wide w))) :
    ¬ SelectsNarrow (toFixed d) := by
  let f := toFixed d
  have same : DecimalStoredNumber.rational f = RestatementView.value f :=
    Feelite.BoundaryCommon.rational_eq_value f
  have c := storage.1 f
  have rules : PublicClassificationPremises.StorageContracts PublicClassificationPremises.Contracts (Fits 76 (DecimalStoredNumber.rational f)) :=
    ⟨c.classification.contracts, fun h => c.exponent (same ▸ h), c.branch, c.fromResidual⟩
  obtain ⟨tag, _, _, selected, rejected⟩ := DecimalStoredNumber.storage_selected f rules
  have choice : SumBoundary.storageChoice d = feelite.number.decimal_text.stored_number f :=
    DecimalStoredNumber.stored_exact_eq d rules.classification
  by_cases fit : Fits 76 (DecimalStoredNumber.rational f)
  · obtain ⟨repr, run, _, selection⟩ := selected fit
    have equal : repr = .Wide w := Option.some.inj (Result.ok_injective ((choice.trans run).symm.trans wide))
    subst repr
    obtain ⟨actual, returned, _, _, narrow⟩ := NumberStorageProof.selected (rules.exponent fit) f tag
    rw [Result.ok_injective (returned.symm.trans selection)] at narrow
    exact fun fits => by obtain ⟨_, h⟩ := narrow.mp fits; cases h
  · rw [choice, rejected fit] at wide
    cases Result.ok_injective wide

private theorem stored_quotient_witness {r : ℚ} (fit : Fits 76 r)
    (exponent : PublicClassificationSpec.I64ToI32Contract) :
    ∃ n : Number, Holds (stored n) r := by
  obtain ⟨d, computed, _⟩ :=
    feelite.Feelite.ExactDecimalArithmeticCanonical.canonical_exists (DecimalStorage.capacity fit)
  let tag := PublicClassificationProof.orderedClassification 38
    (PublicClassificationSpec.decimalDigits (PublicClassificationSpec.coefficientValue d.coefficient) d.exponent.val)
  refine ⟨RestatementView.encode (d, tag), ?_⟩
  rw [NumberStorageProof.encoded_fields exponent]
  rw [BoundaryArithmeticProof.value_eq] at computed
  exact ⟨computed, PublicClassificationProof.checked_public (PublicClassificationProof.orderedClassification_checked _ _)⟩

private theorem complete (take : ProgramTake) (division : feelite.Feelite.DivisionCorePremises.Contracts)
    (storage : NumberStorageSpec.ExactStoreContracts DecimalClassificationProved.Calls)
    (text : Text) (projection : Projection)
    (p : Program) (i : Inputs p) (ctx : EvaluationContext) (n : Usize)
    (cost : MAX_OPERATION_UNITS = .ok n) (poll : Polls)
    {e l r : Expr} {a b : Number} (scale : (scaleOf p.environment).val ≤ 38)
    (compiled : LinearProgram.lower e = .ok p.program)
    (root : e.kind = .Binary .Divide l r) (lhs : l.kind = .Number a) (rhs : r.kind = .Number b)
    (entered : poll ctx = .ok false)
    (reads : WideReads ∨ IsNarrow a ∧ IsNarrow b)
    (copies : WideCopyValue ∨ IsNarrow a ∧ IsNarrow b)
    (content : ∀ d, BinaryArithmetic.divisionKernel (mode p) a b = .ok (.Ok d) →
      ¬ SelectsNarrow (toFixed d) → WideNewValue ∧ WideCopyValue ∧ WideReads) :
    let out := Program.evaluate_with_context.observed poll p none ctx
    ProgramResult p i a b
      (fun m => Run (QuotientReturns p a b) out (· = .Ok (.Value (.Number m))))
      (fun d => Run (QuotientReturns p a b) out (· = .Ok (.NullWithError d))) := by
  let out := Program.evaluate_with_context.observed poll p none ctx
  let op := toStr "/"
  let span := p.program.origin.span
  let id := i.source.source_id
  apply programResult_iff.mpr
  obtain ⟨zero, zeroValue, _⟩ := feelite.Feelite.ExactDecimalArithmeticCanonical.canonical_exists
    (DecimalStorage.capacity (DecimalStorage.zero 76))
  rw [BoundaryArithmeticProof.value_eq, ← BoundaryFinalStatementTypes.storage_value_eq] at zeroValue
  let c := storage.1 zero
  have digits : PublicClassificationPremises.StorageContracts DecimalClassificationProved.Calls True :=
    ⟨c.classification, fun _ => c.exponent (zeroValue.symm ▸ DecimalStorage.zero 76), c.branch, c.fromResidual⟩
  have input : IsNarrow a ∧ IsNarrow b ∨ WideReads ∧ WideCopyValue := by
    rcases reads with read | narrow
    · rcases copies with copied | narrow
      · exact .inr ⟨read, copied⟩
      · exact .inl narrow
    · exact .inl narrow
  have output := result take division digits text projection p i ctx n cost e l r a b poll
    scale compiled root lhs rhs entered input
    (fun d checked => ⟨storage.2, fun w wide =>
      let h := content d checked (wide_of_selected storage wide)
      ⟨h.1, h.2.1⟩⟩)
    (fun d _ checked wide => (content d checked (wide_of_selected storage wide)).2.2)
  have returns (h : QuotientReturns p a b) : ∃ answer, out = .ok answer := by
    apply output.2
    refine ⟨h.1, h.2.1, ?_⟩
    intro d checked w choice
    rcases h.2.2 d checked with narrow | returning
    · exact (wide_of_selected storage choice narrow).elim
    · have back := returning w choice
      exact ⟨back.2, fun _ => back.1⟩
  by_cases returned : ∃ answer, out = .ok answer
  · obtain ⟨answer, ran⟩ := returned
    have observed : Full p i a b (.ok answer) := output.1 answer ran
    have narrowRun {expected} (h : (.ok answer : StackDelivery.Returned) = .ok expected) :
        Run (QuotientReturns p a b) out (· = expected) := by
      exact ⟨fun _ equal => Result.ok_injective (equal.symm.trans (ran.trans h)), fun _ => ⟨_, ran⟩⟩
    exact ResultAt.map observed (fun _ => narrowRun) (fun _ => narrowRun)
  have unreachable {expected} : Run (QuotientReturns p a b) out (· = expected) :=
    ⟨fun response ran => (returned ⟨response, ran⟩).elim, fun h => (returned (returns h)).elim⟩
  let report (code msg : Str) := fault op id span code msg
  have fields (code msg : Str) : Reports (report code msg) op id span code := ⟨rfl, rfl, rfl, rfl⟩
  refine ⟨?_, ?_, ?_⟩
  · intro zeroDivisor
    have run := BinaryArithmetic.division_by_zero digits.classification.search text
      (start i ctx n) span a b zeroDivisor reads
    obtain ⟨_, _, ran⟩ := rejected_division take p i ctx n cost poll compiled root lhs rhs
      entered copies _ _ run
    exact (returned ⟨_, ran⟩).elim
  · intro nonzero modeExact infinite
    have run := BinaryArithmetic.nonterminating digits.classification.search text division
      (start i ctx n) span a b modeExact nonzero infinite reads
    obtain ⟨_, _, ran⟩ := rejected_division take p i ctx n cost poll compiled root lhs rhs
      entered copies _ _ run
    exact (returned ⟨_, ran⟩).elim
  intro nz finite
  obtain ⟨q, quotient⟩ := DivisionPrecision.quotient_exists (mode p) (value (stored a) / value (stored b)) finite
  refine ⟨q, quotient, ?_, ?_⟩
  · intro fits
    obtain ⟨m, holds⟩ := stored_quotient_witness fits.1 (digits.exponent trivial)
    constructor
    · intro publicFits
      exact ⟨m, holds, (ExactStack.classifies holds).mpr publicFits, unreachable⟩
    · intro publicOverflow
      have classification := ExactStack.classifies holds
      cases tag : (stored m).2 with
      | Ok u =>
        cases u
        exact (publicOverflow (classification.mp tag)).elim
      | Err why =>
        let d := report (toStr "NUMBER_OVERFLOW") (ExactStack.reason why)
        exact ⟨d, ⟨why, tag ▸ ExactStack.allowed holds, (fields _ _).range rfl⟩, unreachable⟩
  · intro _
    exact ⟨_, (fields (toStr "NUMBER_OVERFLOW") (ExactStack.reason .Overflow)).range rfl, unreachable⟩

theorem observed : Checks.observed := by
  intro take division storage text projection p i ctx e l r a b poll reply scale compiled root lhs rhs check
  obtain ⟨n, cost⟩ := units
  cases reply with
  | true => exact cancelled_before_operands (ProgramProof.program_take_of_slots take) p i ctx n cost e l r a b poll compiled root lhs rhs check
  | false => exact complete (ProgramProof.program_take_of_slots take) division storage text projection p i ctx n cost poll scale compiled root lhs rhs check

theorem context : Checks.context := by
  intro take division storage text projection p i ctx reply e l r a b scale compiled root lhs rhs check
  have run := observed take division storage text projection p i ctx e l r a b Polls.fixed
    reply scale compiled root lhs rhs check
  rw [fixed_program] at run
  exact run

private theorem project_run {p : Program} {ret : Prop}
    {r : core.result.Result OutcomeCall.outcome.EvaluationOutcome feelite.outcome.RuntimeFailure}
    {short : core.result.Result Value ProgramExtract.outcome.ValueEvaluationError}
    (h : Run ret (Program.evaluate p) (· = r))
    (projects : Program.evaluate p = .ok r → Program.evaluate_value p = .ok short) :
    Run ret (Program.evaluate_value p) (· = short) := by
  constructor
  · intro result ok
    have bound := ok
    unfold Program.evaluate_value at bound
    obtain ⟨out, done, _⟩ := NumberStorageProof.bind_returned (by simpa only [bind_tc_eq] using bound)
    cases h.1 out done
    exact Result.ok_injective (ok.symm.trans (projects done))
  · intro bounded
    obtain ⟨out, done⟩ := h.2 bounded
    cases h.1 out done
    exact ⟨short, projects done⟩

theorem basic : Checks.basic := by
  intro take division storage text projection unset viewed heap p i e l r a b scale compiled root lhs rhs
    reads copies content
  obtain ⟨ctx, created, _, check⟩ := fresh unset viewed heap
  have answer := context take division storage text projection p i ctx false e l r a b
    scale compiled root lhs rhs check reads copies content
  have evaluated : Program.evaluate p = Program.evaluate_with_context p none ctx := by
    simp only [Program.evaluate, created, Std.bind_ok]
  rw [← evaluated] at answer
  apply programResult_iff.mpr
  exact ResultAt.map (programResult_iff.mp answer)
    (fun m h => ⟨h, project_run h ((value_only p).1 (.Number m))⟩)
    (fun d h => ⟨h, project_run h ((value_only p).2.1 d)⟩)

theorem observedFromWords : Checks.observedFromWords :=
  fun take c text projection storage => observed take (DivisionStorage.Core.contracts c) storage text projection

theorem contextFromWords : Checks.contextFromWords :=
  fun take c text projection storage => context take (DivisionStorage.Core.contracts c) storage text projection

theorem basicFromWords : Checks.basicFromWords :=
  fun take c text projection storage => basic take (DivisionStorage.Core.contracts c) storage text projection

end
end Feelite.ProgramDivision

#print axioms Feelite.ProgramDivision.observedFromWords
#print axioms Feelite.ProgramDivision.contextFromWords
#print axioms Feelite.ProgramDivision.basicFromWords
