import CProgramEntry
import PowerComputation
import ProgramInvalid
import StackDelivery
import RangeDiagnostic
import ExactStack

namespace Feelite.ProgramPower

open Aeneas Aeneas.Std
open BoundarySpec DecimalStorage
open PowerBudgetExtract (Polls)
open PowerOperation (DomainRejection)
open feelite.eval.numeric (PowerDomainError)
open RoundedPowerDriver (Overflows)
open PowerCompletion (Correct NoWide PowerRead PowerReturns)
local notation "cloneNumber" => LinearExactExtract.number.Number.Insts.CoreCloneClone.clone
open OutcomeCall.«syntax».ast (Expr)
open ProgramExtract
open program (Program)
open environment (EvaluationLimits)
open evaluation_context (EvaluationContext)
open ProgramProof
open ProgramProof (SlotsTake)
open CProgramEntry (ConstantReturns)
open LinearExactExtract.eval.linear (LinearProgram)
open RestatementView (stored IsNarrow ValidSlots StoreValue WideReads WideCopyValue CloneReturns Run)

noncomputable section

/-- The code that reports each rejected pair of operands. -/
def rejectionCode : PowerDomainError → Str
  | .InvalidExponent => toStr "INVALID_ARGUMENT"
  | .ZeroNegative => toStr "DIVISION_BY_ZERO"
  | .ZeroZero => toStr "SUBSET_UNSUPPORTED"

def Rejected (id : Label) (span : Span) (err : PowerDomainError) (out : Returned) : Prop :=
  ∃ d, Reports d (toStr "**") id span (rejectionCode err) ∧
    out = match err with
      | .ZeroZero => .ok (.Ok (.Invalid noWarnings d))
      | .InvalidExponent | .ZeroNegative => .ok (.Ok (.NullWithError d))

def Full (p : Program) (i : Inputs p) (limits : EvaluationLimits) (a b : Number) (out : Returned) : Prop :=
  let id := i.source.source_id
  let span := p.program.origin.span
  let scale := scaleOf p.environment
  ∃ e, (∃ left slots slots' a' b',
      ProgramExtract.number.WideSlots.Insts.CoreDefaultDefault.default = .ok slots ∧ ValidSlots slots ∧
      cloneNumber a = .ok a' ∧ cloneNumber b = .ok b' ∧
      LinkedPower.operate slots (fun _ => false) span (some a') (some b') scale limits.data_units =
        .ok ((e, left), slots') ∧ ValidSlots slots') ∧
    Correct (fun _ => false) span (some a) (some b) scale e ∧
    match e with
    | .value (some n) =>
      ∃ v, RestatementView.stored n = v ∧
        (Fits 38 (value v) → v.2 = .Ok () ∧
          feelite.number.Number.public_domain n = .ok (.Ok ()) ∧
          out = .ok (.Ok (.Value (.Number n)))) ∧
        (¬ Fits 38 (value v) → ∃ d, OutsideRange (value v) d (toStr "**") id span ∧
          out = .ok (.Ok (.NullWithError d)))
    | .failure _ =>
      (∃ err, DomainRejection (some a) (some b) err ∧ Rejected id span err out) ∨
      (∃ (x y : RestatementView.StoredValue) (k : ℤ), RestatementView.stored a = x ∧ RestatementView.stored b = y ∧ value y = k ∧ |k| ≤ 999999999 ∧
        (value x ≠ 0 ∨ 0 < k) ∧ Overflows scale.val (value x ^ k) ∧
        ∃ d, RangeReport d (toStr "**") id span .Overflow ∧ out = .ok (.Ok (.NullWithError d)))
    | .limit =>
      ∃ d, Reports d (toStr "**") id span (toStr "RESOURCE_LIMIT") ∧ out = .ok (.Err (.Diagnostic d))
    | .value none | .stopped => False

def WithStep (p : Program) (i : Inputs p) (limits : EvaluationLimits)
    (a b : Number) (out : Returned) : Prop :=
  match limits.steps.checked_sub 1#usize with
  | some _ => Full p i limits a b out
  | none =>
    ∃ d, Reports d (toStr "**") i.source.source_id p.program.origin.span (toStr "RESOURCE_LIMIT") ∧
      out = .ok (.Err (.Diagnostic d))

def PowerProgramReturns (p : Program) (limits : EvaluationLimits) (a b : Number) : Prop :=
  ConstantReturns p.program.constants.val 0 ∧
  ConstantReturns p.program.constants.val 1 ∧
  ∀ slots,
    ProgramExtract.number.WideSlots.Insts.CoreDefaultDefault.default = .ok slots →
    PowerReturns slots (RestatementView.StoreReturnsAt slots) (fun _ => false) p.program.origin.span (some a) (some b)
      (scaleOf p.environment) limits.data_units

def PowerProgramContent (p : Program) (limits : EvaluationLimits) (a b : Number) : Prop :=
  ((IsNarrow a ∧ IsNarrow b) ∨ WideCopyValue) ∧
  PowerRead (some a) (some b) ∧
  ((StoreValue ∧ WideReads) ∨
    NoWide emptyWideSlots (fun _ => false) p.program.origin.span (some a) (some b)
      (scaleOf p.environment) limits.data_units)

def ResultTarget : Prop :=
  SlotsTake →
  ∀ (p : Program) (i : Inputs p) (ctx : EvaluationContext)
    (limits : EvaluationLimits), limitsOf p.environment = .ok limits →
  ∀ (e l r : Expr) (a b : Number) (polls : Polls),
    PowerScaleInputs.Selected (scaleOf p.environment) → EmptyMap p →
    LinearProgram.lower ⟨e, alloc.vec.Vec.new _⟩ = .ok p.program →
    e.kind = .Binary .Power l r → l.kind = .Number a → r.kind = .Number b →
    polls ctx = .ok false → EvaluationContext.is_cancelled ctx = .ok false →
    let out := Program.evaluate_with_context.observed polls p none ctx
    PowerProgramContent p limits a b →
    Run (PowerProgramReturns p limits a b) out (fun r => WithStep p i limits a b (.ok r))

open OperandCall.«syntax».ast (Op)
open PowerBudgetExtract.eval.state (Evaluation)
open BinaryExtract.eval (operate_binary)
open LinearExactExtract.eval.source_eval (evaluate run_next)
open OutcomeCall.eval (evaluate_host_aware_from_state)
open ExactStack (binaryProgram)

private theorem lowered_power {p : Program} {e l r : Expr} {a b : Number}
    (compiled : LinearProgram.lower ⟨e, alloc.vec.Vec.new _⟩ = .ok p.program)
    (root : e.kind = .Binary .Power l r) (lhs : l.kind = .Number a) (rhs : r.kind = .Number b) :
    ∃ a' b', cloneNumber a = .ok a' ∧ cloneNumber b = .ok b' ∧
      p.program = binaryProgram e.span .Power (toStr "**") a' b' := by
  rw [ExactStack.lowering e l r .Power (toStr "**") a b root lhs rhs rfl] at compiled
  change Std.bind (cloneNumber a) (fun a' =>
    Std.bind (cloneNumber b) (fun b' => .ok (binaryProgram e.span .Power (toStr "**") a' b'))) =
      .ok p.program at compiled
  obtain ⟨a', ha, rest⟩ := NumberStorageProof.bind_returned compiled
  obtain ⟨b', hb, code⟩ := NumberStorageProof.bind_returned rest
  exact ⟨a', b', ha, hb, (Result.ok_injective code).symm⟩

private theorem copy_input {a b : Number} (content : IsNarrow a ∨ WideCopyValue)
    (read : cloneNumber a = .ok b) : a = b := by
  cases a with
  | Narrow a => exact Result.ok_injective ((ExactStack.copy (.Narrow a)).symm.trans read)
  | Wide a =>
    exact ((ExactStack.copy (.Wide a) (content.resolve_left (fun h => h))).1 _ read).symm

open private Feelite.ExactStack.start_machine Feelite.ExactStack.start_budget
  Feelite.ExactStack.machineAt Feelite.ExactStack.cast_zero Feelite.ExactStack.vec_index from ExactStack

private theorem raw_cancelled (polls : Polls) (v : Evaluation) (steps : Usize) (span : Span) (a b : Number)
    (called : polls v.context = .ok true) :
    evaluate.answer.observed polls v (binaryProgram span .Power (toStr "**") a b) steps =
      .ok (.Err (.Runtime .Cancelled), v) := by
  rw [evaluate.answer.observed_start, Feelite.ExactStack.start_machine, Feelite.ExactStack.start_budget]
  simp only [Std.bind_ok]
  rw [run_next.answer.observed_next]
  simp only [LinearExactExtract.eval.source_eval.step.observed, binaryProgram, Feelite.ExactStack.machineAt,
    Feelite.ExactStack.cast_zero, Std.lift, Std.bind_ok, Feelite.ExactStack.vec_index, show (0#usize).val = 0 by scalar_tac,
    List.getElem?_cons_zero, LinearExactExtract.eval.state.StepBudget.spend_step.observed, called, ite_true,
    Std.uncurry_apply_pair, ExactStack.refusal_cancelled, core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from, bind_tc_ok]

theorem cancelled (take : SlotsTake) (p : Program) (i : Inputs p) (ctx : EvaluationContext)
    (limits : EvaluationLimits) (configured : limitsOf p.environment = .ok limits)
    (e l r : Expr) (a b : Number) (polls : Polls)
    (compiled : LinearProgram.lower ⟨e, alloc.vec.Vec.new _⟩ = .ok p.program)
    (root : e.kind = .Binary .Power l r) (lhs : l.kind = .Number a) (rhs : r.kind = .Number b)
    (stopped : polls ctx = .ok true) :
    Program.evaluate_with_context.observed polls p none ctx = .ok (.Err .Cancelled) := by
  obtain ⟨a', b', _, _, code⟩ := lowered_power compiled root lhs rhs
  have raw : evaluate.answer.observed polls (start i ctx limits) p.program limits.steps =
      .ok (.Err (.Runtime .Cancelled), start i ctx limits) := by
    rw [code]
    exact raw_cancelled polls _ limits.steps _ a' b' stopped
  exact (returned (program_take_of_slots take) polls p i ctx limits configured).2.2.2 (StackDelivery.stopped raw)

private theorem binary_returned_of_program (take : ProgramTake) (polls : Polls)
    (p : Program) (i : Inputs p) (ctx : EvaluationContext) (limits : EvaluationLimits)
    (configured : limitsOf p.environment = .ok limits) {answer}
    (evaluated : Program.evaluate_with_context.observed polls p none ctx = .ok answer) :
    ∃ raw, evaluate.answer.observed polls (start i ctx limits) p.program limits.steps = .ok raw := by
  have borrowed := i.borrowed
  unfold Viewed at borrowed
  simp only [Program.evaluate_with_context.observed, Program.run.observed, initial_evaluator,
    core.option.Option.map, borrowed, Std.bind_ok, Std.bind_assoc] at evaluated
  obtain ⟨⟨r, registers, slots⟩, called, _⟩ := NumberStorageProof.bind_returned evaluated
  have linked := host take polls p.program none p.environment ctx limits none i.callbacks
    configured rfl i.environment
  rw [called] at linked
  change Std.bind (.ok (r, registers, slots)) (fun (r, registers, _) => .ok (r, registers)) = _ at linked
  rw [Std.bind_ok] at linked
  obtain ⟨result, raw, _⟩ := NumberStorageProof.bind_returned linked.symm
  unfold evaluate_host_aware_from_state.observed at raw
  obtain ⟨answer, actual, _⟩ := NumberStorageProof.bind_returned raw
  exact ⟨answer, actual⟩

open feelite.eval.numeric (PowerOperands)
open feelite.number (WideSlots)
open feelite.feelite_decnum (DecimalScale)
open Aeneas.Std.ControlFlow Lean.Order
open RoundedPowerDriver (driveBeforeStorage passBeforeStorage BeforeStorage passWith settleWith spend_cases)
open private Feelite.PowerOperation.before_storage_step Feelite.PowerOperation.returned_after_stage from RoundedPowerOperationCoherence
unseal Result in
private theorem before_of_driver {slots out : WideSlots} {span : Span} {stops : ℕ → Bool}
    {ops : PowerOperands} {remaining left : Usize} {ending : RoundedPowerDriver.Ended}
    (run : LinkedPower.drive slots stops span ops remaining = .ok ((ending, left), out)) :
    ∃ report left', driveBeforeStorage PowerStageLink.stage stops ops remaining = .ok (report, left') := by
  let finish := feelite.LinkedPower.eval.numeric.finish_integer_power
  let actual := passWith finish stops span ops
  let before := passBeforeStorage PowerStageLink.stage stops ops
  let P (rec : RoundedPowerDriver.LoopState → RoundedPowerDriver.DriverResult) : Prop :=
    ∀ index rem precision slots, rec (index, rem, precision, slots) = .ok ((ending, left), out) →
      ∃ report left', loop before (index, rem, precision) = .ok (report, left')
  have adm : admissible P := by
    unfold P
    apply admissible_pi; intro index
    apply admissible_pi; intro rem
    apply admissible_pi; intro precision
    apply admissible_pi; intro slots
    apply admissible_apply (β := fun _ : RoundedPowerDriver.LoopState => RoundedPowerDriver.DriverResult) (fun _ m => m = .ok ((ending, left), out) →
      ∃ report left', loop before (index, rem, precision) = .ok (report, left'))
      (index, rem, precision, slots)
    intro chain nonempty holds returned
    exact holds _ (Aeneas.Data.Coinductive.ITree.csup_ret_mem nonempty returned) rfl
  have proof : P (loop actual) := by
    refine loop.fixpoint_induct actual P adm ?_
    intro rec ih index rem precision slots returned
    change Std.bind (passWith finish stops span ops (index, rem, precision, slots)) _ = _ at returned
    have passStep : passWith finish stops span ops (index, rem, precision, slots) =
        Std.bind (feelite.eval.numeric.PowerOperands.stage_bound ops precision)
          (Std.uncurry fun operations wide =>
            Std.bind (feelite.eval.wide_work_units wide) (fun blocks =>
              Std.bind (feelite.core.num.Usize.saturating_mul operations blocks) (fun units =>
                match RoundedPowerDriver.spend (stops index) rem units with
                | .inr ended => .ok (done ((ended, rem), slots))
                | .inl left => settleWith finish span ops index precision left slots))) := rfl
    rw [passStep, Std.bind_assoc] at returned
    obtain ⟨⟨operations, wide⟩, bound, returned⟩ := NumberStorageProof.bind_returned
      (m := feelite.eval.numeric.PowerOperands.stage_bound ops precision) returned
    simp only [Std.uncurry_apply_pair, Std.bind_assoc] at returned
    obtain ⟨blocks, wideUnits, returned⟩ := NumberStorageProof.bind_returned
      (m := feelite.eval.wide_work_units wide) returned
    obtain ⟨units, mul, returned⟩ := NumberStorageProof.bind_returned
      (m := feelite.core.num.Usize.saturating_mul operations blocks) returned
    have beforeStep := Feelite.PowerOperation.before_storage_step PowerStageLink.stage stops ops index rem precision
    rw [loop.eq_1 before (index, rem, precision)]
    change ∃ report left', Std.bind (passBeforeStorage PowerStageLink.stage stops ops (index, rem, precision)) _ = _
    rw [beforeStep]
    simp only [bound, wideUnits, mul, Std.bind_ok]
    rcases spend_cases (stops index) rem units with ⟨spent, _⟩ | ⟨spent, _⟩ | ⟨debit, spent, _, _⟩
    · simp only [spent, Std.bind_ok]
      exact ⟨_, _, rfl⟩
    · simp only [spent, Std.bind_ok]
      exact ⟨_, _, rfl⟩
    · simp only [spent, settleWith, finish, feelite.LinkedPower.eval.numeric.finish_integer_power,
        Std.bind_assoc] at returned
      obtain ⟨workspace, made, returned⟩ := NumberStorageProof.bind_returned returned
      obtain ⟨⟨report, rest⟩, stage, returned⟩ := NumberStorageProof.bind_returned returned
      simp only [spent, made, Std.bind_ok, stage]
      cases report with
      | Value c e => exact ⟨_, _, Std.bind_ok _ _⟩
      | Overflow => exact ⟨_, _, Std.bind_ok _ _⟩
      | NeedsMorePrecision =>
        simp only [Std.bind_ok, Std.uncurry_apply_pair, Std.bind_assoc] at returned
        obtain ⟨next, doubled, returned⟩ := NumberStorageProof.bind_returned
          (m := feelite.feelite_decnum.rounded_power.PowerPrecision.doubled precision) returned
        simp only [doubled, Std.bind_ok]
        exact ih (index + 1) debit next slots (by simpa only [Std.bind_ok] using returned)
  exact proof 0 remaining _ slots run

private theorem narrow_if_no_wide {slots out : WideSlots} {stops : ℕ → Bool} {span : Span}
    {a b : Option Number} {scale : DecimalScale} {remaining left : Usize} {n : Number}
    (integers : feelite.Feelite.IntegerProjectionPremises.Contracts)
    (exponents : BoundaryCallerPremises.ExponentContracts)
    (lib : BoundaryFinalStatementTypes.PowerLibraryContracts)
    (convert : PublicClassificationSpec.I64ToI32Contract)
    (hs : scale.val ≤ 38)
    (noWide : NoWide slots stops span a b scale remaining)
    (returned : LinkedPower.operate slots stops span a b scale remaining = .ok ((.value (some n), left), out)) :
    IsNarrow n := by
  unfold LinkedPower.operate PowerOperation.operateWith at returned
  obtain ⟨⟨request, preparedSlots⟩, prepared, returned⟩ := NumberStorageProof.bind_returned returned
  simp only [Std.uncurry_apply_pair] at returned
  rcases request with ((v | operands) | failure)
  · cases Result.ok_injective returned
    exact RoundedPowerKernelBridge.prepare_ready_narrow integers exponents lib hs prepared
  · have same := PowerOperation.certify_slots_eq prepared
    subst preparedSlots
    unfold PowerOperation.lifted at returned
    obtain ⟨⟨⟨ending, spent⟩, rest⟩, driver, returned⟩ :=
      NumberStorageProof.bind_returned returned
    obtain ⟨report, beforeLeft, before⟩ := before_of_driver driver
    have observed := Feelite.PowerOperation.returned_after_stage (fun _ _ _ _ => rfl) driver before
    cases report with
    | stopped =>
      cases observed
      cases Result.ok_injective returned
    | limit =>
      cases observed
      cases Result.ok_injective returned
    | stage report =>
      cases report with
      | Overflow =>
        obtain ⟨f, rfl, _⟩ := observed
        cases Result.ok_injective returned
      | NeedsMorePrecision => exact False.elim observed
      | Value c e =>
        obtain ⟨actual, rfl, fixed⟩ := observed
        cases Result.ok_injective returned
        unfold feelite.number.Number.from_fixed at fixed
        obtain ⟨v, parts, fixed⟩ := NumberStorageProof.bind_returned fixed
        have narrow := noWide operands prepared c e beforeLeft before v parts
        unfold feelite.number.Number.from_exact at fixed
        obtain ⟨classification, _, fixed⟩ := NumberStorageProof.bind_returned fixed
        obtain ⟨storage, selected, _, _, width⟩ := NumberStorageProof.selected convert v classification
        obtain ⟨low, rfl⟩ := width.mp narrow
        rw [selected, Std.bind_ok] at fixed
        cases Result.ok_injective fixed
        trivial
  · cases Result.ok_injective returned

open private Feelite.ExactStack.domain from ExactDiagnostic
open PowerBinary (limitError reports)

private theorem result_admitted (c : Contracts) (take : SlotsTake) (p : Program) (i : Inputs p)
    (ctx : EvaluationContext) (limits : EvaluationLimits) (configured : limitsOf p.environment = .ok limits)
    (e l r : Expr) (a b : Number) (polls : Polls) (scale : PowerScaleInputs.Selected (scaleOf p.environment))
    (empty : EmptyMap p) (compiled : LinearProgram.lower ⟨e, alloc.vec.Vec.new _⟩ = .ok p.program)
    (root : e.kind = .Binary .Power l r) (lhs : l.kind = .Number a) (rhs : r.kind = .Number b)
    (entered : polls ctx = .ok false) (clear : EvaluationContext.is_cancelled ctx = .ok false)
    (content : PowerProgramContent p limits a b)
    {leftSteps : Usize} (paid : limits.steps.checked_sub 1#usize = some leftSteps) :
    Run (PowerProgramReturns p limits a b) (Program.evaluate_with_context.observed polls p none ctx)
      (fun r => Full p i limits a b (.ok r)) := by
  let out := Program.evaluate_with_context.observed polls p none ctx
  let v := start i ctx limits
  let span := p.program.origin.span
  obtain ⟨copyContent, reads, publicationContent⟩ := content
  obtain ⟨a', b', cloneA, cloneB, code⟩ := lowered_power compiled root lhs rhs
  have readA : IsNarrow a ∨ WideCopyValue := copyContent.imp And.left id
  have readB : IsNarrow b ∨ WideCopyValue := copyContent.imp And.right id
  have equalA := copy_input readA cloneA
  have equalB := copy_input readB cloneB
  subst a'
  subst b'
  have left : cloneNumber a = .ok a := cloneA
  have right : cloneNumber b = .ok b := cloneB
  have spanEq : span = e.span := by
    change p.program.origin.span = e.span
    rw [code]
    rfl
  have origin : p.program.origin.operation.text p.program = .ok (toStr "**") := by rw [code]; rfl
  have noWideOrStore : NoWide v.wide_slots (fun _ => false) span (some a) (some b) v.automatic_scale limits.data_units ∨ StoreValue :=
    publicationContent.elim (fun h => Or.inr h.1) Or.inl
  have computed := compute c p i ctx limits a b scale clear reads noWideOrStore
  have initialSlots :
      ProgramExtract.number.WideSlots.Insts.CoreDefaultDefault.default = .ok v.wide_slots := rfl
  have valid : ValidSlots v.wide_slots := by
    change (0#usize).val < 8
    decide
  have executed : evaluate.answer.observed polls v p.program limits.steps =
      operate_binary v e.span .Power (.Number a) (.Number b) := by
    rw [code]
    exact ExactStack.compute_copied polls v limits.steps leftSteps e.span .Power (toStr "**") a b entered paid left right
  have rawReturned (reply) (next : Evaluation)
      (called : operate_binary v span .Power (.Number a) (.Number b) = .ok (reply, next)) :
      ∃ answer, out = .ok answer ∧ Full p i limits a b (.ok answer) := by
    obtain ⟨ending, leftUnits, ⟨correct, unused, finalSlots, run, storedSlots⟩, state, report⟩ :=
      computed.1 (reply, next) called
    have warnings : next.warnings.val = [] :=
      congrArg (fun w : Evaluation => w.warnings.val) state.1
    have raw : evaluate.answer.observed polls v p.program limits.steps = .ok (reply, next) := by
      rw [executed, ← spanEq]
      exact called
    have evidence : ∃ left slots slots' a' b',
        ProgramExtract.number.WideSlots.Insts.CoreDefaultDefault.default = .ok slots ∧ ValidSlots slots ∧
        cloneNumber a = .ok a' ∧ cloneNumber b = .ok b' ∧
        LinkedPower.operate slots (fun _ => false) span (some a') (some b') (scaleOf p.environment) limits.data_units =
          .ok ((ending, left), slots') ∧ ValidSlots slots' :=
      ⟨unused, v.wide_slots, finalSlots, a, b, initialSlots, valid, left, right, run, storedSlots⟩
    have delivered := returned (program_take_of_slots take) polls p i ctx limits configured
    cases ending with
    | value val =>
      cases val with
      | none => simp [Correct, PowerOperation.NullInputs] at correct
      | some number =>
        have classification := correct
        obtain ⟨_, _, _, _, vStored, _, _, _, _, _, observed, _, _, _, _, _, _, tag⟩ := classification
        subst vStored
        have held : Holds (stored number) (value (stored number)) := ⟨rfl, tag⟩
        have outputReads : WideReads ∨ IsNarrow number := by
          rcases publicationContent with known | narrow
          · exact Or.inl known.2
          · exact Or.inr (narrow_if_no_wide c.integers c.exponents c.powerLibrary c.classification.2
              (PowerScaleInputs.selected_bound scale) narrow run)
        change reply = .Ok (.Number number) at report
        rw [report] at raw
        by_cases fits : Fits 38 (value (stored number))
        · have classified := (ExactStack.classifies held).mpr fits
          have publishedDomain := (Feelite.ExactStack.domain number outputReads).trans (congrArg Result.ok classified)
          have allowed := (ExactOperators.publish c.projection c.text span (toStr "**") number held outputReads).1 fits
          have answer := delivered.1 _ (by
            simpa only [StackDelivery.success, warnings, List.length_nil, ↓reduceIte] using
              (StackDelivery.accepted origin raw allowed).1)
          exact ⟨_, answer, .value (some number), evidence, correct,
            _, rfl, fun _ => ⟨classified, publishedDomain, rfl⟩,
            fun impossible => (impossible fits).elim⟩
        · obtain ⟨why, _, allowed, issue⟩ :=
            ExactStack.explanation c.projection c.text span (toStr "**") number _ held fits outputReads
          have rejected := (StackDelivery.refused origin raw issue).1
          simp only [OutcomeDelivery.withError, warnings, List.length_nil, ↓reduceIte] at rejected
          have answer := delivered.2.1 _ rejected
          exact ⟨_, answer, .value (some number), evidence, correct,
            _, rfl, fun impossible => (fits impossible).elim,
            fun _ => ⟨_, ⟨why, allowed, (Reports.of_borrowed rfl).range rfl⟩, rfl⟩⟩
    | failure f =>
      change reply = .Err f at report
      rw [report] at raw
      have diagnosed := correct
      rcases diagnosed with ⟨err, domain, rfl⟩ | ⟨_, _, x, y, k, hb, he, hx, hy, integral, bound, valid, large, rfl⟩
      · cases err with
        | ZeroZero =>
          have rejected := (StackDelivery.failed raw).1
          have clean : next.warnings = noWarnings := by
            apply alloc.vec.Vec.ext
            exact warnings
          rw [clean] at rejected
          have answer := returned_invalid (ProgramProof.program_take_of_slots take) polls p i ctx limits configured empty _ rejected
          exact ⟨_, answer, .failure _, evidence, correct, Or.inl ⟨_, domain, _, Reports.of_borrowed rfl, rfl⟩⟩
        | InvalidExponent | ZeroNegative =>
          have rejected := (StackDelivery.failed raw).1
          simp only [OutcomeDelivery.withError, warnings, List.length_nil, ↓reduceIte] at rejected
          have answer := delivered.2.1 _ rejected
          exact ⟨_, answer, .failure _, evidence, correct, Or.inl ⟨_, domain, _, Reports.of_borrowed rfl, rfl⟩⟩
      · cases Option.some.inj hb
        cases Option.some.inj he
        have rejected := (StackDelivery.failed raw).1
        simp only [OutcomeDelivery.withError, warnings, List.length_nil, ↓reduceIte] at rejected
        have answer := delivered.2.1 _ rejected
        exact ⟨_, answer, .failure _, evidence, correct, Or.inr ⟨x, y, k, hx, hy, integral, bound, valid, large,
          _, (Reports.of_borrowed rfl).range rfl, rfl⟩⟩
    | limit =>
      change reply = .Err (.Failure (limitError span (toStr "**"))) at report
      rw [report] at raw
      have answer := delivered.2.2.1 _ (StackDelivery.diagnostic raw)
      exact ⟨_, answer, .limit, evidence, correct, _, Reports.of_borrowed rfl, rfl⟩
    | stopped =>
      obtain ⟨_, _, impossible⟩ := correct
      cases impossible
  constructor
  · intro answer returned
    obtain ⟨raw, done⟩ := binary_returned_of_program (program_take_of_slots take) polls p i ctx limits configured returned
    rw [executed, ← spanEq] at done
    obtain ⟨actual, evaluated, facts⟩ := rawReturned raw.1 raw.2 done
    cases Result.ok_injective (returned.symm.trans evaluated)
    exact facts
  · intro returns
    obtain ⟨⟨reply, next⟩, called⟩ := computed.2 (returns.2.2 v.wide_slots initialSlots)
    obtain ⟨result, evaluated, _⟩ := rawReturned reply next called
    exact ⟨result, evaluated⟩

theorem result : Contracts → ResultTarget := by
  intro c take p i ctx limits configured e l r a b polls scale empty compiled root lhs rhs entered clear out content
  cases paid : limits.steps.checked_sub 1#usize with
  | some left =>
    simpa only [WithStep, paid] using
      result_admitted c take p i ctx limits configured e l r a b polls scale empty compiled root lhs rhs entered clear content paid
  | none =>
    obtain ⟨a', b', cloneA, cloneB, code⟩ := lowered_power compiled root lhs rhs
    have equalA := copy_input (content.1.imp And.left id) cloneA
    have equalB := copy_input (content.1.imp And.right id) cloneB
    subst a'
    subst b'
    have spanEq : p.program.origin.span = e.span := by rw [code]; rfl
    let d := ExactStack.limit e.span (toStr "**")
    let s := start i ctx limits
    have raw : evaluate.answer.observed polls s p.program limits.steps = .ok (.Err (.Failure d), s) := by
      rw [code]
      exact ExactStack.binary_refused polls s limits.steps e.span .Power (toStr "**") a b _
        (ExactStack.initial_limited c.text polls ctx _ _ limits.steps (toStr "**") rfl entered paid) cloneA cloneB
    have actual : out = .ok (.Err (.Diagnostic (mark i.source.source_id d))) :=
      (returned (program_take_of_slots take) polls p i ctx limits configured).2.2.1 _ (StackDelivery.diagnostic raw)
    refine ⟨fun reply h => ?_, fun _ => ⟨_, actual⟩⟩
    simp only [WithStep, paid, spanEq]
    exact ⟨_, Reports.of_borrowed rfl, h.symm.trans actual⟩

end
end Feelite.ProgramPower
