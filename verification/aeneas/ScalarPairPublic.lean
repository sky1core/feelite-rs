import ScalarCallPublic
import DivisionDelivery
import BoundaryFinalStatementTypes

namespace Feelite.ScalarEvaluation

open ProgramExtract.environment (EvaluationLimits)

open Aeneas Aeneas.Std BoundarySpec
open ProgramExtract.program (Program)
open ProgramExtract.environment (EvaluationLimits)
open ProgramExtract.evaluation_context (EvaluationContext)
open ProgramProof
open PowerBudgetExtract (Polls)
open PowerBudgetExtract.eval.state (Evaluation)
open OperandCall.value (Value)
open OutcomeCall.«syntax».ast (Expr)
open OutcomeCall.«syntax».names (Builtin ScalarBuiltin)
open LinearScalarExtract.eval.linear (LinearProgram)
open LinearScalarExtract.eval.source_eval (evaluate)
open LinearScalarExtract.eval.state (StepBudget)
open ScheduledCallInstructions ScheduledCallExecution
open CallLowering (Library builtinTwo binaryArgs lower_builtin_two builtinSite copy site)
open ScalarFrames (Prepared)
open ScalarDivision (pair)

noncomputable section

theorem builtin_two_stopped (polls : Polls) (lib : Library)
    (root l r : Expr) (f : Builtin) (a b : Number)
    (s : Evaluation) (steps : Usize) (x y z : Bool)
    (first : polls 0#u32 s.context = .ok x)
    (second : x = false → polls 1#u32 s.context = .ok y)
    (third : x = false → y = false → polls 2#u32 s.context = .ok z)
    (ready : twoLimit root l r f steps x y z = none)
    (stop : firstReply x y z = true) :
    evaluate.answer.observed polls s (builtinTwo root l r f (.Number a) (.Number b)) steps =
      .ok (.Err (.Runtime .Cancelled), s) := by
  apply ScalarRun.cancel_two lib polls s steps
  cases x with
  | true => exact .inl first
  | false =>
    cases paid : steps.checked_sub 1#usize with
    | none => simp [twoLimit, stepLimit, paid] at ready
    | some left =>
      refine .inr ⟨left, charged_steps paid, first, ?_⟩
      cases y with
      | true => exact .inl (second rfl)
      | false =>
        cases due : left.checked_sub 1#usize with
        | none => simp [twoLimit, stepLimit, paid, due] at ready
        | some right =>
          exact .inr ⟨right, charged_steps due, second rfl, (third rfl rfl).trans (congrArg _ stop)⟩

theorem deliverPairWithSlots (take : ProgramTake)
    (borrowed : CallLowering.BorrowedNone) (cloned : CallLowering.ClonedNone)
    (rangeClone : ScheduledCallInstructions.RangeCloned) (asRef : ScheduledCallInstructions.AsRefNone) (lib : Library)
    (p : Program) (i : Inputs p) (ctx : EvaluationContext) (f : ScalarBuiltin)
    (root l r : Expr) (op : Str) (a b : Number) (polls : Polls) (x y z : Bool)
    (compiled : LinearProgram.lower ⟨root, alloc.vec.Vec.new _⟩ = .ok p.program)
    (shape : root.kind = .Builtin (.Regular (.Scalar f)) (binaryArgs l r))
    (word : CallLowering.builtinName (.Regular (.Scalar f)) = op) (lhs : l.kind = .Number a) (rhs : r.kind = .Number b)
    (first : polls 0#u32 ctx = .ok x) (second : x = false → polls 1#u32 ctx = .ok y)
    (third : x = false → y = false → polls 2#u32 ctx = .ok z)
    (limits : EvaluationLimits) (configured : limitsOf p.environment = .ok limits)
    (text : PowerDiagnostics.Text) :
    match twoLimit root l r (.Regular (.Scalar f)) limits.steps x y z with
    | some d => Program.evaluate_with_context.observed polls p none ctx = .ok (.Err (.Diagnostic (mark i.source.source_id d)))
    | none =>
      match firstReply x y z with
      | true => Program.evaluate_with_context.observed polls p none ctx = .ok (.Err .Cancelled)
      | false =>
        p.program.origin.span = root.span ∧ p.program.origin.operation.text p.program = .ok op ∧
        ∀ result next, LinearScalarExtract.eval.eval_builtin_values (start i ctx limits) root.span
          (.Regular (.Scalar f)) op ⟨pair (.Number a) (.Number b), 4#u8, none⟩ =
            .ok (result, { start i ctx limits with wide_slots := next }) →
          evaluate.answer.observed polls (start i ctx limits) p.program limits.steps =
            .ok (result, { start i ctx limits with wide_slots := next }) := by
  subst op
  have lowered := lower_builtin_two borrowed cloned lib root l r _ a b shape lhs rhs
  have model := Result.ok_injective (compiled.symm.trans lowered)
  let s := start i ctx limits
  cases admission : twoLimit root l r (.Regular (.Scalar f)) limits.steps x y z with
  | some d =>
    apply (returned take polls p i ctx limits configured).2.2.1
    apply StackDelivery.diagnostic (next := s)
    rw [model]
    exact ScalarRun.refuse_two lib polls s limits.steps root l r _ a b _
      (two_refusal text polls s limits.steps root l r _ a b x y z first second third admission)
  | none =>
    cases reply : firstReply x y z with
    | true =>
      apply (returned take polls p i ctx limits configured).2.2.2
      apply StackDelivery.stopped (next := s)
      rw [model]
      exact builtin_two_stopped polls lib root l r _ a b s limits.steps x y z first second third admission reply
    | false =>
      have yes : x = false ∧ y = false ∧ z = false := by
        cases x <;> cases y <;> cases z <;> simp_all [firstReply]
      rw [yes.1, yes.2.1, yes.2.2] at admission
      obtain ⟨left, right, last, paid, paidRight, paidCall⟩ := two_charges admission
      refine ⟨by rw [model]; rfl, by rw [model]; rfl, ?_⟩
      intro result next called
      rw [← compiled_run compiled (fun program => evaluate.answer.observed polls s program limits.steps)]
      exact ScheduledCallExecution.run_builtin_two borrowed cloned rangeClone asRef lib root l r _ a b shape lhs rhs
        s { s with wide_slots := next } limits.steps ⟨left⟩ ⟨right⟩ ⟨last⟩ result
        (admitted_debit _ s _ _ (first.trans (congrArg _ yes.1)) paid)
        (admitted_debit _ s _ _ ((second yes.1).trans (congrArg _ yes.2.1)) paidRight)
        (admitted_debit _ s _ _ ((third yes.1 yes.2.1).trans (congrArg _ yes.2.2)) paidCall)
        called

theorem deliverPair (take : ProgramTake)
    (borrowed : CallLowering.BorrowedNone) (cloned : CallLowering.ClonedNone)
    (rangeClone : ScheduledCallInstructions.RangeCloned) (asRef : ScheduledCallInstructions.AsRefNone) (lib : Library)
    (p : Program) (i : Inputs p) (ctx : EvaluationContext) (f : ScalarBuiltin)
    (root l r : Expr) (op : Str) (a b : Number) (polls : Polls) (x y z : Bool)
    (compiled : LinearProgram.lower ⟨root, alloc.vec.Vec.new _⟩ = .ok p.program)
    (shape : root.kind = .Builtin (.Regular (.Scalar f)) (binaryArgs l r))
    (word : CallLowering.builtinName (.Regular (.Scalar f)) = op) (lhs : l.kind = .Number a) (rhs : r.kind = .Number b)
    (first : polls 0#u32 ctx = .ok x) (second : x = false → polls 1#u32 ctx = .ok y)
    (third : x = false → y = false → polls 2#u32 ctx = .ok z)
    (limits : EvaluationLimits) (configured : limitsOf p.environment = .ok limits)
    (text : PowerDiagnostics.Text) :
    match twoLimit root l r (.Regular (.Scalar f)) limits.steps x y z with
    | some d => Program.evaluate_with_context.observed polls p none ctx = .ok (.Err (.Diagnostic (mark i.source.source_id d)))
    | none =>
      match firstReply x y z with
      | true => Program.evaluate_with_context.observed polls p none ctx = .ok (.Err .Cancelled)
      | false =>
        p.program.origin.span = root.span ∧ p.program.origin.operation.text p.program = .ok op ∧
        ∀ result, Prepared (start i ctx limits).wide_slots (scaleOf p.environment) root.span f op
          (pair (.Number a) (.Number b)) result →
        ∃ next, evaluate.answer.observed polls (start i ctx limits) p.program limits.steps =
          .ok (result, { start i ctx limits with wide_slots := next }) := by
  have delivered := deliverPairWithSlots take borrowed cloned rangeClone asRef lib p i ctx f root l r op a b
    polls x y z compiled shape word lhs rhs first second third limits configured text
  cases admission : twoLimit root l r (.Regular (.Scalar f)) limits.steps x y z with
  | some _ => simpa only [admission] using delivered
  | none =>
    cases reply : firstReply x y z <;> simp only [admission, reply] at delivered ⊢
    · obtain ⟨span, origin, done⟩ := delivered
      refine ⟨span, origin, fun result ready => ?_⟩
      obtain ⟨next, called⟩ := prepared_call (start i ctx limits) root.span f op
        (pair (.Number a) (.Number b)) result ready
      exact ⟨next, done _ _ called⟩
    · exact delivered

theorem deliverNumeric (text : PowerDiagnostics.Text) (projection : ExactOperators.Projection)
    (p : Program) (i : Inputs p) (ctx : EvaluationContext) (limits : EvaluationLimits)
    (take : ProgramTake) (cost : limitsOf p.environment = .ok limits) (polls : Polls)
    (op : Str) (site : p.program.origin.operation.text p.program = .ok op)
    (run : Outcome Value → Prop)
    (deliver : ∀ reply, run reply →
      ∃ next, evaluate.answer.observed polls (start i ctx limits) p.program limits.steps =
        .ok (reply, { start i ctx limits with wide_slots := next })) :
    let out := Program.evaluate_with_context.observed polls p none ctx
    (∀ {code msg}, run (.Err (PowerDiagnostics.numeric p.program.origin.span op code msg)) →
      ∃ d, Reports d op i.source.source_id p.program.origin.span code ∧ d.message = msg ∧
        out = .ok (.Ok (.NullWithError d))) ∧
    (∀ {q x}, run (.Ok (.Number x)) → Holds (RestatementView.stored x) q →
      (RestatementView.WideReads ∨ RestatementView.IsNarrow x) →
      ProgramDivision.Published op i.source.source_id p.program.origin.span q
        (fun y => out = .ok (.Ok (.Value (.Number y))))
        (fun d => out = .ok (.Ok (.NullWithError d)))) := by
  let publish (reply : Outcome Value) (ready : run reply) :=
    Exists.elim (deliver reply ready) fun next done =>
    ProgramDivision.deliver_numeric text projection p i ctx limits take cost polls
      { start i ctx limits with wide_slots := next } rfl op site (· = reply)
      (fun _ same => same.symm ▸ done)
  exact ⟨fun h => (publish _ h).1 rfl, fun h held reads => (publish _ h).2 rfl held reads⟩


open RestatementView (WideNewValue newWide cloneWide StoreReturnsFor SelectsNarrow toFixed stored Run IsNarrow)
open feelite.number (NumberStorage WideSlots WideNumber)
open feelite.number.decimal_text (stored_narrow_number stored_number)
open feelite.feelite_decnum.fixed_exact.normalized (ExactDecimal)


private theorem empty_place (w : WideNumber) (newValue : WideNewValue) :
    Run (StoreReturnsFor w) (NumberStorage.place (.Wide w) emptyWideSlots)
      (fun (n, _) => n = .Wide ⟨w⟩) := by
  have step : WideSlots.store emptyWideSlots w = (do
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
      add, add_eq, rem, rem_eq, newWide, cloneWide, Std.bind_assoc]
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
  simp only [NumberStorage.place, step, Std.bind_assoc]
  constructor
  · intro out run
    obtain ⟨p, hp, next⟩ := NumberStorageProof.bind_returned run
    obtain ⟨q, hq, result⟩ := NumberStorageProof.bind_returned next
    simp only [Std.bind_ok, Std.uncurry_apply_pair] at result
    cases Result.ok_injective result
    exact congrArg feelite.number.Repr.Wide (newValue w p hp)
  · intro returns
    obtain ⟨p, hp⟩ := returns.1
    have same := newValue w p hp
    subst p
    obtain ⟨q, hq⟩ := returns.2
    refine ⟨(.Wide ⟨w⟩, ⟨emptyWideSlots.slots.set 0#usize (some q), 1#usize⟩), ?_⟩
    simp only [hp, hq, Std.bind_ok, Std.uncurry_apply_pair]

theorem storeExactFromEmpty (option : NumberStorageSpec.StoreExactPremises)
    (storage : PublicClassificationPremises.StorageContracts DecimalClassificationProved.Calls True)
    (span : Span) (op : Str) (d : ExactDecimal)
    (fit : DecimalStorage.Fits 76 (RestatementView.value (toFixed d)))
    (content : ¬ SelectsNarrow (toFixed d) → WideNewValue) :
    let choice := match d with
      | .Narrow n => stored_narrow_number n
      | .Wide f => stored_number f
    ∃ n, Holds (stored n) (PublicClassificationSpec.valueOf (toFixed d)) ∧ (SelectsNarrow (toFixed d) → IsNarrow n) ∧
      Run (SelectsNarrow (toFixed d) ∨ ∀ w, choice = .ok (some (.Wide w)) → StoreReturnsFor w)
        (OperatorOperands.wrap (feelite.eval.numeric.store_exact emptyWideSlots span op d))
        (fun (out, _) => out = .Ok (.Number n)) := by
  let f := toFixed d
  have contracts : PublicClassificationPremises.StorageContracts PublicClassificationPremises.Contracts
      (DecimalStorage.Fits 76 (DecimalStoredNumber.rational f)) :=
    ⟨storage.classification.contracts, fun _ => storage.exponent trivial, storage.branch, storage.fromResidual⟩
  have fit' : DecimalStorage.Fits 76 (DecimalStoredNumber.rational f) := by
    simpa only [DecimalStoredNumber.rational, BoundaryFinalStatementTypes.storage_value_eq,
      BoundaryCommon.valueOf_eq] using fit
  obtain ⟨classification, allowed, _, someCase, _⟩ := DecimalStoredNumber.storage_selected f contracts
  obtain ⟨choice, chosen, _, selected⟩ := someCase fit'
  have original := DecimalStoredNumber.stored_exact_eq d contracts.classification
  change _ = stored_number f at original
  rw [chosen] at original
  have opt : feelite.core.option.Option.ok_or_else
      feelite.eval.numeric.store_exact.closure.Insts.CoreOpsFunctionFnOnceTupleEvaluationFailure (some choice) (span, op) =
      .ok (.Ok choice) := option _ (some choice) (span, op)
  have call : feelite.eval.numeric.store_exact emptyWideSlots span op d =
      Std.bind (NumberStorage.place choice emptyWideSlots)
        (fun (n, s) => .ok ((.Ok n : Outcome Number), s)) := by
    cases d <;>
      simp only [feelite.eval.numeric.store_exact, original, opt, Std.bind_ok,
        core.result.Result.Insts.CoreOpsTry.branch] <;>
      apply congrArg (Std.bind (NumberStorage.place choice emptyWideSlots)) <;>
      funext p <;> cases p <;> rfl
  have exponent := storage.exponent trivial
  obtain ⟨checkedChoice, checked, encoded, _, width⟩ :=
    NumberStorageProof.selected exponent f classification
  have eq := Result.ok_injective (checked.symm.trans selected)
  subst checkedChoice
  have semantic {n} (eq : n = NumberStorageSpec.placeResult choice) :
      Holds (stored n) (PublicClassificationSpec.valueOf f) := by
    rw [eq, encoded, NumberStorageProof.encoded_fields exponent]
    exact ⟨rfl, allowed⟩
  rw [call]
  dsimp only
  simp only [OperatorOperands.wrap, Std.bind_assoc, Std.bind_ok]
  cases choice with
  | Narrow n =>
    rw [NumberStorageProof.place.1, Std.bind_ok]
    exact ⟨.Narrow n, semantic rfl, fun _ => trivial,
      fun _ run => Result.ok_injective run ▸ rfl, fun _ => ⟨_, rfl⟩⟩
  | Wide w =>
    have wide : ¬ SelectsNarrow f := by
      intro narrow
      obtain ⟨_, impossible⟩ := width.1 narrow
      cases impossible
    have placed := empty_place w (content wide)
    refine ⟨.Wide ⟨w⟩, semantic rfl, fun h => (wide h).elim, ?_, ?_⟩
    · intro out run
      obtain ⟨⟨n, next⟩, returned, output⟩ := NumberStorageProof.bind_returned run
      cases Result.ok_injective output
      rw [placed.1 _ returned]
    · intro returns
      have ready := (returns.resolve_left wide) w original
      obtain ⟨⟨n, next⟩, returned⟩ := placed.2 ready
      exact ⟨(.Ok (.Number n), next), by simp only [returned, Std.bind_ok, Std.uncurry_apply_pair]⟩



section

open Aeneas Aeneas.Std BoundarySpec ProgramProof
open ProgramExtract.program (Program)
open ProgramExtract.evaluation_context (EvaluationContext)
open PowerBudgetExtract (Polls)
open PowerBudgetExtract.eval.state (Evaluation)
open OperandCall.value (Value)
open OutcomeCall.«syntax».ast (Expr)
open OutcomeCall.«syntax».names (Builtin ScalarBuiltin)
open LinearScalarExtract.eval.linear (LinearProgram)
open LinearScalarExtract.eval.source_eval (evaluate step run_next argument_kinds)
open LinearScalarExtract.eval.state (StepBudget)
open ScheduledCallInstructions ScheduledCallExecution
open CallLowering (Library builtinTwo binaryArgs lower_builtin_two builtinSite copy site builtinName)
open ScalarDivision (pair)



theorem answerReturned (take : ProgramTake) (polls : Polls) (p : Program) (i : Inputs p)
    (ctx : EvaluationContext) (limits : EvaluationLimits) (cost : limitsOf p.environment = .ok limits) (out)
    (returned : Program.evaluate_with_context.observed polls p none ctx = .ok out) :
    ∃ answer, evaluate.answer.observed polls (start i ctx limits) p.program limits.steps = .ok answer := by
  have opt := i.borrowed
  unfold Viewed at opt
  simp only [Program.evaluate_with_context.observed, Program.run.observed,
    core.option.Option.map, initial_evaluator, opt, Std.bind_ok, Std.bind_assoc] at returned
  obtain ⟨⟨r, registers, slots⟩, executed, _⟩ :=
    NumberStorageProof.bind_returned returned
  have projected := host take polls p.program none p.environment ctx limits none i.callbacks
    cost rfl i.environment
  change (do
    let (r, registers, _) ← ProgramExtract.eval.evaluate_host_aware.observed polls p.program none
      p.environment ctx (.new _) emptyWideSlots
    .ok (r, registers)) = (do
      let r ← OutcomeCall.eval.evaluate_host_aware_from_state.observed polls (start i ctx limits) p.program limits.steps
      .ok (r, .new _)) at projected
  have left : Std.bind
      (ProgramExtract.eval.evaluate_host_aware.observed polls p.program none p.environment
        ctx (.new _) emptyWideSlots)
      (fun (result, regs, _) => .ok (result, regs)) = .ok (r, registers) := by
    rw [executed, Std.bind_ok]
  have accepts := projected.symm.trans left
  obtain ⟨inside, answer, _⟩ := NumberStorageProof.bind_returned accepts
  unfold OutcomeCall.eval.evaluate_host_aware_from_state.observed at answer
  obtain ⟨reply, data, _⟩ := NumberStorageProof.bind_returned answer
  exact ⟨reply, data⟩

theorem builtinTwoReturned (polls : Polls) (rangeClone : RangeCloned) (asRef : AsRefNone) (lib : Library)
    (root l r : Expr) (fn : Builtin) (a b : Number) (s : Evaluation) (steps : Usize) (b₁ b₂ b₃ : StepBudget)
    (guard₁ : StepBudget.spend_step.observed (polls 0#u32) ⟨steps⟩ s.context = .ok (.Ok (), b₁))
    (guard₂ : StepBudget.spend_step.observed (polls 1#u32) b₁ s.context = .ok (.Ok (), b₂))
    (guard₃ : StepBudget.spend_step.observed (polls 2#u32) b₂ s.context = .ok (.Ok (), b₃))
    (answer : Outcome Value × Evaluation)
    (executed : evaluate.answer.observed polls s (builtinTwo root l r fn (.Number a) (.Number b)) steps =
      .ok answer) :
    ∃ result, LinearScalarExtract.eval.eval_builtin_values s root.span fn (builtinName fn)
      ⟨pair (.Number a) (.Number b), 4#u8, none⟩ = .ok result := by
  let p := builtinTwo root l r fn (.Number a) (.Number b)
  have load : At p 0#u32 (.Copy 1#u32 (.Constant 0#u32)) (site l) :=
    ⟨index_vector _ _ rfl rfl, index_vector _ _ rfl rfl⟩
  have loadRight : At p 1#u32 (.Copy 2#u32 (.Constant 1#u32)) (site r) :=
    ⟨index_vector _ _ rfl rfl, index_vector _ _ rfl rfl⟩
  have target : At p 2#u32 (.Call 0#u32 1#u32 0#u32) (builtinSite root fn) :=
    ⟨index_vector _ _ rfl rfl, index_vector _ _ rfl rfl⟩
  have entry : Index p.calls 0#u32 = .ok ⟨.Builtin fn, 2#u32, none⟩ :=
    index_vector _ _ rfl rfl
  have cloned (n : Number) : LinearScalarExtract.value.Value.Insts.CoreCloneClone.clone (.Number n) =
      .ok (.Number n) := by
    simp only [LinearScalarExtract.value.Value.Insts.CoreCloneClone.clone, copy lib, Std.bind_ok]
  have left : Index p.constants 0#u32 = .ok (.Number a) := index_vector _ _ rfl rfl
  have right : Index p.constants 1#u32 = .ok (.Number b) := index_vector _ _ rfl rfl
  have copied := copy_admitted (next := 1#u32) load left (cloned a)
    (items := [.Null, .Null, .Null]) (bound := by simp; scalar_tac) (offset := 1) rfl (by scalar_tac) guard₁ rfl
  have copiedRight := copy_admitted (next := 2#u32) loadRight right (cloned b)
    (items := [.Null, .Number a, .Null]) (bound := by simp; scalar_tac) (offset := 2) rfl (by scalar_tac) guard₂ rfl
  have stepCall := step_builtin (polls := polls) rangeClone asRef s b₂ 0#u32 1#u32 0#u32 2#u32 fn
    (builtinName fn) twoWindow (pair (.Number a) (.Number b)) target entry rfl
    (double_window 2#u32 .Null (.Number a) (.Number b))
  rw [guarded_admitted (pc := 3#u32) guard₃ (by rfl)] at stepCall
  have init := initial_three (program := p) rfl
  change evaluate.answer.observed polls s p steps = .ok answer at executed
  rw [evaluate.answer.observed_start, init, initial_budget steps] at executed
  simp only [Std.bind_ok] at executed
  rw [run_next.answer.observed_next] at executed
  simp only [copied, List.set, Std.bind_ok, Std.uncurry_apply_pair,
    core.result.Result.Insts.CoreOpsTry.branch] at executed
  rw [run_next.answer.observed_next] at executed
  simp only [copiedRight, List.set, Std.bind_ok, Std.uncurry_apply_pair,
    core.result.Result.Insts.CoreOpsTry.branch] at executed
  rw [run_next.answer.observed_next, stepCall] at executed
  obtain ⟨intermediate, called, _⟩ := NumberStorageProof.bind_returned executed
  unfold callOutcome at called
  obtain ⟨body, eval, _⟩ := NumberStorageProof.bind_returned called
  have kinds : argument_kinds (pair (.Number a) (.Number b)) = .ok 4#u8 :=
    numeric_pair_kind a b
  erw [kinds, Std.bind_ok] at eval
  exact ⟨body, eval⟩

theorem scalarPairReturned (take : ProgramTake)
    (borrowed : CallLowering.BorrowedNone) (cloned : CallLowering.ClonedNone)
    (rangeClone : RangeCloned) (asRef : AsRefNone) (lib : Library) (pos : ScalarFrames.Positional)
    (p : Program) (i : Inputs p) (ctx : EvaluationContext) (f : ScalarBuiltin)
    (root l r : Expr) (op : Str) (a b : Number) (polls : Polls) (x y z : Bool)
    (compiled : LinearProgram.lower ⟨root, alloc.vec.Vec.new _⟩ = .ok p.program)
    (shape : root.kind = .Builtin (.Regular (.Scalar f)) (binaryArgs l r))
    (word : builtinName (.Regular (.Scalar f)) = op) (lhs : l.kind = .Number a) (rhs : r.kind = .Number b)
    (first : polls 0#u32 ctx = .ok x) (second : x = false → polls 1#u32 ctx = .ok y)
    (third : x = false → y = false → polls 2#u32 ctx = .ok z)
    (limits : EvaluationLimits) (configured : limitsOf p.environment = .ok limits)
    (admission : twoLimit root l r (.Regular (.Scalar f)) limits.steps x y z = none)
    (running : firstReply x y z = false) (out)
    (returned : Program.evaluate_with_context.observed polls p none ctx = .ok out) :
    ∃ reply, ScalarExtract.eval.builtin_scalar.evaluate emptyWideSlots (scaleOf p.environment)
      f op (pair (.Number a) (.Number b)) p.program.origin.span = .ok reply := by
  subst op
  let fn : Builtin := .Regular (.Scalar f)
  let xs := pair (.Number a) (.Number b)
  have model := Result.ok_injective
    (compiled.symm.trans (lower_builtin_two borrowed cloned lib root l r fn a b shape lhs rhs))
  let s := start i ctx limits
  have yes : x = false ∧ y = false ∧ z = false := by
    cases x <;> cases y <;> cases z <;> simp_all [firstReply]
  rw [yes.1, yes.2.1, yes.2.2] at admission
  obtain ⟨left, right, last, paid, paidRight, paidCall⟩ := two_charges admission
  have guard₁ := admitted_debit (polls 0#u32) s limits.steps left (first.trans (congrArg _ yes.1)) paid
  have guard₂ := admitted_debit (polls 1#u32) s left right ((second yes.1).trans (congrArg _ yes.2.1)) paidRight
  have guard₃ := admitted_debit (polls 2#u32) s right last ((third yes.1 yes.2.1).trans (congrArg _ yes.2.2)) paidCall
  obtain ⟨answer, evaluated⟩ := answerReturned take polls p i ctx limits configured out returned
  rw [model] at evaluated
  obtain ⟨call, invoked⟩ := builtinTwoReturned polls rangeClone asRef lib root l r fn a b s limits.steps ⟨left⟩ ⟨right⟩ ⟨last⟩
    guard₁ guard₂ guard₃ answer evaluated
  have bound := ScalarFrames.slots pos root.span f (builtinName fn) xs
  change LinearScalarExtract.eval.eval_builtin_values s root.span (.Regular (.Scalar f))
    (builtinName fn) ⟨xs, 4#u8, none⟩ = .ok call at invoked
  simp only [LinearScalarExtract.eval.eval_builtin_values, StackExtract.eval.eval_builtin_values,
    StackExtract.eval.builtin_binding.validate_call, bound, Std.bind_ok,
    core.result.Result.Insts.CoreOpsTry.branch] at invoked
  obtain ⟨answer', h, _⟩ := NumberStorageProof.bind_returned invoked
  rw [model]
  exact ⟨answer', h⟩

end

section

open Aeneas Aeneas.Std BoundarySpec ProgramProof
open ProgramExtract.program (Program)
open ProgramExtract.evaluation_context (EvaluationContext)
open PowerBudgetExtract (Polls)
open PowerBudgetExtract.eval.state (Evaluation)
open OperandCall.value (Value)
open LinearScalarExtract.eval.source_eval (evaluate)
open RestatementView (stored WideReads IsNarrow Run)
open DecimalStorage (Fits)
open PowerDiagnostics (Text numeric)



theorem runThroughPublication {α β : Type} {condition : Prop} {body : Result α} {published : Result β}
    {before : α → Prop} {after : β → Prop}
    (calculation : Run condition body before)
    (reflect : ∀ r, published = .ok r → ∃ result, body = .ok result)
    (publish : ∀ result, body = .ok result → before result → ∃ r, published = .ok r ∧ after r) :
    Run condition published after := by
  constructor
  · intro r returned
    obtain ⟨result, computed⟩ := reflect r returned
    obtain ⟨answer, actual, post⟩ := publish result computed (calculation.1 result computed)
    exact Result.ok_injective (actual.symm.trans returned) ▸ post
  · intro condition
    obtain ⟨result, computed⟩ := calculation.2 condition
    obtain ⟨answer, actual, _⟩ := publish result computed (calculation.1 result computed)
    exact ⟨answer, actual⟩

theorem publishKnownNumber (text : Text) (projection : ExactOperators.Projection)
    (p : Program) (i : Inputs p) (ctx : EvaluationContext) (limits : EvaluationLimits) (take : ProgramTake)
    (cost : limitsOf p.environment = .ok limits) (polls : Polls)
    (op : Str) (site : p.program.origin.operation.text p.program = .ok op)
    (number : Number) {q : ℚ} (held : Holds (stored number) q) (reads : WideReads ∨ IsNarrow number) :
    let evaluated : Prop := ∃ next, evaluate.answer.observed polls (start i ctx limits) p.program limits.steps =
      .ok (.Ok (.Number number), { start i ctx limits with wide_slots := next })
    let out := Program.evaluate_with_context.observed polls p none ctx
    (Fits 38 q → (stored number).2 = .Ok () ∧
      (evaluated → out = .ok (.Ok (.Value (.Number number))))) ∧
    (¬ Fits 38 q → ∃ d, OutsideRange q d op i.source.source_id p.program.origin.span ∧
      (evaluated → out = .ok (.Ok (.NullWithError d)))) := by
  have link := returned take polls p i ctx limits cost
  constructor
  · intro fits
    refine ⟨(ExactStack.classifies held).mpr fits, ?_⟩
    rintro ⟨next, executed⟩
    have valid := (ExactOperators.publish projection text p.program.origin.span op number held reads).1 fits
    exact link.1 _ (StackDelivery.accepted site executed valid).1
  · intro large
    obtain ⟨why, _, allowed, issue⟩ :=
      ExactStack.explanation projection text p.program.origin.span op number q held large reads
    let raw := ProgramDivision.fault op none p.program.origin.span (toStr "NUMBER_OVERFLOW") (ExactStack.reason why)
    let stamped := mark i.source.source_id raw
    have fields : Reports stamped op i.source.source_id p.program.origin.span (toStr "NUMBER_OVERFLOW") :=
      ⟨rfl, rfl, rfl, rfl⟩
    refine ⟨stamped, ⟨why, allowed, fields.range rfl⟩, ?_⟩
    rintro ⟨next, executed⟩
    have failed := (StackDelivery.refused site executed issue).1
    apply link.2.1 raw
    simpa only [OutcomeDelivery.withError, start, initial, alloc.vec.Vec.new, alloc.vec.Vec.from_val,
      List.length_nil, ↓reduceIte, ExactStack.rejection, raw, ProgramDivision.fault] using failed

end


theorem projectPublishedRun {p : Program} {ready obligation : Prop} {full short}
    (weaken : obligation → ready)
    (convert : Program.evaluate p = .ok full → Program.evaluate_value p = .ok short)
    (worked : Run ready (Program.evaluate p) (· = full)) :
    Run obligation (Program.evaluate p) (· = full) ∧
    Run obligation (Program.evaluate_value p) (· = short) := by
  refine ⟨⟨worked.1, fun h => worked.2 (weaken h)⟩, ?_, ?_⟩
  · intro outcome returned
    unfold Program.evaluate_value at returned
    obtain ⟨r, first, _⟩ := NumberStorageProof.bind_returned returned
    have matched := worked.1 r first
    exact Result.ok_injective (returned.symm.trans (convert (matched ▸ first)))
  · intro returns
    obtain ⟨r, first⟩ := worked.2 (weaken returns)
    exact ⟨short, convert ((worked.1 r first) ▸ first)⟩

section

open ScalarFrames (function)

theorem deliver (take : ProgramTake) (borrowed : CallLowering.BorrowedNone) (cloned : CallLowering.ClonedNone)
    (rangeClone : ScheduledCallInstructions.RangeCloned) (asRef : ScheduledCallInstructions.AsRefNone) (lib : Library) (pos : ScalarFrames.Positional)
    (p : Program) (i : Inputs p) (ctx : EvaluationContext) (f : ScalarPair.Call)
    (op : Str) (e l r : Expr) (a b : Number) (polls : Polls)
    (x y z : Bool) (compiled : LinearProgram.lower ⟨e, alloc.vec.Vec.new _⟩ = .ok p.program)
    (root : e.kind = .Builtin (function f) (binaryArgs l r))
    (word : CallLowering.builtinName (function f) = op) (lhs : l.kind = .Number a) (rhs : r.kind = .Number b)
    (c₁ : polls 0#u32 ctx = .ok x) (c₂ : x = false → polls 1#u32 ctx = .ok y)
    (c₃ : x = false → y = false → polls 2#u32 ctx = .ok z)
    (limits : EvaluationLimits) (configured : limitsOf p.environment = .ok limits) (text : PowerDiagnostics.Text) :
    match twoLimit e l r (function f) limits.steps x y z with
    | some d => Program.evaluate_with_context.observed polls p none ctx = .ok (.Err (.Diagnostic (mark i.source.source_id d)))
    | none =>
      match firstReply x y z with
      | true => Program.evaluate_with_context.observed polls p none ctx = .ok (.Err .Cancelled)
      | false =>
        p.program.origin.operation.text p.program = .ok op ∧
        ∀ result next, ScalarExtract.eval.builtin_scalar.evaluate (start i ctx limits).wide_slots
          (scaleOf p.environment) (ScalarPair.builtin f) op (pair (.Number a) (.Number b))
          p.program.origin.span = .ok (result, next) →
        evaluate.answer.observed polls (start i ctx limits) p.program limits.steps =
          .ok (result, { start i ctx limits with wide_slots := next }) := by
  have run := deliverPairWithSlots take borrowed cloned rangeClone asRef lib p i ctx (ScalarPair.builtin f) e l r op a b
    polls x y z compiled root word lhs rhs c₁ c₂ c₃ limits configured text
  change (match twoLimit e l r (function f) _ _ _ _ with
    | some d => _
    | none => _) at run
  cases admission : twoLimit e l r (function f) limits.steps x y z with
  | some _ => simpa only [admission] using run
  | none =>
    cases reply : firstReply x y z with
    | true => simpa only [admission, reply] using run
    | false =>
      simp only [admission, reply] at run
      obtain ⟨span, origin, done⟩ := run
      refine ⟨origin, fun result next call => ?_⟩
      let xs := pair (.Number a) (.Number b)
      let s := start i ctx limits
      have bound := ScalarFrames.slots pos p.program.origin.span (ScalarPair.builtin f) op xs
      change ScalarExtract.eval.builtin_scalar.evaluate s.wide_slots s.automatic_scale
        (ScalarPair.builtin f) op xs p.program.origin.span = .ok (result, next) at call
      have invoke :
          LinearScalarExtract.eval.eval_builtin_values s p.program.origin.span (function f) op
            ⟨xs, 4#u8, none⟩ = .ok (result, { s with wide_slots := next }) := by
        simp only [function, LinearScalarExtract.eval.eval_builtin_values, StackExtract.eval.eval_builtin_values,
          StackExtract.eval.builtin_binding.validate_call, bound, Std.bind_ok,
          core.result.Result.Insts.CoreOpsTry.branch, call, Std.uncurry_apply_pair]
      rw [span] at invoke
      exact done _ _ invoke

end


section

open Aeneas Aeneas.Std BoundarySpec ProgramProof
open ProgramExtract.program (Program)
open ProgramExtract.evaluation_context (EvaluationContext)
open PowerBudgetExtract (Polls)
open PowerBudgetExtract.eval.state (Evaluation)
open OperandCall.value (Value)
open OutcomeCall.«syntax».ast (Expr)
open OutcomeCall.«syntax».names (Builtin ScalarBuiltin)
open LinearScalarExtract.eval.linear (LinearProgram)
open LinearScalarExtract.eval.source_eval (evaluate step run_next argument_kinds)
open LinearScalarExtract.eval.state (StepBudget)
open ScheduledCallInstructions ScheduledCallExecution
open CallLowering (Library builtinOne unaryArgs lower_builtin_one builtinSite copy site builtinName)
open ScalarArguments (single)



private theorem builtinOneReturned (polls : Polls) (rangeClone : RangeCloned) (asRef : AsRefNone) (lib : Library)
    (root child : Expr) (fn : Builtin) (a : Number) (s : Evaluation) (steps : Usize) (b₁ b₂ : StepBudget)
    (guard₁ : StepBudget.spend_step.observed (polls 0#u32) ⟨steps⟩ s.context = .ok (.Ok (), b₁))
    (guard₂ : StepBudget.spend_step.observed (polls 1#u32) b₁ s.context = .ok (.Ok (), b₂))
    (answer : Outcome Value × Evaluation)
    (executed : evaluate.answer.observed polls s (builtinOne root child fn (.Number a)) steps = .ok answer) :
    ∃ result, LinearScalarExtract.eval.eval_builtin_values s root.span fn (builtinName fn)
      ⟨single (.Number a), 4#u8, none⟩ = .ok result := by
  let p := builtinOne root child fn (.Number a)
  have load : At p 0#u32 (.Copy 1#u32 (.Constant 0#u32)) (site child) :=
    ⟨index_vector _ _ rfl rfl, index_vector _ _ rfl rfl⟩
  have target : At p 1#u32 (.Call 0#u32 1#u32 0#u32) (builtinSite root fn) :=
    ⟨index_vector _ _ rfl rfl, index_vector _ _ rfl rfl⟩
  have entry : Index p.calls 0#u32 = .ok ⟨.Builtin fn, 1#u32, none⟩ :=
    index_vector _ _ rfl rfl
  have cloned : LinearScalarExtract.value.Value.Insts.CoreCloneClone.clone (.Number a) = .ok (.Number a) := by
    simp only [LinearScalarExtract.value.Value.Insts.CoreCloneClone.clone, copy lib, Std.bind_ok]
  have constant : Index p.constants 0#u32 = .ok (.Number a) := index_vector _ _ rfl rfl
  have copied := copy_admitted (next := 1#u32) load constant cloned
    (items := [.Null, .Null]) (bound := by simp; scalar_tac) (offset := 1) rfl (by scalar_tac) guard₁ rfl
  have stepCall := step_builtin (polls := polls) rangeClone asRef s b₁ 0#u32 1#u32 0#u32 1#u32 fn
    (builtinName fn) oneWindow (single (.Number a)) target entry rfl
    (single_window 1#u32 .Null (.Number a))
  rw [guarded_admitted (pc := 2#u32) guard₂ (by rfl)] at stepCall
  have init := initial_two (program := p) rfl
  change evaluate.answer.observed polls s p steps = .ok answer at executed
  rw [evaluate.answer.observed_start, init, initial_budget steps] at executed
  simp only [Std.bind_ok] at executed
  rw [run_next.answer.observed_next] at executed
  simp only [copied, List.set, Std.bind_ok, Std.uncurry_apply_pair,
    core.result.Result.Insts.CoreOpsTry.branch] at executed
  rw [run_next.answer.observed_next, stepCall] at executed
  obtain ⟨_, called, _⟩ := NumberStorageProof.bind_returned executed
  unfold callOutcome at called
  obtain ⟨body, eval, _⟩ := NumberStorageProof.bind_returned called
  have kinds : argument_kinds (single (.Number a)) = .ok 4#u8 := numeric_kind a
  erw [kinds, Std.bind_ok] at eval
  exact ⟨body, eval⟩

theorem scalarOneReturned (take : ProgramTake)
    (borrowed : CallLowering.BorrowedNone) (cloned : CallLowering.ClonedNone)
    (rangeClone : RangeCloned) (asRef : AsRefNone) (lib : Library) (pos : ScalarFrames.Positional)
    (p : Program) (i : Inputs p) (ctx : EvaluationContext) (f : ScalarBuiltin)
    (root l : Expr) (op : Str) (a : Number) (polls : Polls) (x y : Bool)
    (compiled : LinearProgram.lower ⟨root, alloc.vec.Vec.new _⟩ = .ok p.program)
    (shape : root.kind = .Builtin (.Regular (.Scalar f)) (unaryArgs l))
    (word : builtinName (.Regular (.Scalar f)) = op) (lhs : l.kind = .Number a)
    (first : polls 0#u32 ctx = .ok x) (second : x = false → polls 1#u32 ctx = .ok y)
    (limits : EvaluationLimits) (configured : limitsOf p.environment = .ok limits)
    (admission : oneLimit root l (.Regular (.Scalar f)) limits.steps x y = none)
    (running : firstReply x y false = false) (out)
    (returned : Program.evaluate_with_context.observed polls p none ctx = .ok out) :
    ∃ reply, ScalarExtract.eval.builtin_scalar.evaluate emptyWideSlots (scaleOf p.environment)
      f op (single (.Number a)) p.program.origin.span = .ok reply := by
  subst op
  let fn : Builtin := .Regular (.Scalar f)
  let xs := single (.Number a)
  have model := Result.ok_injective
    (compiled.symm.trans (lower_builtin_one borrowed cloned lib root l fn a shape lhs))
  let s := start i ctx limits
  have yes : x = false ∧ y = false := by
    cases x <;> cases y <;> simp_all [firstReply]
  rw [yes.1, yes.2] at admission
  obtain ⟨left, last, paid, paidCall⟩ := one_charges admission
  have guard₁ := admitted_debit (polls 0#u32) s limits.steps left (first.trans (congrArg _ yes.1)) paid
  have guard₂ := admitted_debit (polls 1#u32) s left last ((second yes.1).trans (congrArg _ yes.2)) paidCall
  obtain ⟨answer, evaluated⟩ := answerReturned take polls p i ctx limits configured out returned
  rw [model] at evaluated
  obtain ⟨call, invoked⟩ := builtinOneReturned polls rangeClone asRef lib root l fn a s limits.steps ⟨left⟩ ⟨last⟩ guard₁ guard₂ answer evaluated
  have bound := ScalarFrames.slots pos root.span f (builtinName fn) xs
  change LinearScalarExtract.eval.eval_builtin_values s root.span (.Regular (.Scalar f))
    (builtinName fn) ⟨xs, 4#u8, none⟩ = .ok call at invoked
  simp only [LinearScalarExtract.eval.eval_builtin_values, StackExtract.eval.eval_builtin_values,
    StackExtract.eval.builtin_binding.validate_call, bound, Std.bind_ok,
    core.result.Result.Insts.CoreOpsTry.branch] at invoked
  obtain ⟨answer', h, _⟩ := NumberStorageProof.bind_returned invoked
  rw [model]
  exact ⟨answer', h⟩

end

end
end Feelite.ScalarEvaluation
