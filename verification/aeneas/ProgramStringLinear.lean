import ConversionCallStop
import ProgramSource
import StackDelivery
import RenderValue

namespace Feelite.ProgramString

open Aeneas Aeneas.Std RestatementView
open ProgramExtract
open program (Program)
open environment (EvaluationLimits)
open evaluation_context (CancellationSignal EvaluationContext)
open ProgramProof
open PowerBudgetExtract (Polls)
open OutcomeCall.«syntax».ast (Expr)
open OperandCall.alloc.rcs.arc (Arc)
open LinearStringExtract.eval.linear (LinearProgram)
open LinearStringExtract.eval.source_eval (evaluate)
open LinearStringExtract.eval.state (StepBudget)
open feelite.number (Number)
open feelite.diagnostic (Diagnostic)
open PublicClassificationSpecIndependent (Publishable Allowed)
open DecimalTextRenderingSpec (Plain)

noncomputable section

def Valid (a : StoredValue) : Prop :=
  Publishable (RestatementView.value a.1) ∧ a.2 = .Ok ()

def Spelling (a : StoredValue) (text : Arc Str) : Prop :=
  let codes := text.val.val.map (fun b => b.val)
  Plain (RestatementView.value a.1) codes ∧ 1 ≤ codes.length ∧ codes.length ≤ 41

def Rendered (a : StoredValue) (memory : Usize) (accept : Arc Str → Prop)
    (refuse : Prop) : Prop :=
  ∃ codes, Plain (RestatementView.value a.1) codes ∧
    if codes.length ≤ memory.val then ∃ text, Spelling a text ∧ accept text else refuse

def RenderReturns (a : StoredValue) (memory : Usize) : Prop :=
  ∃ codes, Plain (RestatementView.value a.1) codes ∧
    (codes.length ≤ memory.val →
      let x := String.ofList (codes.map Char.ofNat)
      (∃ s, RenderText.Bytes s x ∧ RenderText.AppendReturns "" s) ∧ RenderValue.ShareReturns x)

def guardLimit (root child : Expr) (steps : Usize) (x y : Bool) : Option Diagnostic :=
  if x then none
  else match Usize.checked_sub steps 1#usize with
    | none => some (CallExecution.conversionLimit child.span (toStr "evaluate"))
    | some left =>
      if y then none
      else match Usize.checked_sub left 1#usize with
        | none => some (CallExecution.conversionLimit root.span (toStr "string"))
        | some _ => none

private theorem check_step (poll : Polls) (pc : U32) (s : PowerBudgetExtract.eval.state.Evaluation)
    (before : StepBudget) (checked : poll pc s.context = .ok false) :
    StepBudget.spend_step.observed poll pc before s.context =
      match Usize.checked_sub before.remaining 1#usize with
      | none => .ok (.Err .Limit, before)
      | some left => .ok (.Ok (), ⟨left⟩) := by
  cases h : Usize.checked_sub before.remaining 1#usize <;>
    simp only [StepBudget.spend_step.observed, checked, Std.bind_ok, Bool.false_eq_true,
      ↓reduceIte, lift, h]

private theorem cancelled_step (poll : Polls) (pc : U32) (s : PowerBudgetExtract.eval.state.Evaluation)
    (budget : StepBudget) (checked : poll pc s.context = .ok true) :
    StepBudget.spend_step.observed poll pc budget s.context = .ok (.Err .Cancelled, budget) := by
  simp only [StepBudget.spend_step.observed, checked, Std.bind_ok, ↓reduceIte]

private theorem answer_returned (take : ProgramTake) (polls : Polls)
    (p : Program) (i : Inputs p) (ctx : EvaluationContext)
    (limits : EvaluationLimits) (config : limitsOf p.environment = .ok limits)
    {r} (returned : Program.evaluate_with_context.observed polls p none ctx = .ok r) :
    ∃ result, evaluate.answer.observed polls (start i ctx limits) p.program limits.steps = .ok result := by
  have opt := i.borrowed
  unfold Viewed at opt
  simp only [Program.evaluate_with_context.observed, Program.run.observed, core.option.Option.map,
    initial_evaluator, opt, Std.bind_ok, Std.bind_assoc] at returned
  obtain ⟨⟨reply, registers, slots⟩, hostRun, _⟩ := NumberStorageProof.bind_returned returned
  have projected := host take polls p.program none p.environment ctx limits none i.callbacks
    config rfl i.environment
  simp only [hostRun, bind_tc_ok] at projected
  obtain ⟨_, delivered, _⟩ := NumberStorageProof.bind_returned projected.symm
  unfold OutcomeCall.eval.evaluate_host_aware_from_state.observed at delivered
  obtain ⟨packet, ran, _⟩ := NumberStorageProof.bind_returned delivered
  exact ⟨packet, ran⟩

theorem observed (take : ProgramTake) (borrowed : CallLowering.BorrowedNone) (cloned : CallLowering.ClonedNone) (rangeClone : CallInstructions.RangeCloned) (lib : RenderValue.Library) (diag : PowerDiagnostics.Text) (c : DecimalConversion.Calls)
    (stack : CallLowering.Library) 
    (p : Program) (i : Inputs p) (ctx : EvaluationContext) (root child : Expr) (a : Number)
    (shape : root.kind = .Conversion .String (CallLowering.unaryArgs child))
    (literal : child.kind = .Number a) (compiled : LinearProgram.lower ⟨root, alloc.vec.Vec.new _⟩ = .ok p.program)
    (valid : Valid (stored a)) (polls : Polls) (x y : Bool)
    (copyReply : polls 0#u32 ctx = .ok x) (callReply : x = false → polls 1#u32 ctx = .ok y)
    (limits : EvaluationLimits) (config : limitsOf p.environment = .ok limits) :
    let out := Program.evaluate_with_context.observed polls p none ctx
    match guardLimit root child limits.steps x y with
    | some d => out = .ok (.Err (.Diagnostic (mark i.source.source_id d)))
    | none =>
      if x then out = .ok (.Err .Cancelled)
      else if y then Run (ConstantReturns p 0) out (· = .Err .Cancelled)
      else (IsNarrow a ∨ WideCopyValue ∧ WideReads) →
        Run (ConstantReturns p 0 ∧ RenderReturns (stored a) limits.memory_bytes) out (fun r =>
          Rendered (stored a) limits.memory_bytes (fun text => r = .Ok (.Value (.String text)))
            (r = .Err (.Diagnostic (mark i.source.source_id (RenderText.limit root.span))))) := by
  have lowered := CallLowering.lower_conversion_one borrowed cloned stack root child a shape literal
  have model := Result.ok_injective (compiled.symm.trans lowered)
  let s := start i ctx limits
  have expose := returned take polls p i ctx limits config
  cases x with
  | true =>
    apply expose.2.2.2
    apply StackDelivery.stopped (poll := polls) (next := s)
    rw [model]
    exact CallExecution.stop_conversion_copy polls root child a s limits.steps _ _ _ rfl
      (cancelled_step polls 0#u32 s _ copyReply)
  | false =>
    have guard₁ := check_step polls 0#u32 s ⟨limits.steps⟩ copyReply
    cases debit₁ : Usize.checked_sub limits.steps 1#usize with
    | none =>
      simp only [guardLimit, Bool.false_eq_true, ↓reduceIte, debit₁]
      apply expose.2.2.1
      apply StackDelivery.diagnostic (poll := polls) (next := s)
      rw [model]
      apply CallExecution.stop_conversion_copy polls root child a s limits.steps _ .Limit _
        (CallExecution.conversion_step_limit diag root child a child.span (toStr "evaluate"))
      simpa only [debit₁] using guard₁
    | some b₁ =>
      have active₁ : StepBudget.spend_step.observed polls 0#u32 ⟨limits.steps⟩ s.context =
          .ok (.Ok (), ⟨b₁⟩) := by simpa only [debit₁] using guard₁
      cases y with
      | true =>
        simp only [guardLimit, debit₁, Bool.false_eq_true, ↓reduceIte]
        have stopped : Program.evaluate_with_context.observed polls p none ctx = .ok (.Err .Cancelled) := by
          apply expose.2.2.2
          apply StackDelivery.stopped (poll := polls) (next := s)
          rw [model]
          exact CallExecution.stop_conversion_call polls stack root child a s limits.steps ⟨b₁⟩ ⟨b₁⟩
            .Cancelled (.Runtime .Cancelled) rfl active₁ (cancelled_step polls 1#u32 s _ (callReply rfl))
        exact ⟨fun _ run => Result.ok_injective (run.symm.trans stopped), fun _ => ⟨_, stopped⟩⟩
      | false =>
        have guard₂ := check_step polls 1#u32 s ⟨b₁⟩ (callReply rfl)
        cases debit₂ : Usize.checked_sub b₁ 1#usize with
        | none =>
          simp only [guardLimit, debit₁, debit₂, Bool.false_eq_true, ↓reduceIte]
          apply expose.2.2.1
          apply StackDelivery.diagnostic (poll := polls) (next := s)
          rw [model]
          apply CallExecution.stop_conversion_call polls stack root child a s limits.steps ⟨b₁⟩ _
            .Limit _ (CallExecution.conversion_step_limit diag root child a root.span (toStr "string")) active₁
          simpa only [debit₂] using guard₂
        | some b₂ =>
          simp only [guardLimit, debit₁, debit₂, Bool.false_eq_true, ↓reduceIte]
          intro readable
          have active₂ : StepBudget.spend_step.observed polls 1#u32 ⟨b₁⟩ s.context =
              .ok (.Ok (), ⟨b₂⟩) := by simpa only [debit₂] using guard₂
          have allowed : Allowed (RestatementView.value (stored a).1) (stored a).2 := by
            rw [valid.2]
            exact valid.1
          obtain ⟨codes, piece, plain, pieceBytes, body⟩ :=
            (RenderValue.number lib diag c s root.span (CallInstructions.oneArgument (.Number a))
              a rfl allowed (readable.imp id (fun wide => wide.2))).1 valid.1
          have length := DecimalTextRenderingMath.plain_length valid.1 plain
          have bytes := DecimalTextRenderingMath.plain_utf8_size plain
          have fitsCeiling : codes.length ≤ RenderText.byteCeiling := by
            rcases System.Platform.numBits_eq with h | h <;>
              norm_num [RenderText.byteCeiling, Isize.max, Isize.numBits, h] <;>
              omega
          have byteCount : (String.ofList (codes.map Char.ofNat)).utf8ByteSize = codes.length := bytes
          unfold RenderValue.ResultFor at body
          have memory : s.memory_remaining = limits.memory_bytes := rfl
          simp only [RenderText.writeCalls, RenderText.appendCalls, RenderText.capacity, String.utf8ByteSize_empty, Nat.zero_add,
            byteCount, memory, le_min_iff, and_iff_left fitsCeiling] at body
          have origin : p.program.origin.operation.text p.program = .ok (toStr "string") := by
            rw [model]
            rfl
          have calledRun : evaluate.answer.observed polls s p.program limits.steps =
              LinearStringExtract.eval.finish_conversion s .String
                (CallInstructions.oneArgument (.Number a)) root.span := by
            have run := CallExecution.run_conversion_one borrowed cloned rangeClone stack root child a shape literal s
              limits.steps ⟨b₁⟩ ⟨b₂⟩ active₁ active₂
            simpa only [compiled, Std.bind_ok] using run
          have feed {packet : RenderValue.Packet}
              (called : LinearStringExtract.eval.finish_conversion s .String
                (CallInstructions.oneArgument (.Number a)) root.span = .ok packet) :
              evaluate.answer.observed polls s p.program limits.steps = .ok packet :=
            calledRun.trans called
          by_cases enough : codes.length ≤ limits.memory_bytes.val
          · simp only [ite_eq_left enough] at body
            have publish {packet} (called : LinearStringExtract.eval.finish_conversion s .String
                (CallInstructions.oneArgument (.Number a)) root.span = .ok packet) :
                ∃ text, Spelling (stored a) text ∧ Program.evaluate_with_context.observed polls p none ctx =
                  .ok (.Ok (.Value (.String text))) := by
              obtain ⟨text, left, preserved, _, eq⟩ := body.1 _ called
              cases eq
              have passed : OutcomeCall.eval.publication.validate (.String text) p.program.origin.span
                  (toStr "string") = .ok (.Ok ()) := by
                simp only [OutcomeCall.eval.publication.validate, PublicationExtract.eval.publication.validate,
                  PublicationExtract.value.Value.numeric_domain, Std.bind_ok]
              have spelling : Spelling (stored a) text := by
                unfold Spelling
                rw [show text.val.val.map (fun b => b.val) = codes from
                  preserved.trans (DecimalTextRenderingMath.plain_utf8 plain)]
                exact ⟨plain, length⟩
              have published : Program.evaluate_with_context.observed polls p none ctx =
                  .ok (.Ok (.Value (.String text))) := by
                apply expose.1
                simpa only [StackDelivery.success, s, start, initial, alloc.vec.Vec.new, alloc.vec.Vec.from_val,
                  List.length_nil, ↓reduceIte] using (StackDelivery.accepted origin (feed called) passed).1
              exact ⟨text, spelling, published⟩
            constructor
            · intro _ ran
              obtain ⟨packet, result⟩ := answer_returned take polls p i ctx limits config ran
              obtain ⟨text, spelling, published⟩ := publish (calledRun.symm.trans result)
              exact ⟨codes, plain, ite_eq_left enough ▸ ⟨text, spelling,
                Result.ok_injective (ran.symm.trans published)⟩⟩
            · intro ready
              obtain ⟨rendered, correct, returns⟩ := ready.2
              cases DecimalTextRenderingMath.plain_unique plain correct
              obtain ⟨⟨slice, same, appended⟩, shared⟩ := returns enough
              cases RenderText.bytes_unique pieceBytes same
              obtain ⟨packet, called⟩ := body.2 ⟨⟨appended, trivial⟩, shared⟩
              obtain ⟨_, _, published⟩ := publish called
              exact ⟨_, published⟩
          · simp only [ite_eq_right enough] at body
            have published := expose.2.2.1 _ (StackDelivery.diagnostic (feed (body.no_appends rfl)))
            exact ⟨fun _ ran => ⟨codes, plain, ite_eq_right enough ▸ Result.ok_injective (ran.symm.trans published)⟩,
              fun _ => ⟨_, published⟩⟩

theorem context (take : ProgramTake) (borrowed : CallLowering.BorrowedNone) (cloned : CallLowering.ClonedNone) (rangeClone : CallInstructions.RangeCloned) (lib : RenderValue.Library) (diag : PowerDiagnostics.Text) (c : DecimalConversion.Calls)
    (stack : CallLowering.Library) 
    (p : Program) (i : Inputs p) (ctx : EvaluationContext) (root child : Expr) (a : Number)
    (shape : root.kind = .Conversion .String (CallLowering.unaryArgs child))
    (literal : child.kind = .Number a) (compiled : LinearProgram.lower ⟨root, alloc.vec.Vec.new _⟩ = .ok p.program)
    (valid : Valid (stored a)) (reply : Bool) (checked : EvaluationContext.is_cancelled ctx = .ok reply)
    (limits : EvaluationLimits) (config : limitsOf p.environment = .ok limits) :
    let out := Program.evaluate_with_context p none ctx
    match guardLimit root child limits.steps reply reply with
    | some d => out = .ok (.Err (.Diagnostic (mark i.source.source_id d)))
    | none =>
      if reply then out = .ok (.Err .Cancelled)
      else (IsNarrow a ∨ WideCopyValue ∧ WideReads) →
        Run (ConstantReturns p 0 ∧ RenderReturns (stored a) limits.memory_bytes) out (fun r =>
          Rendered (stored a) limits.memory_bytes (fun text => r = .Ok (.Value (.String text)))
            (r = .Err (.Diagnostic (mark i.source.source_id (RenderText.limit root.span))))) := by
  have run := observed take borrowed cloned rangeClone lib diag c stack p i ctx root child a shape literal compiled valid
    Polls.fixed reply reply checked (fun _ => checked) limits config
  rw [fixed_program] at run
  cases reply <;> cases h : guardLimit root child limits.steps _ _ <;> simpa only [h, Bool.false_eq_true, ↓reduceIte] using run

theorem basic (take : ProgramTake) (borrowed : CallLowering.BorrowedNone) (cloned : CallLowering.ClonedNone) (rangeClone : CallInstructions.RangeCloned) (lib : RenderValue.Library) (diag : PowerDiagnostics.Text) (c : DecimalConversion.Calls)
    (stack : CallLowering.Library) 
    (unset : Unset) (view : Viewed (none : Option CancellationSignal))
    (heap : ∃ storage, DefaultStorage = .ok storage)
    (p : Program) (i : Inputs p) (root child : Expr) (a : Number)
    (shape : root.kind = .Conversion .String (CallLowering.unaryArgs child))
    (literal : child.kind = .Number a) (compiled : LinearProgram.lower ⟨root, alloc.vec.Vec.new _⟩ = .ok p.program)
    (valid : Valid (stored a))
    (limits : EvaluationLimits) (config : limitsOf p.environment = .ok limits) :
    let refused := fun d =>
      Program.evaluate p = .ok (.Err (.Diagnostic (mark i.source.source_id d))) ∧
      Program.evaluate_value p = .ok (.Err (.Runtime (.Diagnostic (mark i.source.source_id d))))
    match guardLimit root child limits.steps false false with
    | some d => refused d
    | none =>
      (IsNarrow a ∨ WideCopyValue ∧ WideReads) →
      Run (ConstantReturns p 0 ∧ RenderReturns (stored a) limits.memory_bytes) (Program.evaluate p) (fun r =>
        Rendered (stored a) limits.memory_bytes (fun text => r = .Ok (.Value (.String text)))
          (r = .Err (.Diagnostic (mark i.source.source_id (RenderText.limit root.span))))) ∧
      Run (ConstantReturns p 0 ∧ RenderReturns (stored a) limits.memory_bytes) (Program.evaluate_value p) (fun r =>
        Rendered (stored a) limits.memory_bytes (fun text => r = .Ok (.String text))
          (r = .Err (.Runtime (.Diagnostic (mark i.source.source_id (RenderText.limit root.span)))))) ∧
      ((∃ r, Program.evaluate p = .ok r) → (∃ r, Program.evaluate_value p = .ok r) →
        Rendered (stored a) limits.memory_bytes
          (fun text => Program.evaluate p = .ok (.Ok (.Value (.String text))) ∧
            Program.evaluate_value p = .ok (.Ok (.String text))) (refused (RenderText.limit root.span))) := by
  obtain ⟨ctx, made, _, checked⟩ := fresh unset view heap
  have contextual := context take borrowed cloned rangeClone lib diag c stack p i ctx root child a shape literal
    compiled valid false checked limits config
  have eq : Program.evaluate p = Program.evaluate_with_context p none ctx := by
    simp only [Program.evaluate, made, Std.bind_ok]
  dsimp only
  cases admission : guardLimit root child limits.steps false false with
  | some d =>
    have stopped : Program.evaluate p = .ok (.Err (.Diagnostic (mark i.source.source_id d))) := by
      rw [eq]
      simpa only [admission] using contextual
    exact ⟨stopped, (value_only p).2.2 _ stopped⟩
  | none =>
    intro readable
    rw [admission] at contextual
    have full := contextual readable
    rw [← eq] at full
    let failure := mark i.source.source_id (RenderText.limit root.span)
    have project r (ran : Program.evaluate p = .ok r) :
        Rendered (stored a) limits.memory_bytes
          (fun text => Program.evaluate p = .ok (.Ok (.Value (.String text))) ∧
            Program.evaluate_value p = .ok (.Ok (.String text)))
          (Program.evaluate p = .ok (.Err (.Diagnostic failure)) ∧
            Program.evaluate_value p = .ok (.Err (.Runtime (.Diagnostic failure)))) := by
      obtain ⟨codes, plain, output⟩ := full.1 r ran
      refine ⟨codes, plain, ?_⟩
      by_cases room : codes.length ≤ limits.memory_bytes.val
      · rw [ite_eq_left room] at output ⊢
        obtain ⟨text, spelling, same⟩ := output
        have value := ran.trans (congrArg Result.ok same)
        exact ⟨text, spelling, value, (value_only p).1 _ value⟩
      · rw [ite_eq_right room] at output ⊢
        have error := ran.trans (congrArg Result.ok output)
        exact ⟨error, (value_only p).2.2 _ error⟩
    refine ⟨full, ⟨?_, ?_⟩, ?_⟩
    · intro r ran
      have evaluated := ran
      unfold Program.evaluate_value at evaluated
      obtain ⟨_, fullRan, _⟩ := NumberStorageProof.bind_returned evaluated
      obtain ⟨codes, plain, output⟩ := project _ fullRan
      refine ⟨codes, plain, ?_⟩
      by_cases room : codes.length ≤ limits.memory_bytes.val
      · rw [ite_eq_left room] at output ⊢
        obtain ⟨text, spelling, _, got⟩ := output
        exact ⟨text, spelling, Result.ok_injective (ran.symm.trans got)⟩
      · rw [ite_eq_right room] at output ⊢
        exact Result.ok_injective (ran.symm.trans output.2)
    · intro ready
      obtain ⟨r, ran⟩ := full.2 ready
      obtain ⟨_, _, output⟩ := project r ran
      split at output
      · obtain ⟨_, _, _, got⟩ := output
        exact ⟨_, got⟩
      · exact ⟨_, output.2⟩
    · rintro ⟨r, ran⟩ _
      exact project r ran

end
end Feelite.ProgramString

#print axioms Feelite.ProgramString.observed
#print axioms Feelite.ProgramString.context
#print axioms Feelite.ProgramString.basic
