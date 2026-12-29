import ConversionCallStop
import ProgramSource
import StackDelivery
import RenderValue

namespace Feelite.ProgramString

open Aeneas Aeneas.Std RestatementView
open ProgramExtract
open program (Program)
open evaluation_context (CancellationSignal EvaluationContext)
open ProgramProof
open PowerBudgetExtract (Polls)
open OutcomeCall.«syntax».ast (Expr)
open OperandCall.alloc.rcs.arc (Arc)
open LinearStringExtract.eval.linear (LinearProgram)
open LinearStringExtract.eval.source_eval (evaluate)
open LinearStringExtract.eval.state (StepBudget)
open feelite.number (Number)
open PublicClassificationSpecIndependent (Publishable Allowed)
open DecimalTextRenderingSpec (Plain)

noncomputable section

def Valid (a : StoredValue) : Prop :=
  Publishable (RestatementView.value a.1) ∧ a.2 = .Ok ()

def Spelling (a : StoredValue) (text : Arc Str) : Prop :=
  let codes := text.val.val.map (fun b => b.val)
  Plain (RestatementView.value a.1) codes ∧ 1 ≤ codes.length ∧ codes.length ≤ 41

def Full (a : StoredValue) (out : StackDelivery.Returned) : Prop :=
  ∃ text, Spelling a text ∧ out = .ok (.Ok (.Value (.String text)))

def Both (p : Program) (a : StoredValue) : Prop :=
  ∃ text, Spelling a text ∧ Program.evaluate p = .ok (.Ok (.Value (.String text))) ∧
    Program.evaluate_value p = .ok (.Ok (.String text))

private theorem debit (poll : Polls) (pc : U32) (s : PowerBudgetExtract.eval.state.Evaluation)
    (before : StepBudget) (positive : 0 < before.remaining.val)
    (checked : poll pc s.context = .ok false) :
    ∃ after, StepBudget.spend_step.observed poll pc before s.context = .ok (.Ok (), after) ∧
      after.remaining.val = before.remaining.val - 1 := by
  have spec := Usize.checked_sub_bv_spec before.remaining 1#usize
  cases sub : Usize.checked_sub before.remaining 1#usize with
  | none =>
    rw [sub] at spec
    scalar_tac
  | some remaining =>
    rw [sub] at spec
    refine ⟨⟨remaining⟩, ?_, by scalar_tac⟩
    simp only [StepBudget.spend_step.observed, checked, Std.bind_ok, Bool.false_eq_true,
      ↓reduceIte, lift, sub]

private theorem cancelled_step (poll : Polls) (pc : U32) (s : PowerBudgetExtract.eval.state.Evaluation)
    (budget : StepBudget) (checked : poll pc s.context = .ok true) :
    StepBudget.spend_step.observed poll pc budget s.context = .ok (.Err .Cancelled, budget) := by
  simp only [StepBudget.spend_step.observed, checked, Std.bind_ok, ↓reduceIte]

theorem observed (take : ProgramTake) (borrowed : CallLowering.BorrowedNone) (cloned : CallLowering.ClonedNone) (rangeClone : CallInstructions.RangeCloned) (lib : RenderValue.Library) (diag : PowerDiagnostics.Text) (c : DecimalConversion.Calls)
    (stack : CallLowering.Library) 
    (p : Program) (i : Inputs p) (ctx : EvaluationContext) (root child : Expr) (a : Number)
    (shape : root.kind = .Conversion .String (CallLowering.unaryArgs child))
    (literal : child.kind = .Number a) (compiled : LinearProgram.lower root = .ok p.program)
    (valid : Valid (stored a)) (polls : Polls) (x y : Bool)
    (copyReply : polls 0#u32 ctx = .ok x) (callReply : x = false → polls 1#u32 ctx = .ok y) :
    let out := Program.evaluate_with_context.observed polls p none ctx
    if x then out = .ok (.Err .Cancelled)
    else if y then Run (ConstantReturns p 0) out (· = .Err .Cancelled)
    else (IsNarrow a ∨ WideCopyValue ∧ WideReads) →
      Run (ConstantReturns p 0) out (fun r => Full (stored a) (.ok r)) := by
  have lowered := CallLowering.lower_conversion_one borrowed cloned stack root child a shape literal
  have model := Result.ok_injective (compiled.symm.trans lowered)
  obtain ⟨n, cost⟩ := units
  let s := start i ctx n
  have expose := returned take polls p i ctx n cost
  cases x with
  | true =>
    apply expose.2.2.2
    apply StackDelivery.stopped (poll := polls) (next := s)
    rw [model]
    exact CallExecution.stop_conversion_copy polls root child a s _
      (cancelled_step polls 0#u32 s _ copyReply)
  | false =>
    obtain ⟨b₁, guard₁, count₁⟩ := debit polls 0#u32 s ⟨1000000#usize⟩ (by decide) copyReply
    cases y with
    | true =>
      have stopped : Program.evaluate_with_context.observed polls p none ctx = .ok (.Err .Cancelled) := by
        apply expose.2.2.2
        apply StackDelivery.stopped (poll := polls) (next := s)
        rw [model]
        exact CallExecution.stop_conversion_call polls stack root child a s b₁ b₁ guard₁
          (cancelled_step polls 1#u32 s b₁ (callReply rfl))
      exact ⟨fun _ run => Result.ok_injective (run.symm.trans stopped), fun _ => ⟨_, stopped⟩⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      intro readable
      obtain ⟨b₂, guard₂, _⟩ := debit polls 1#u32 s b₁ (by scalar_tac) (callReply rfl)
      have allowed : Allowed (RestatementView.value (stored a).1) (stored a).2 := by
        have domain : (stored a).2 = .Ok () := valid.2
        rw [domain]
        exact valid.1
      have reads : IsNarrow a ∨ WideReads :=
        readable.imp id (fun wide => wide.2)
      obtain ⟨codes, text, plain, bytes, body⟩ :=
        (RenderValue.number lib diag c s root.span (CallInstructions.oneArgument (.Number a))
          a rfl allowed reads).1 valid.1
      have run := CallExecution.run_conversion_one borrowed cloned rangeClone stack root child a shape literal s s
        b₁ b₂ (.Ok (.String text)) guard₁ guard₂ body
      have evaluated : evaluate.answer.observed polls s p.program = .ok (.Ok (.String text), s) := by
        simpa only [compiled, bind_tc_ok] using run
      have origin : p.program.origin.operation.text p.program = .ok (toStr "string") := by
        rw [model]
        rfl
      have passed : OutcomeCall.eval.publication.validate (.String text) p.program.origin.span
          (toStr "string") = .ok (.Ok ()) := by
        simp only [OutcomeCall.eval.publication.validate, PublicationExtract.eval.publication.validate,
          PublicationExtract.value.Value.numeric_domain, Std.bind_ok]
      have spelling : Spelling (stored a) text := by
        unfold Spelling
        rw [bytes]
        exact ⟨plain, DecimalTextRenderingMath.plain_length valid.1 plain⟩
      have published : Program.evaluate_with_context.observed polls p none ctx =
          .ok (.Ok (.Value (.String text))) := by
        apply expose.1
        simpa only [StackDelivery.success, s, start, initial, alloc.vec.Vec.new, alloc.vec.Vec.from_val,
          List.length_nil, ↓reduceIte] using (StackDelivery.accepted origin evaluated passed).1
      exact ⟨fun _ run => ⟨text, spelling, run.symm.trans published⟩, fun _ => ⟨_, published⟩⟩

theorem context (take : ProgramTake) (borrowed : CallLowering.BorrowedNone) (cloned : CallLowering.ClonedNone) (rangeClone : CallInstructions.RangeCloned) (lib : RenderValue.Library) (diag : PowerDiagnostics.Text) (c : DecimalConversion.Calls)
    (stack : CallLowering.Library) 
    (p : Program) (i : Inputs p) (ctx : EvaluationContext) (root child : Expr) (a : Number)
    (shape : root.kind = .Conversion .String (CallLowering.unaryArgs child))
    (literal : child.kind = .Number a) (compiled : LinearProgram.lower root = .ok p.program)
    (valid : Valid (stored a)) (reply : Bool) (checked : EvaluationContext.is_cancelled ctx = .ok reply) :
    let out := Program.evaluate_with_context p none ctx
    if reply then out = .ok (.Err .Cancelled)
    else (IsNarrow a ∨ WideCopyValue ∧ WideReads) →
      Run (ConstantReturns p 0) out (fun r => Full (stored a) (.ok r)) := by
  have run := observed take borrowed cloned rangeClone lib diag c stack p i ctx root child a shape literal compiled valid
    Polls.fixed reply reply checked (fun _ => checked)
  rw [fixed_program] at run
  cases reply <;> exact run

theorem basic (take : ProgramTake) (borrowed : CallLowering.BorrowedNone) (cloned : CallLowering.ClonedNone) (rangeClone : CallInstructions.RangeCloned) (lib : RenderValue.Library) (diag : PowerDiagnostics.Text) (c : DecimalConversion.Calls)
    (stack : CallLowering.Library) 
    (unset : Unset) (view : Viewed (none : Option CancellationSignal))
    (heap : ∃ storage, DefaultStorage = .ok storage)
    (p : Program) (i : Inputs p) (root child : Expr) (a : Number)
    (shape : root.kind = .Conversion .String (CallLowering.unaryArgs child))
    (literal : child.kind = .Number a) (compiled : LinearProgram.lower root = .ok p.program)
    (valid : Valid (stored a)) :
    (IsNarrow a ∨ WideCopyValue ∧ WideReads) →
    Run (ConstantReturns p 0) (Program.evaluate p)
      (fun r => Full (stored a) (.ok r)) ∧
    Run (ConstantReturns p 0) (Program.evaluate_value p)
      (fun r => ∃ text, Spelling (stored a) text ∧ r = .Ok (.String text)) ∧
    ((∃ r, Program.evaluate p = .ok r) → (∃ r, Program.evaluate_value p = .ok r) → Both p (stored a)) := by
  intro readable
  obtain ⟨ctx, made, _, checked⟩ := fresh unset view heap
  have full : Run (ConstantReturns p 0) (Program.evaluate p) (fun r => Full (stored a) (.ok r)) := by
    simp only [Program.evaluate, made, Std.bind_ok]
    exact context take borrowed cloned rangeClone lib diag c stack p i ctx root child a shape literal compiled valid false checked readable
  have project r (ran : Program.evaluate p = .ok r) :
      ∃ text, Spelling (stored a) text ∧ Program.evaluate p = .ok (.Ok (.Value (.String text))) ∧
        Program.evaluate_value p = .ok (.Ok (.String text)) := by
    obtain ⟨text, bytes, result⟩ := full.1 r ran
    have evaluated := ran.trans result
    exact ⟨text, bytes, evaluated, (value_only p).1 _ evaluated⟩
  refine ⟨full, ⟨?_, ?_⟩, ?_⟩
  · intro r ran
    have evaluated := ran
    unfold Program.evaluate_value at evaluated
    obtain ⟨_, fullRan, _⟩ := NumberStorageProof.bind_returned evaluated
    obtain ⟨text, bytes, _, output⟩ := project _ fullRan
    exact ⟨text, bytes, Result.ok_injective (ran.symm.trans output)⟩
  · intro ready
    obtain ⟨r, ran⟩ := full.2 ready
    obtain ⟨_, _, _, output⟩ := project r ran
    exact ⟨_, output⟩
  · rintro ⟨r, ran⟩ _
    exact project r ran

end
end Feelite.ProgramString

#print axioms Feelite.ProgramString.observed
#print axioms Feelite.ProgramString.context
#print axioms Feelite.ProgramString.basic
