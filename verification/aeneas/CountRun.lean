import CountBinding
import CountLowering
import CountDispatch
import CountInstructions
import OrderingLoop
import OrderingReads

namespace Feelite.CountRun

open Aeneas Aeneas.Std
open BoundarySpec (Outcome)
open OperandCall.value (Collection Value)
open OutcomeCall.«syntax».ast (Expr)
open feelite.diagnostic (Diagnostic Span)
open PowerBudgetExtract (Poll)
open PowerBudgetExtract.eval.state (Evaluation)
open LinearCountExtract.eval.source_eval (evaluate run_next argument_kinds step_refusal)
open LinearCountExtract.eval.state (StepBudget)
open CallInstructions CallLowering CountInstructions CountLowering
open OrderingEvaluation (Reads SharedCopy Key SlotFits slot_roundtrip readName Loaded
  guard_active input_loaded input_cancelled start_run finish_instruction next_instruction
  instruction_failure input_refused checked)
open CountDispatch (function correct)

open private make from PowerDiagnostics

noncomputable section

private def limit (span : Span) (operationName : Str) : Diagnostic :=
  ⟨span, .Borrowed (toStr "RESOURCE_LIMIT"), operationName,
    toStr "evaluated expression limit exceeded", none, toStr ""⟩

def guardLimit (root child : Expr) (steps : Usize) (x y : Bool) : Option Diagnostic :=
  if x then none
  else match Usize.checked_sub steps 1#usize with
    | none => some (limit child.span (toStr "evaluate"))
    | some left =>
      if y then none
      else match Usize.checked_sub left 1#usize with
        | none => some (limit root.span (toStr "count"))
        | some _ => none

private theorem rendered_limit (text : PowerDiagnostics.Text)
    (p : LinearCountExtract.eval.linear.LinearProgram) (span : Span) (operationName : Str) :
    step_refusal .Limit ⟨span, .Static operationName⟩ p = .ok (.Failure (limit span operationName)) := by
  have printed : Std.bind (feelite.diagnostic.Diagnostic.new
      (core.convert.IntoFrom feelite.alloc.string.String.Insts.CoreConvertFromShared0Str)
      span (toStr "RESOURCE_LIMIT") (toStr "evaluated expression limit exceeded"))
      (fun d => d.at_operation operationName) = .ok (limit span operationName) := by
    simp only [make text, feelite.diagnostic.Diagnostic.at_operation, core.convert.IntoFrom.into,
      text.2.1, Std.bind_ok, limit]
  simp only [step_refusal, LinearCountExtract.eval.linear.Operation.text, Std.bind_ok]
  rw [← Std.bind_assoc]
  change Std.bind
    (Std.bind _ (fun d => feelite.diagnostic.Diagnostic.at_operation d operationName))
    _ = _
  rw [printed, Std.bind_ok]
  rfl

private theorem guard (poll : Poll) (s : Evaluation) (steps : Usize)
    (clear : poll s.context = .ok false) :
    StepBudget.spend_step.observed poll ⟨steps⟩ s.context =
      match Usize.checked_sub steps 1#usize with
      | none => .ok (.Err .Limit, ⟨steps⟩)
      | some left => .ok (.Ok (), ⟨left⟩) := by
  cases h : Usize.checked_sub steps 1#usize <;>
    simp only [StepBudget.spend_step.observed, clear, Std.bind_ok, Bool.false_eq_true, ↓reduceIte, lift, h]

theorem run (rangeClone : CallInstructions.RangeCloned) (asRef : CallInstructions.AsRefNone) (lib : CountDispatch.Library)
    (shared : SharedCopy) (s : Evaluation)
    (poll : U32 → Poll) (root child : Expr)
    (slot : Usize) (hostKey : Key) (label : Str) (xs : Collection Value)
    (fits : SlotFits slot)
    (named : readName hostKey = .ok label) (found : Reads s.input slot (some (.List xs)))
    (text : PowerDiagnostics.Text)
    (steps : Usize) (x y : Bool) (first : poll 0#u32 s.context = .ok x)
    (second : x = false → poll 1#u32 s.context = .ok y) :
    let p := hostCall root child function (toStr "count") slot hostKey
    let out := evaluate.answer.observed poll s p steps
    match guardLimit root child steps x y with
    | some d => out = .ok (.Err (.Failure d), s)
    | none =>
      if x || y then out = .ok (.Err (.Runtime .Cancelled), s)
      else ∃ n, correct xs n ∧ RestatementView.IsNarrow n ∧ out = .ok (.Ok (.Number n), s) := by
  let p := hostCall root child function (toStr "count") slot hostKey
  let m₀ := registers 0#u32 (vector [.Null, .Null])
  let m₁ := registers 1#u32 (vector [.Null, .List xs])
  let b₀ : StepBudget := ⟨steps⟩
  have beginRun {answer : Outcome Value}
      (run : run_next.answer.observed poll s p m₀ b₀ = .ok (answer, s)) :
      evaluate.answer.observed poll s p steps = .ok (answer, s) :=
    start_run (initial_two rfl) (initial_budget steps) run
  have input : Loaded p m₀ (.Input 1#u32 (UScalar.cast .U32 slot) 0#u32) (site child) :=
    ⟨index_vector _ _ rfl rfl, index_vector _ _ rfl rfl⟩
  cases x with
  | true =>
    simp only [guardLimit, Bool.true_or, ↓reduceIte]
    exact beginRun (input_cancelled input first)
  | false =>
    cases paid₁ : Usize.checked_sub steps 1#usize with
    | none =>
      simp only [guardLimit, Bool.false_eq_true, ↓reduceIte, paid₁]
      have stop := guard (poll 0#u32) s steps first
      simp only [paid₁] at stop
      apply beginRun (input_refused input ?_)
      change checked (poll 0#u32) ⟨steps⟩ s.context ⟨child.span, .Static (toStr "evaluate")⟩ p = _
      simp only [checked, stop, Std.bind_ok, Std.uncurry_apply_pair,
        rendered_limit text p child.span (toStr "evaluate")]
      rfl
    | some left =>
      let b₁ : StepBudget := ⟨left⟩
      have nameAt : Index p.names 0#u32 = .ok hostKey := index_vector _ _ rfl rfl
      have write := write_at 1#u32 1#u32 1 .Null (.List xs) (items := [.Null, .Null])
        (bound := by simp; scalar_tac) rfl (zero_register _) (by scalar_tac)
      have loaded : Reads s.input (UScalar.cast .Usize (UScalar.cast .U32 slot)) (some (.List xs)) := by
        rw [slot_roundtrip slot fits]
        exact found
      have writeInput : ({ m₀ with pc := 1#u32 }).write 1#u32 (.List xs) = .ok m₁ := by
        change (registers 1#u32 (vector [.Null, .Null])).write 1#u32 (.List xs) =
          .ok (registers 1#u32 (vector [.Null, .List xs]))
        simpa only [List.set] using write
      have lookup := input_loaded (poll := poll) (s := s) (b := b₀) (c := b₁)
        shared input (guard_active (site child) p first paid₁) (pc := 1#u32) rfl nameAt named
        loaded trivial trivial text writeInput
      have callAt : At p 1#u32 (.Call 0#u32 1#u32 0#u32) ⟨root.span, .Static (toStr "count")⟩ :=
        ⟨index_vector _ _ rfl rfl, index_vector _ _ rfl rfl⟩
      have entry : Index p.calls 0#u32 = .ok ⟨.Builtin function, 1#u32, none⟩ :=
        index_vector _ _ rfl rfl
      have callStep := step_builtin (program := p) rangeClone asRef (poll 1#u32) s b₁
        0#u32 1#u32 0#u32 1#u32 function (toStr "count") oneWindow (oneArgument (.List xs))
        (machine := m₁) callAt entry rfl (single_window 1#u32 .Null (.List xs))
      cases y with
      | true =>
        simp only [guardLimit, Bool.false_or, Bool.false_eq_true, ↓reduceIte, paid₁]
        have stop : StepBudget.spend_step.observed (poll 1#u32) b₁ s.context =
            .ok (.Err .Cancelled, b₁) := call_cancelled (second rfl)
        rw [guarded_cancelled stop] at callStep
        exact beginRun (lookup.trans (instruction_failure (n := m₁) (c := b₁) callStep))
      | false =>
        have check := guard (poll 1#u32) s left (second rfl)
        cases paid₂ : Usize.checked_sub left 1#usize with
        | none =>
          simp only [guardLimit, Bool.false_eq_true, ↓reduceIte, paid₁, paid₂]
          have stop : StepBudget.spend_step.observed (poll 1#u32) b₁ s.context =
              .ok (.Err .Limit, b₁) := by simpa only [paid₂] using check
          rw [guarded_refused stop (rendered_limit text p root.span (toStr "count"))] at callStep
          exact beginRun (lookup.trans (instruction_failure (n := m₁) (c := b₁) callStep))
        | some remaining =>
          simp only [guardLimit, Bool.false_or, Bool.false_eq_true, ↓reduceIte, paid₁, paid₂]
          let b₂ : StepBudget := ⟨remaining⟩
          have active : StepBudget.spend_step.observed (poll 1#u32) b₁ s.context =
              .ok (.Ok (), b₂) := by simpa only [paid₂] using check
          obtain ⟨n, result, narrow, invoke⟩ := CountDispatch.runNarrow lib root.span (toStr "count") xs
          rw [guarded_admitted (pc := 2#u32) active rfl] at callStep
          change _ = callOutcome (registers 2#u32 (vector [.Null, .List xs])) oneWindow 0#u32 b₂
            (Std.bind (argument_kinds (oneArgument (.List xs))) _) at callStep
          have body : (Std.bind (argument_kinds (oneArgument (.List xs))) fun kinds =>
              LinearCountExtract.eval.eval_builtin_values s root.span function (toStr "count")
                ⟨oneArgument (.List xs), kinds, none⟩) = .ok (.Ok (.Number n), s) := by
            erw [list_kind, Std.bind_ok]
            exact invoke s
          rw [body] at callStep
          let m₂ := registers 2#u32 (vector [.Number n, .Null])
          have writeResult := write_at 2#u32 0#u32 0 .Null (.Number n) (items := [.Null, .Null])
            (bound := by simp; scalar_tac) rfl (zero_register _) (by scalar_tac)
          have callRun : run_next.answer.observed poll s p m₁ b₁ =
              run_next.answer.observed poll s p m₂ b₂ := by
            apply next_instruction (n := m₂) (c := b₂)
            change LinearCountExtract.eval.source_eval.step.observed (poll 1#u32) s p m₁ b₁ =
              .ok (.Ok .Continue, s, registers 2#u32 (vector [.Number n, .Null]), b₂)
            simpa only [callOutcome, Std.bind_ok, Std.uncurry_apply_pair, clear_one, writeOutcome,
              writeResult, List.set] using callStep
          have halt : Loaded p m₂ (.Finish 0#u32) ⟨root.span, .Static (toStr "count")⟩ :=
            ⟨index_vector _ _ rfl rfl, index_vector _ _ rfl rfl⟩
          have taken := take_at 3#u32 0#u32 0 (.Number n) (items := [.Number n, .Null])
            (bound := by simp; scalar_tac) rfl (zero_register _) (by scalar_tac)
          exact ⟨n, result, narrow, beginRun (lookup.trans (callRun.trans (finish_instruction halt rfl taken)))⟩

end
end Feelite.CountRun
