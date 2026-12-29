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
open PowerBudgetExtract (Poll)
open PowerBudgetExtract.eval.state (Evaluation)
open LinearCountExtract.eval.source_eval (evaluate run_next argument_kinds)
open LinearCountExtract.eval.state (StepBudget)
open CallInstructions CallLowering CountInstructions CountLowering
open OrderingEvaluation (Reads SharedCopy Key SlotFits slot_roundtrip readName Loaded
  guard_active input_loaded input_cancelled start_run finish_instruction next_instruction
  instruction_failure)
open CountDispatch (function correct)

noncomputable section

theorem run (rangeClone : CallInstructions.RangeCloned) (asRef : CallInstructions.AsRefNone) (lib : CountDispatch.Library)
    (shared : SharedCopy) (s : Evaluation)
    (poll : U32 → Poll) (root child : Expr)
    (slot : Usize) (hostKey : Key) (label : Str) (xs : Collection Value)
    (fits : SlotFits slot)
    (named : readName hostKey = .ok label) (found : Reads s.input slot (some (.List xs)))
    (text : PowerDiagnostics.Text)
    (x y : Bool) (first : poll 0#u32 s.context = .ok x)
    (second : x = false → poll 1#u32 s.context = .ok y) :
    let p := hostCall root child function (toStr "count") slot hostKey
    if x || y then evaluate.answer.observed poll s p = .ok (.Err (.Runtime .Cancelled), s)
    else ∃ n, correct xs n ∧ RestatementView.IsNarrow n ∧ evaluate.answer.observed poll s p = .ok (.Ok (.Number n), s) := by
  let p := hostCall root child function (toStr "count") slot hostKey
  let m₀ := registers 0#u32 (vector [.Null, .Null])
  let m₁ := registers 1#u32 (vector [.Null, .List xs])
  let b₀ : StepBudget := ⟨1000000#usize⟩
  let b₁ : StepBudget := ⟨999999#usize⟩
  let b₂ : StepBudget := ⟨999998#usize⟩
  have beginRun {answer : Outcome Value}
      (run : run_next.answer.observed poll s p m₀ b₀ = .ok (answer, s)) :
      evaluate.answer.observed poll s p = .ok (answer, s) :=
    start_run (initial_two rfl) initial_budget run
  have input : Loaded p m₀ (.Input 1#u32 (UScalar.cast .U32 slot) 0#u32) (site child) :=
    ⟨index_vector _ _ rfl rfl, index_vector _ _ rfl rfl⟩
  cases x with
  | true =>
    simp only [Bool.true_or, ↓reduceIte]
    exact beginRun (input_cancelled input first)
  | false =>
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
      shared input (guard_active (site child) p first (debit _ _ rfl)) (pc := 1#u32) rfl nameAt named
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
      simp only [Bool.false_or, ↓reduceIte]
      have stop : StepBudget.spend_step.observed (poll 1#u32) b₁ s.context =
          .ok (.Err .Cancelled, b₁) := call_cancelled (second rfl)
      rw [guarded_cancelled stop] at callStep
      exact beginRun (lookup.trans (instruction_failure (n := m₁) (c := b₁) callStep))
    | false =>
      simp only [Bool.false_or, Bool.false_eq_true, ↓reduceIte]
      have active : StepBudget.spend_step.observed (poll 1#u32) b₁ s.context =
          .ok (.Ok (), b₂) := call_admitted (second rfl) rfl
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
