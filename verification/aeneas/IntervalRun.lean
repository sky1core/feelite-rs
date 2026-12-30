import IntervalInstructions

namespace Feelite.IntervalRun

open Aeneas Aeneas.Std
open OperandCall.value (Value)
open PowerBudgetExtract.eval.state (Evaluation)
open PowerBudgetExtract.evaluation_context (EvaluationContext)
open LinearIntervalExtract.eval.linear (LinearProgram Operand Site)
open LinearIntervalExtract.eval.source_eval (Machine run_next step)
open LinearIntervalExtract.eval.state (StepBudget)
open IntervalInstructions

noncomputable section

theorem run_stop (s : Evaluation) (p : LinearProgram)
    (m next : Machine) (b left : StepBudget) (failure : Failure)
    (refused : step s p m b = .ok (.Err failure, s, next, left)) :
    run_next.answer s p m b = .ok (.Err failure, s) := by
  rw [run_next.answer_next]
  simp only [refused, Std.bind_ok, Std.uncurry_apply_pair, core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from,
    bind_tc_ok]

theorem run_continue (s : Evaluation) (p : LinearProgram)
    (m next : Machine) (b left : StepBudget)
    (moved : step s p m b = .ok (.Ok .Continue, s, next, left)) :
    run_next.answer s p m b = run_next.answer s p next left := by
  conv => lhs; rw [run_next.answer_next]
  simp only [moved, Std.bind_ok, Std.uncurry_apply_pair, core.result.Result.Insts.CoreOpsTry.branch]

theorem run_start (s : Evaluation) (p : LinearProgram) (m : Machine) (b : StepBudget)
    (initial : Machine.new p (.new _) = .ok m) (budget : StepBudget.new = .ok b) :
    LinearIntervalExtract.eval.source_eval.evaluate.answer s p = run_next.answer s p m b := by
  simp only [LinearIntervalExtract.eval.source_eval.evaluate.answer_start, initial, budget, Std.bind_ok]

theorem run_finish (s : Evaluation) (p : LinearProgram)
    (m cleared : Machine) (b : StepBudget) (site : Site) (dest pc : U32) (v : Value)
    (atSite : instructionAt p m (.Finish dest) site)
    (advance : (m.pc + 1#u32 : Result U32) = .ok pc)
    (take : Machine.take_temp {m with pc} dest = .ok (v, cleared)) :
    run_next.answer s p m b = .ok (.Ok v, s) := by
  rw [run_next.answer_next]
  simp only [step_finish s p m b site dest pc atSite advance, take, Std.bind_ok,
    Std.uncurry_apply_pair, core.result.Result.Insts.CoreOpsTry.branch]

theorem input_refused (s : Evaluation) (p : LinearProgram)
    (m : Machine) (before after : StepBudget) (site : Site) (dest slot key pc : U32)
    (nameArc : OperandCall.alloc.rcs.arc.Arc Str) (spelling : Str) (failure : Failure)
    (loaded : instructionAt p m (.Input dest slot key) site)
    (admitted : before.spend_step s.context = .ok (.Ok (), after))
    (offset : (m.pc + 1#u32 : Result U32) = .ok pc)
    (stored : alloc.vec.Vec.index
      (core.slice.index.SliceIndexUsizeSlice (OperandCall.alloc.rcs.arc.Arc Str))
      p.names (UScalar.cast .Usize key) = .ok nameArc)
    (named : LinearIntervalExtract.alloc.rcs.arc.Arc.Insts.CoreOpsDerefDeref.deref
      alloc.alloc.Global nameArc = .ok spelling)
    (lookup : LinearIntervalExtract.eval.eval_host s site.span (UScalar.cast .Usize slot) spelling =
      .ok (.Err failure)) :
    run_next.answer s p m before = .ok (.Err failure, s) := by
  apply run_stop s p m {m with pc} before after failure
  rw [step_input s p m before site dest slot key loaded]
  simp only [admitted, offset, stored, named, lookup, Std.bind_ok, Std.uncurry_apply_pair]

section Rows

variable (s : Evaluation) (p : LinearProgram)
  (dest id : U32) (operand : Operand) (rowFailure : Failure → Prop)

def AtRow (m : Machine) (site : Site) : Prop :=
  instructionAt p m (.Outlined (.IterationNext dest operand id)) site

inductive ResultOfRows (value : Value) : Outcome Value → Prop
  | complete : ResultOfRows value (.Ok value)
  | row_limit (e : Failure) (limited : rowFailure e) : ResultOfRows value (.Err e)
  | exhausted (m : Machine) (site : Site) (op : Str)
      (atSite : AtRow p dest id operand m site) (label : site.operation.text p = .ok op) :
      ResultOfRows value (.Err (IntervalInstructions.exhausted site op))

theorem rows
    (text : PowerDiagnostics.Text) (poll : EvaluationContext.is_cancelled s.context = .ok false)
    (invariant : Nat → Machine → Prop) (value : Value) (validValue : Prop)
    (closed : ∀ m, invariant 0 m → ∃ site pc cleared,
      instructionAt p m (.Finish dest) site ∧ (m.pc + 1#u32 : Result U32) = .ok pc ∧
      Machine.take_temp {m with pc} dest = .ok (value, cleared) ∧ validValue)
    (atRow : ∀ i m, invariant (i + 1) m →
      ∃ site op, AtRow p dest id operand m site ∧ site.operation.text p = .ok op)
    (advance : ∀ i m b, invariant (i + 1) m → 0 < b.remaining.val →
      (∃ m' b', step s p m b = .ok (.Ok .Continue, s, m', b') ∧
        b'.remaining.val + 1 = b.remaining.val ∧ invariant i m') ∨
      (∃ e m' b', rowFailure e ∧ step s p m b = .ok (.Err e, s, m', b')))
    (remaining : Nat) (m : Machine) (b : StepBudget) (ready : invariant remaining m) :
    ∃ result, ResultOfRows p dest id operand rowFailure value result ∧
      run_next.answer s p m b = .ok (result, s) ∧
      (result = .Ok value → remaining ≤ b.remaining.val ∧ validValue) := by
  induction remaining generalizing m b with
  | zero =>
    obtain ⟨site, pc, cleared, atFinish, next, take, valid⟩ := closed m ready
    exact ⟨.Ok value, .complete, run_finish s p m cleared b site dest pc value atFinish next take,
      fun _ => ⟨Nat.zero_le _, valid⟩⟩
  | succ remaining ih =>
    by_cases empty : b.remaining.val = 0
    · obtain ⟨site, op, atSite, label⟩ := atRow remaining m ready
      exact ⟨_, .exhausted m site op atSite label,
        run_stop s p m m b b _ (next_exhausted text s p m b site dest id operand atSite poll empty op label),
        fun eq => by cases eq⟩
    · rcases advance remaining m b ready (Nat.pos_of_ne_zero empty) with
        ⟨m', b', moved, debit, next⟩ | ⟨failure, m', b', limited, refused⟩
      · obtain ⟨result, status, ran, count⟩ := ih m' b' next
        refine ⟨result, status, (run_continue s p m m' b b' moved).trans ran, ?_⟩
        intro returned
        obtain ⟨used, valid⟩ := count returned
        exact ⟨by omega, valid⟩
      · exact ⟨_, .row_limit failure limited, run_stop s p m m' b b' failure refused, fun eq => by cases eq⟩

end Rows
end
end Feelite.IntervalRun
