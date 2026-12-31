import ProgramStart
import BinarySlots
import NumberStorageProof

namespace Feelite.ProgramProof

open Aeneas Aeneas.Std RestatementView
open ProgramExtract
open program (Program Evaluator)
open environment (Environment PreparedInput)
open evaluation_context (EvaluationContext)
open LinearExactExtract.eval.linear (LinearProgram)
open LinearExactExtract.eval.source_eval (evaluate)
open OperandCall.value (Value)

noncomputable section

private def Emptied {T : Type} (reset : T → T) (x : Result T) : Prop :=
  x = (do let reply ← x; .ok (reset reply))

private theorem Emptied.ok {T : Type} {reset : T → T} {reply : T}
    (h : reset reply = reply) : Emptied reset (.ok reply) := by
  simp only [Emptied, Std.bind_ok, h]

private theorem Emptied.of_bind {S T : Type} {reset : T → T}
    {x : Result S} {f : S → Result T} (each : ∀ s, Emptied reset (f s)) :
    Emptied reset (Std.bind x f) := by
  unfold Emptied at *
  rw [Std.bind_assoc]
  exact congrArg (Std.bind x) (funext each)

private theorem Emptied.of_emptied {S T : Type} {clear : S → S} {reset : T → T}
    {x : Result S} {f : S → Result T} (first : Emptied clear x)
    (each : ∀ s, Emptied reset (f (clear s))) :
    Emptied reset (Std.bind x f) := by
  unfold Emptied at first
  rw [first, Std.bind_assoc]
  refine .of_bind fun reply => ?_
  simpa only [Std.bind_ok] using each reply

private theorem host_emptied
    (input : Option (feelite.alloc.rcs.arc.Arc environment.PreparedInputData))
    (ctx : EvaluationContext) (e : LinearProgram) (env : Option Environment)
    (slots : feelite.number.WideSlots) :
    Emptied (fun (reply, _, slots) => (reply, .new _, slots))
      (ProgramExtract.eval.evaluate_host_aware e input env ctx (.new _) slots) := by
  unfold ProgramExtract.eval.evaluate_host_aware
  simp only [ProgramExtract.eval.source_eval.evaluate, LinearExactExtract.eval.source_eval.evaluate.emptied,
    Std.bind_assoc]
  refine .of_bind fun ⟨_, _⟩ => ?_
  simp only [Std.uncurry_apply_pair]
  refine .of_bind fun ⟨_, _⟩ => ?_
  simp only [Std.uncurry_apply_pair]
  refine .of_bind fun ⟨_, _⟩ => ?_
  simp only [Std.uncurry_apply_pair, Std.bind_ok]
  refine .of_bind fun result => ?_
  rcases result with _ | (_ | _ | _ | _)
  case Ok => exact .of_bind fun plain => by cases plain <;> exact .ok rfl
  all_goals first | exact .ok rfl | exact .of_bind fun _ => .ok rfl

private theorem run_emptied (ctx : EvaluationContext) (p : Program) (input : Option PreparedInput) :
    Emptied (fun (reply, evaluator) => (reply, { evaluator with registers := .new _ }))
      (Program.run p input ctx ⟨.new _, emptyWideSlots⟩) := by
  unfold Program.run
  cases input
  case' none =>
    refine .of_bind fun _ => .of_bind fun _ => .of_emptied (host_emptied _ _ _ _ _) ?_
  case' some =>
    refine .of_bind fun _ => .of_bind fun same => ?_
    cases same
    case false => exact .ok rfl
    refine .of_bind fun _ => .of_emptied (host_emptied _ _ _ _ _) ?_
  all_goals
    intro ⟨reply, _, _⟩
    simp only [Std.uncurry_apply_pair]
    rcases reply with (_ | _ | _ | _) | (_ | _ | _ | _ | _ | _ | _) <;>
      repeat first | exact .ok rfl | refine .of_bind fun _ => ?_

theorem evaluator_new :
    Evaluator.new = .ok ⟨.new _, ⟨Array.make 8#usize (List.replicate 8 none), 0#usize⟩⟩ :=
  initial_evaluator

theorem evaluator_registers (ctx : EvaluationContext) (p : Program) (input : Option PreparedInput) :
    let reused := Evaluator.evaluate ⟨.new _, emptyWideSlots⟩ p input ctx
    (do
      let (reply, evaluator) ← reused
      .ok (reply, evaluator.registers)) =
      (do
        let reply ← p.evaluate_with_context input ctx
        .ok (reply, alloc.vec.Vec.new _)) := by
  dsimp only
  unfold Evaluator.evaluate Program.evaluate_with_context
  simp only [initial_evaluator, Std.bind_ok, Std.bind_assoc]
  have run := run_emptied ctx p input
  unfold Emptied at run
  conv_lhs => rw [run]
  simp only [bind_tc_eq, Std.bind_assoc]
  refine congrArg (Std.bind _) (funext fun ⟨_, _⟩ => ?_)
  simp only [Std.uncurry_apply_pair, Std.bind_ok]

def Checks.evaluator_evaluate : Prop :=
  ProgramTake → ∀ (ctx : EvaluationContext) (p : Program) (input : Option PreparedInput),
    let reused := Evaluator.evaluate ⟨.new _, emptyWideSlots⟩ p input ctx
    (do
      let (reply, evaluator) ← reused
      .ok (reply, evaluator.registers)) =
      (do
        let reply ← p.evaluate_with_context input ctx
        .ok (reply, alloc.vec.Vec.new _)) ∧
    (∀ reply evaluator, reused = .ok (reply, evaluator) → ValidSlots evaluator.wide_slots)

def HostPreservesSlots : Prop :=
  ProgramTake → ∀ (program : LinearProgram) (input : Option (feelite.alloc.rcs.arc.Arc environment.PreparedInputData))
    (env : Option Environment) (ctx : EvaluationContext) reply registers slots,
    ProgramExtract.eval.evaluate_host_aware program input env ctx (.new _) emptyWideSlots =
      .ok (reply, registers, slots) → ValidSlots slots

def EnginePreservesSlots : Prop :=
  ∀ (s : PowerBudgetExtract.eval.state.Evaluation) (program : LinearProgram) (steps : Usize) reply next,
    ValidSlots s.wide_slots → evaluate.answer s program steps = .ok (reply, next) →
      ValidSlots next.wide_slots

theorem host_slots_of_engine (preserves : EnginePreservesSlots) : HostPreservesSlots := by
  intro take p input env ctx reply registers slots run
  have taken := take.trans (show LinearExactExtract.core.mem.take
      ProgramExtract.number.WideSlots.Insts.CoreDefaultDefault emptyWideSlots =
      .ok (emptyWideSlots, emptyWideSlots) by
    simp only [LinearExactExtract.core.mem.take, emptyWideSlots,
      ProgramExtract.number.WideSlots.Insts.CoreDefaultDefault.default,
      Std.bind_ok, List.replicate_succ, List.replicate_zero])
  have step {T : Type} {x : Result T} {f : T → Result _}
      (ran : Std.bind x f = .ok (reply, registers, slots))
      (each : ∀ t, f t = .ok (reply, registers, slots) → ValidSlots slots) :
      ValidSlots slots := by
    obtain ⟨t, _, next⟩ := NumberStorageProof.bind_returned ran
    exact each t next
  unfold ProgramExtract.eval.evaluate_host_aware at run
  simp only [taken, Std.bind_ok, Std.uncurry_apply_pair] at run
  obtain ⟨⟨initialized, steps⟩, started, pending⟩ := NumberStorageProof.bind_returned run
  have initialSlots : initialized.wide_slots = emptyWideSlots := by
    unfold ProgramExtract.eval.state.Evaluation.start at started
    obtain ⟨_, _, tail⟩ := NumberStorageProof.bind_returned started
    obtain ⟨_, _, tail⟩ := NumberStorageProof.bind_returned tail
    obtain ⟨_, _, tail⟩ := NumberStorageProof.bind_returned tail
    obtain ⟨state, made, tail⟩ := NumberStorageProof.bind_returned tail
    unfold ProgramExtract.eval.state.Evaluation.with_context
      PowerBudgetExtract.eval.state.Evaluation.with_context at made
    obtain ⟨_, _, made⟩ := NumberStorageProof.bind_returned made
    obtain ⟨_, _, made⟩ := NumberStorageProof.bind_returned made
    have same : state.wide_slots = emptyWideSlots :=
      congrArg PowerBudgetExtract.eval.state.Evaluation.wide_slots (Result.ok_injective made).symm
    cases env with
    | none =>
      exact (congrArg (fun x => x.1.wide_slots) (Result.ok_injective tail)).symm.trans same
    | some env =>
      obtain ⟨_, _, tail⟩ := NumberStorageProof.bind_returned tail
      exact (congrArg (fun x => x.1.wide_slots) (Result.ok_injective tail)).symm.trans same
  simp only [Std.uncurry_apply_pair, ProgramExtract.eval.source_eval.evaluate,
    evaluate.emptied, Std.bind_assoc] at pending
  obtain ⟨⟨value, next⟩, evaluated, finished⟩ := NumberStorageProof.bind_returned pending
  have emptyValid : ValidSlots emptyWideSlots := (by decide : (0 : Nat) < 8)
  have valid := preserves initialized p steps value next (initialSlots ▸ emptyValid) evaluated
  simp only [Std.uncurry_apply_pair, Std.bind_ok] at finished
  apply step finished
  intro result finished
  rcases result with _ | (_ | _ | _ | _)
  case' Ok =>
    apply step finished
    intro clean finished
    cases clean
  all_goals
    simp only [Bool.false_eq_true, ↓reduceIte] at finished
    first
    | have same : next.wide_slots = slots :=
        (Prod.mk.inj (Prod.mk.inj (Result.ok_injective finished)).2).2
      exact same ▸ valid
    | apply step finished
      intro _ returned
      have same : next.wide_slots = slots :=
        (Prod.mk.inj (Prod.mk.inj (Result.ok_injective returned)).2).2
      exact same ▸ valid


theorem evaluator_evaluate_of_host_slots (hostSlots : HostPreservesSlots) : Checks.evaluator_evaluate := by
  intro take ctx p input
  refine ⟨evaluator_registers ctx p input, ?_⟩
  intro reply evaluator run
  change Program.run p input ctx ⟨.new _, emptyWideSlots⟩ = .ok (reply, evaluator) at run
  unfold Program.run at run
  have step {T : Type} {x : Result T}
      {f : T → Result (_ × Evaluator)}
      (ran : Std.bind x f = .ok (reply, evaluator))
      (each : ∀ t, f t = .ok (reply, evaluator) → ValidSlots evaluator.wide_slots) :
      ValidSlots evaluator.wide_slots := by
    obtain ⟨t, _, next⟩ := NumberStorageProof.bind_returned ran
    exact each t next
  cases input
  case' none =>
    apply step run
    intro inputData run
    apply step run
    intro env run
  case' some prepared =>
    apply step run
    intro env run
    apply step run
    intro same run
    cases same
    case false =>
      have eq := congrArg Prod.snd (Result.ok_injective run)
      change (⟨.new _, emptyWideSlots⟩ : Evaluator) = evaluator at eq
      subst evaluator
      exact (by decide : (0 : Nat) < 8)
    apply step run
    intro inputData run
  all_goals
    change Std.bind (ProgramExtract.eval.evaluate_host_aware p.program inputData env ctx (.new _) emptyWideSlots) _ =
      .ok (reply, evaluator) at run
    obtain ⟨⟨raw, registers, slots⟩, evaluated, stamped⟩ := NumberStorageProof.bind_returned run
    have valid := hostSlots take _ _ _ _ _ _ _ evaluated
    simp only [Std.uncurry_apply_pair] at stamped
    rcases raw with (_ | _ | _ | _) | (_ | _ | _ | _ | _ | _ | _) <;>
      repeat first
        | exact (congrArg (fun (result : _ × Evaluator) => result.2.wide_slots)
            (Result.ok_injective stamped)) ▸ valid
        | apply step stamped; intro _ stamped

section

open LinearExactExtract.eval.source_eval (Machine Progress step run_next)
open LinearExactExtract.eval.linear (LinearProgram)
open LinearExactExtract.eval.state (StepBudget)
open PowerBudgetExtract.eval.state (Evaluation)
open OperandCall.value (Value)
open OperandCall.syntax.ast (Op)
open feelite.diagnostic (Span)
open NumberStorageProof (bind_returned)

private abbrev StepResult :=
  core.result.Result Progress feelite.eval.failure.EvaluationFailure × Evaluation × Machine × StepBudget

private theorem no_result {T : Type} {r : T} {e : Error} (bad : Result.fail e = .ok r) : False := by
  have impossible := (WP.spec_ok r (p := fun _ => True)).mpr trivial
  rw [← bad] at impossible
  exact (WP.spec_fail _).mp impossible

private theorem step_slots (binary : BinaryPreservesSlots)
    (s : Evaluation) (p : LinearProgram) (m : Machine) (b : StepBudget)
    (initial : ValidSlots s.wide_slots) {result : StepResult}
    (returned : step s p m b = .ok result) :
    ValidSlots result.2.1.wide_slots := by
  have proceed {T : Type} {x : Result T} {f : T → Result StepResult}
      (ran : Std.bind x f = .ok result)
      (each : ∀ t, f t = .ok result → ValidSlots result.2.1.wide_slots) :
      ValidSlots result.2.1.wide_slots := by
    obtain ⟨t, _, next⟩ := bind_returned ran
    exact each t next
  have finished {r : StepResult} (eq : Result.ok r = .ok result)
      (good : ValidSlots r.2.1.wide_slots) : ValidSlots result.2.1.wide_slots :=
    Result.ok_injective eq ▸ good
  have panic
      (bad : (do let _ ← m.pc + 1#u32; Result.fail Error.panic) = .ok result) :
      ValidSlots result.2.1.wide_slots :=
    proceed bad fun _ impossible => (no_result impossible).elim
  have guarded (site : LinearExactExtract.eval.linear.Site)
      (run : (do
        let (r, budget) ← b.spend_step s.context
        match r with
        | .Ok _ => let _ ← m.pc + 1#u32; Result.fail Error.panic
        | .Err refusal => do
          let error ← LinearExactExtract.eval.source_eval.step_refusal refusal site p
          Result.ok ((core.result.Result.Err error, s, m, budget) : StepResult)) = .ok result) :
      ValidSlots result.2.1.wide_slots := by
    apply proceed run
    intro ⟨r, budget⟩ checked
    cases r with
    | Ok _ => exact panic checked
    | Err _ => exact proceed checked fun _ failed => finished failed initial
  unfold step at returned
  apply proceed returned
  clear returned
  intro idx ran
  apply proceed ran
  clear ran
  intro instr ran
  apply proceed ran
  clear ran
  intro site ran
  revert ran
  cases instr
  case' Outlined outlined => cases outlined
  all_goals
    intro ran
    try first
    | exact panic ran
    | exact guarded site ran
  case' Finish =>
    exact proceed ran fun _ done => finished done initial
  case' Binary op dest left right =>
    apply proceed ran
    clear ran
    intro ⟨response, budget⟩ ran
    cases response with
    | Err _ => exact proceed ran fun _ done => finished done initial
    | Ok _ =>
      apply proceed ran
      clear ran
      intro pc ran
      apply proceed ran
      clear ran
      intro ⟨left, machine⟩ ran
      apply proceed ran
      clear ran
      intro ⟨right, machine⟩ ran
      obtain ⟨⟨reply, state⟩, call, next⟩ := bind_returned
        (m := LinearExactExtract.eval.operate_binary s site.span op left right) ran
      have slots := binary s site.span op left right reply state initial call
      cases reply <;>
        simp only [Std.uncurry_apply_pair, core.result.Result.Insts.CoreOpsTry.branch,
          Std.bind_ok] at next <;>
        exact proceed next fun _ done => finished done slots


open Lean.Order

unseal Result in
private theorem run_next_slots (binary : BinaryPreservesSlots) (p : LinearProgram)
    (s : Evaluation) (m : Machine) (b : StepBudget) (valid : ValidSlots s.wide_slots)
    {result : _} (run : run_next s p m b = .ok result) :
    ValidSlots result.2.1.wide_slots := by
  let invariant (run : Evaluation → Machine → StepBudget →
      Result (core.result.Result Value feelite.eval.failure.EvaluationFailure × Evaluation × Machine)) : Prop :=
    ∀ state machine budget, ValidSlots state.wide_slots →
      ∀ out, run state machine budget = .ok out → ValidSlots out.2.1.wide_slots
  have adm : admissible invariant := by
    unfold invariant
    apply admissible_pi
    intro state
    apply admissible_pi
    intro machine
    apply admissible_pi
    intro budget
    apply admissible_pi
    intro _
    apply admissible_apply (fun _ (run : Machine → StepBudget →
      Result (core.result.Result Value feelite.eval.failure.EvaluationFailure × Evaluation × Machine)) =>
        ∀ out, run machine budget = .ok out → ValidSlots out.2.1.wide_slots) state
    apply admissible_apply (fun _ (run : StepBudget →
      Result (core.result.Result Value feelite.eval.failure.EvaluationFailure × Evaluation × Machine)) =>
        ∀ out, run budget = .ok out → ValidSlots out.2.1.wide_slots) machine
    apply admissible_apply (fun _ (run :
      Result (core.result.Result Value feelite.eval.failure.EvaluationFailure × Evaluation × Machine)) =>
        ∀ out, run = .ok out → ValidSlots out.2.1.wide_slots) budget
    intro chain chainOrder each out returned
    exact each _ (Aeneas.Data.Coinductive.ITree.csup_ret_mem chainOrder returned) out rfl
  refine LinearExactExtract.eval.source_eval.run_next.fixpoint_induct p invariant adm ?_ s m b valid result run
  intro rec ih state machine budget ready out returned
  obtain ⟨⟨r, next, updated, remaining⟩, stepRun, continued⟩ := bind_returned returned
  have slots := step_slots binary state p machine budget ready stepRun
  cases r with
  | Ok progress =>
    simp only [Std.uncurry_apply_pair, core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok] at continued
    cases progress with
    | Continue => exact ih next updated remaining slots out continued
    | Finish output =>
      obtain ⟨⟨_, _⟩, _, ending⟩ := bind_returned continued
      have eq : next = out.2.1 := (Prod.mk.inj (Prod.mk.inj (Result.ok_injective ending)).2).1
      exact eq ▸ slots
  | Err e =>
    simp only [Std.uncurry_apply_pair, core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok] at continued
    obtain ⟨_, _, ending⟩ := bind_returned continued
    have eq : next = out.2.1 := (Prod.mk.inj (Prod.mk.inj (Result.ok_injective ending)).2).1
    exact eq ▸ slots

theorem engine_slots (binary : BinaryPreservesSlots) (s : Evaluation) (p : LinearProgram) (steps : Usize)
    (reply : core.result.Result Value feelite.eval.failure.EvaluationFailure) (next : Evaluation)
    (valid : ValidSlots s.wide_slots)
    (returned : LinearExactExtract.eval.source_eval.evaluate.answer s p steps = .ok (reply, next)) :
    ValidSlots next.wide_slots := by
  rw [LinearExactExtract.eval.source_eval.evaluate.answer_start] at returned
  obtain ⟨machine, _, afterMachine⟩ := bind_returned returned
  obtain ⟨budget, _, afterBudget⟩ := bind_returned afterMachine
  unfold LinearExactExtract.eval.source_eval.run_next.answer at afterBudget
  obtain ⟨⟨_, inner, _⟩, executed, pair⟩ := bind_returned afterBudget
  have slots := run_next_slots binary p s machine budget valid executed
  have eq : inner = next := (Prod.mk.inj (Result.ok_injective pair)).2
  exact eq ▸ slots

end

theorem evaluator_evaluate_of_binary_slots
    (binary : BinaryPreservesSlots) : Checks.evaluator_evaluate :=
  evaluator_evaluate_of_host_slots (host_slots_of_engine (engine_slots binary))

theorem evaluator_evaluate : Checks.evaluator_evaluate :=
  evaluator_evaluate_of_binary_slots binary_preserves_slots

end
end Feelite.ProgramProof

#print axioms Feelite.ProgramProof.evaluator_new
#print axioms Feelite.ProgramProof.evaluator_evaluate
