# SPDX-License-Identifier: Apache-2.0
from prepare_bindings import decl

GUARD = "eval.state.StepBudget.spend_step"
STEP_GUARD_CALLS = 24
STEP = "eval.source_eval.step"
RUN = "eval.source_eval.run_next"
MACHINE_RUN = "eval.source_eval.run"
EVALUATE = "eval.source_eval.evaluate"
INPUTS = "(state : PowerBudgetExtract.eval.state.Evaluation) (program : eval.linear.LinearProgram)"
MACHINE = "(machine : eval.source_eval.Machine) (budget : eval.state.StepBudget)"
RESULT = """Result ((core.result.Result OperandCall.value.Value feelite.eval.failure.EvaluationFailure) ×
    PowerBudgetExtract.eval.state.Evaluation)"""
FRESH = "(alloc.vec.Vec.new OperandCall.value.Value)"
STEPS = "(steps : Usize)"


def replace(text, old, new, count=1):
    if text.count(old) != count:
        raise ValueError(f"Expected {count} occurrence(s) of {old[:90]}")
    return text.replace(old, new)


def observed_steps(model):
    """The instruction guard and the step of the linear evaluation `model` that take the poll of the context."""
    binder = " (poll : PowerBudgetExtract.Poll)"
    guard = replace(decl(model, GUARD), f"def {GUARD}\n", f"def {GUARD}.observed{binder}\n")
    step = replace(decl(model, STEP), f"def {STEP}\n", f"def {STEP}.observed{binder}\n")
    return [replace(guard, "evaluation_context.EvaluationContext.is_cancelled ", "poll "),
            replace(step, f"{GUARD} budget ", f"{GUARD}.observed poll budget ", STEP_GUARD_CALLS)]


def observed_evaluation(model, variant, poll_type, step_poll, fixed):
    """The evaluation of `model` with the suffix `variant`, which takes a `poll` of `poll_type` and passes
    `step_poll` to the observed step, and its `answers`."""
    binder = f" (poll : {poll_type})"

    def polled(name, called, argument="poll", target=variant):
        body = replace(decl(model, name), f"def {name}\n", f"def {name}{variant}{binder}\n")
        return replace(body, f"{called} state ", f"{called}{target} {argument} state ")

    loop = replace(polled(RUN, STEP, step_poll, ".observed"), f"{RUN} state1 ", f"{RUN}{variant} poll state1 ")
    return [loop, polled(MACHINE_RUN, RUN), polled(EVALUATE, MACHINE_RUN),
            answers(loop, variant, binder, " poll", fixed)]


def answers(loop, variant="", binder="", poll="", fixed=None):
    """The result and state of the linear evaluation without the machine it leaves and with empty registers given,
    the equations by which they run and the empty registers that such an evaluation gives back. `loop` is the
    declaration of `run_next` with the suffix `variant`, whose first parameter is `binder` and is passed as `poll`.
    With `fixed`, the argument that polls the evaluation context, also the equality of that variant with the
    evaluation."""
    call, answer = RUN + variant + poll, f"{RUN}.answer{variant}{poll}"
    whole = f"{EVALUATE}.answer{variant}{poll}"
    head, body = loop.split(":= do\n", 1)
    if not head.startswith(f"def {RUN}{variant}{binder}\n") or not body.endswith("\npartial_fixpoint"):
        raise ValueError("Different linear evaluation loop")
    body = replace(body.removesuffix("\npartial_fixpoint"), f"{call} state1 program machine1 budget1",
                f"{answer} state1 program machine1 budget1")
    body = replace(replace(body, "let (v, machine2) ←", "let (v, _) ←"), "Result.Ok v, state1, machine2)", "Result.Ok v, state1)")
    body = replace(body, "ok (r1, state1, machine1)", "ok (r1, state1)")
    text = f"""def {RUN}.answer{variant}{binder}
  {INPUTS}
  {MACHINE} :
  {RESULT}
  := do
  let (result, state1, _) ← {call} state program machine budget
  ok (result, state1)

theorem {RUN}.answer{variant}_next{binder}
  {INPUTS}
  {MACHINE} :
  {answer} state program machine budget = (do
{body}) := by
  rw [{RUN}.answer{variant}, {RUN}{variant}, Std.bind_assoc]
  congr 1
  funext ⟨r, _, machine1, _⟩
  rcases r with (_ | result) | _ <;>
    simp only [Std.uncurry_apply_pair, core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok,
      Std.bind_assoc, {RUN}.answer{variant}]
  congr 1
  funext ⟨_, _⟩
  simp only [Std.uncurry_apply_pair, Std.bind_ok]

def {EVALUATE}.answer{variant}{binder}
  {INPUTS} {STEPS} :
  {RESULT}
  := do
  let (result, state1, _) ←
    {EVALUATE}{variant}{poll} state program {FRESH} steps
  ok (result, state1)

theorem {EVALUATE}.answer{variant}_start{binder}
  {INPUTS} {STEPS} :
  {whole} state program steps = (do
  let machine ← eval.source_eval.Machine.new program {FRESH}
  let budget ← eval.state.StepBudget.new steps
  {answer} state program machine budget) := by
  simp only [{EVALUATE}.answer{variant}, {EVALUATE}{variant}, eval.source_eval.run{variant},
    core.mem.take, alloc.vec.Vec.Insts.CoreDefaultDefault.default, alloc.vec.Vec.clear, Std.bind_ok,
    Std.bind_assoc, Std.uncurry_apply_pair, {RUN}.answer{variant}]
  congr 1; funext _; congr 1; funext _; congr 1; funext ⟨_, _, _⟩
  simp only [Std.uncurry_apply_pair, Std.bind_ok]

theorem {EVALUATE}.emptied{variant}{binder}
  {INPUTS} {STEPS} :
  {EVALUATE}{variant}{poll} state program {FRESH} steps = (do
  let (result, state1) ← {whole} state program steps
  ok (result, state1, {FRESH})) := by
  simp only [{EVALUATE}.answer{variant}, {EVALUATE}{variant}, core.mem.take,
    alloc.vec.Vec.Insts.CoreDefaultDefault.default, alloc.vec.Vec.clear, Std.bind_ok,
    Std.bind_assoc, Std.uncurry_apply_pair, eval.state.StepBudget.new]
  congr 1; funext _; congr 1; funext ⟨_, _, _⟩
  simp only [Std.uncurry_apply_pair, Std.bind_ok]"""
    if fixed is None:
        return text
    return text + f"""

theorem {EVALUATE}{variant}_fixed : {EVALUATE}{variant} {fixed} = {EVALUATE} := by
  have loop : {RUN}{variant} {fixed} = {RUN} := by
    delta {RUN}{variant} {RUN}
    rfl'
  funext _ _ _ _
  simp only [{EVALUATE}{variant}, {EVALUATE}, eval.source_eval.run{variant}, eval.source_eval.run, loop]

theorem {EVALUATE}.answer{variant}_fixed : {EVALUATE}.answer{variant} {fixed} = {EVALUATE}.answer := by
  funext _ _ _
  simp only [{EVALUATE}.answer{variant}, {EVALUATE}.answer, {EVALUATE}{variant}_fixed]"""
