# SPDX-License-Identifier: Apache-2.0
from proof_sources import source_path
from importlib import import_module
from pathlib import Path
import re
import sys

from prepare_bindings import once


def observe_calls(source, name):
    modules = ("CallInstructions", "CallRegisters", "CallExecution", "BuiltinCallInstruction", "BuiltinCallRun")
    for module in modules:
        source = re.sub(rf"\b{module}\b", "Scheduled" + module, source)
    source = source.replace("import LinearScalar", "import StackObservations")
    source = source.replace("noncomputable section", "noncomputable section\n\nvariable {polls : PowerBudgetExtract.Polls}")
    source = import_module("prepare-expression").observed_calls(source, "polls")
    source = re.sub(r"\bguarded (state|s)\b", r"guarded (polls := polls) \1", source)
    if name == "CallInstructions":
        source = once(source, "StepBudget.spend_step budget state.context\n",
                      "StepBudget.spend_step.observed (polls machine.pc) budget state.context\n")
        source = once(source, "StepBudget.spend_step budget state.context = .ok (.Ok (), nextBudget)",
                      "StepBudget.spend_step.observed (polls machine.pc) budget state.context = .ok (.Ok (), nextBudget)")
        source = once(source, "StepBudget.spend_step budget state.context = .ok (.Err .Cancelled, nextBudget)",
                      "StepBudget.spend_step.observed (polls machine.pc) budget state.context = .ok (.Err .Cancelled, nextBudget)")
        source = once(source, "StepBudget.spend_step budget state.context = .ok (.Err .Cancelled, after)",
                      "StepBudget.spend_step.observed (polls machine.pc) budget state.context = .ok (.Err .Cancelled, after)")
    if name == "BuiltinCallInstruction":
        source = source.split("\ntheorem step_negate", 1)[0] + "\nend\nend Feelite.ScheduledCallInstructions\n"
        source = once(source, "Std.bind (StepBudget.spend_step budget state.context))\n  funext ⟨reply, b⟩\n  cases reply with",
                      "Std.bind (StepBudget.spend_step.observed (polls machine.pc) budget state.context))\n  funext ⟨reply, b⟩\n  cases reply with")
    if name == "CallRegisters":
        source = "import ScheduledCallInstructions\n" + source
        source = once(source, "StepBudget.spend_step before state.context",
                      "StepBudget.spend_step.observed (polls pc) before state.context")
    if name == "BuiltinCallRun":
        source = source.replace("step_builtin rangeClone asRef s", "step_builtin (polls := polls) rangeClone asRef s")
    if name == "CallExecution":
        source = once(source, "inductive Run (program", "inductive Run (polls : PowerBudgetExtract.Polls) (program")
        source = source.replace("Run program", "Run polls program")
    if name in {"CallExecution", "BuiltinCallRun"}:
        source = source.replace("StepBudget.spend_step ⟨", "StepBudget.spend_step.observed (polls 0#u32) ⟨")
        # The second guard is Call for unary and Copy for binary, both at PC 1.
        source = source.replace("StepBudget.spend_step b₁ ", "StepBudget.spend_step.observed (polls 1#u32) b₁ ")
        source = source.replace("StepBudget.spend_step b₂ ", "StepBudget.spend_step.observed (polls 2#u32) b₂ ")
    return source


def prepare(here, parent, out):
    calls = import_module("prepare-call-proofs")
    calls.prepare(here, parent, out)
    observations = out / "StackObservations.lean"
    observations.write_text(import_module("prepare-expression").observe_instructions(observations.read_text()))
    for name in ("StackDelivery", "ProgramEvaluation"):
        path = out / f"{name}.lean"
        path.write_text(re.sub(r"PowerBudgetExtract\.Poll\b", "PowerBudgetExtract.Polls", path.read_text()))
    for name in ("CallInstructions", "CallRegisters", "CallExecution", "BuiltinCallInstruction", "BuiltinCallRun"):
        source = source_path(here, f"{name}.lean").read_text()
        (out / f"Scheduled{name}.lean").write_text(observe_calls(source, name))

    delivery = (here / "DivisionDelivery.lean").read_text()
    (out / "DivisionDelivery.lean").write_text(delivery.replace("LinearExactExtract", "LinearScalarExtract"))


if __name__ == "__main__":
    here = Path(__file__).resolve().parent
    parent, out = (Path(arg).resolve() for arg in sys.argv[1:3])
    prepare(here, parent, out)
    import_module("prepare-program").modules((out, parent, here), *sys.argv[3:])
