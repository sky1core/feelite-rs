# SPDX-License-Identifier: Apache-2.0
from proof_sources import source_path
from importlib import import_module
from pathlib import Path
import re
import sys

from prepare_bindings import operands, once


def prepare(here, parent, out, named):
    out.mkdir(parents=True, exist_ok=True)
    public = parent / "LinearProgramProof"
    calls = import_module("prepare-call-proofs")
    boundaries = import_module("prepare-call-boundaries")
    expression = import_module("prepare-expression")
    program = import_module("prepare-program")
    for name in ("ProgramInputs", "OperationBudgetProbe", "NumberPublication"):
        source = public / f"{name}.lean"
        (out / source.name).write_bytes(source.read_bytes())
    for module, source in (
        ("OperandCalls", operands(here)),
        ("OutcomeCalls", once(source_path(here, "OutcomeCalls.lean").read_text(),
                              "abbrev alloc.rcs.arc.Arc := PrepareInputExtract.alloc.rcs.arc.Arc",
                              "abbrev alloc.rcs.arc.Arc := OperandCall.alloc.rcs.arc.Arc")),
        ("RenderCalls", boundaries.render(here)),
    ):
        (out / f"{module}.lean").write_text(source)

    model = "LinearStringNamed" if named else "LinearString"
    observations = expression.observe_linear(
        source_path(here, f"{model}.lean").read_text(),
        source_path(here, "OperationBudgetProbe.lean").read_text(),
        source_path(here, "OutcomeExecution.lean").read_text(),
    ).replace("LinearExact", model)
    observations = once(observations, "abbrev Poll := evaluation_context.EvaluationContext → Result Bool",
                        "abbrev Poll := U32 → evaluation_context.EvaluationContext → Result Bool")
    observations = once(observations, "def Polls.fixed : Polls := evaluation_context.EvaluationContext.is_cancelled",
                        "def Polls.fixed : Polls := fun _ => evaluation_context.EvaluationContext.is_cancelled")
    observations = once(observations, "def eval.state.StepBudget.spend_step.observed (poll : PowerBudgetExtract.Poll)",
                        "def eval.state.StepBudget.spend_step.observed (poll : PowerBudgetExtract.Poll) (pc : U32)")
    observations = once(observations, "let b ← poll context", "let b ← poll pc context")
    observations = observations.replace("spend_step.observed poll budget state.context",
                                        "spend_step.observed poll machine.pc budget state.context")
    (out / "StackObservations.lean").write_text(observations)
    wrapper = (public / "ProgramEvaluation.lean").read_text()
    wrapper = once(wrapper, "import LinearModel", "import StackObservations")
    wrapper = program.observe(wrapper.replace("LinearExtract.", "LinearExactExtract."))
    (out / "ProgramEvaluation.lean").write_text(wrapper.replace("LinearExactExtract.", f"{model}Extract."))
    for name in ("ProgramStart", "ProgramSource"):
        source = source_path(here, f"{name}.lean")
        (out / source.name).write_text(source.read_text().replace("LinearExactExtract", f"{model}Extract"))
    expression.linear_delivery(here, out)
    delivery = out / "StackDelivery.lean"
    delivery.write_text(delivery.read_text().replace("LinearExactExtract", f"{model}Extract"))

    modules = {"LinearScalar": model, **{name: "String" + name for name in calls.SHARED}}
    imports = re.compile(r"(?m)^import (" + "|".join(modules) + r")$")
    for name in calls.SHARED:
        source = source_path(here, f"{name}.lean").read_text()
        source = imports.sub(lambda match: "import " + modules[match[1]], source)
        if named and name == "CallLiteralLowering":
            start = source.index("structure BorrowedNone")
            source = source[:start] + source[source.index("theorem push_empty", start):]
        (out / f"{modules[name]}.lean").write_text(source.replace("LinearScalarExtract", f"{model}Extract"))

    lowering = out / "StringCallLiteralLowering.lean"
    lowering.write_text(once(lowering.read_text(), "import StringCallInstructions", "import ObservedCallInstructions"))
    for name in ("CallInstructions", "CallRegisters", "CallExecution",
                 "ConversionCallInstruction", "ConversionCallRun"):
        if named and name == "ConversionCallInstruction":
            continue
        string_module = "String" + name
        original = out / f"{string_module}.lean" if name in calls.SHARED else source_path(here, f"{name}.lean")
        source = original.read_text()
        for imported in ("StringCallInstructions", "StringCallRegisters", "StringCallExecution",
                         "ConversionCallInstruction"):
            source = source.replace(f"import {imported}\n", f"import Observed{imported.removeprefix('String')}\n")
        if name == "CallInstructions":
            source = once(source, f"import {model}", "import StackObservations")
        source = once(source, "noncomputable section", "noncomputable section\n\nvariable {poll : PowerBudgetExtract.Polls}")
        source = expression.observed_calls(source, "poll")
        source = re.sub(r"\bguarded (?=state |s )", "guarded (poll := poll) ", source)
        source = source.replace("have stepCall := step_conversion rangeClone s", "have stepCall := step_conversion (poll := poll) rangeClone s")
        if name == "CallExecution":
            start = source.index("theorem run_from")
            source = source[:start] + source[start:].replace("Run program", "Run (poll := poll) program")
        source = source.replace("StepBudget.spend_step budget state.context",
                                "StepBudget.spend_step.observed poll machine.pc budget state.context")
        source = source.replace("StepBudget.spend_step before state.context",
                                "StepBudget.spend_step.observed poll pc before state.context")
        source = re.sub(r"StepBudget.spend_step (⟨1000000#usize⟩|b₁|b₂) s.context",
                        lambda m: "StepBudget.spend_step.observed poll "
                        + {"⟨1000000#usize⟩": "0", "b₁": "1", "b₂": "2"}[m[1]]
                        + "#u32 " + m[1] + " s.context", source)
        if name == "CallExecution":
            source = source[:source.index("theorem run_two")] + "end\nend Feelite.CallExecution\n"
        if named and name == "ConversionCallRun":
            source = named_run(source)
        (out / f"Observed{name}.lean").write_text(source.replace("LinearStringExtract", f"{model}Extract"))
    if named:
        stop = (here / "ConversionCallStop.lean").read_text()
        (out / "ConversionCallStop.lean").write_text(stop.replace("LinearStringExtract", f"{model}Extract"))
    public_source = (here / "ProgramStringLinear.lean").read_text()
    if named:
        public_source = named_public(public_source).replace("LinearStringExtract", f"{model}Extract")
    (out / "ProgramString.lean").write_text(public_source)


def named_run(source):
    source = once(source, '(borrowed : CallLowering.BorrowedNone) (cloned : CallLowering.ClonedNone) ', "")
    source = once(source, "import ObservedConversionCallInstruction\n", "import ConversionCallNamedInstruction\n")
    source = once(source, "import ConversionCallLowering\n", "")
    source = once(source, "(lib : Library)", """(lib : Library)
    (borrowed : Borrowed) (cloned : Cloned) (positions : PositionsClone)""")
    source = once(source, "(unaryArgs child)) (arg : child.kind = .Number a)",
                  "(namedArgs child)) (arg : child.kind = .Number a)")
    source = once(source, "lower_conversion_one borrowed cloned lib root child a kind arg",
                  "lower_conversion_named lib borrowed cloned positions root child a kind arg")
    source = once(source, "1#u32, none⟩", "1#u32, some namedInfo⟩")
    start = source.index("  have stepCall :=")
    end = source.index("  simpa only [atCall, body]", start)
    return source[:start] + """  have stepCall := step_conversion_named (poll := poll) rangeClone s b₁ 2#u32
    oneWindow (oneArgument (.Number a)) callAt entry (single_window 1#u32 .Null (.Number a))
    rfl rfl (namedPlacement a)
""" + source[end:]


def named_public(source):
    source = source.replace('(borrowed : CallLowering.BorrowedNone) (cloned : CallLowering.ClonedNone) ', "")
    source = source.replace("(stack : CallLowering.Library)", """(stack : CallLowering.Library)
    (borrowed : CallLowering.Borrowed) (cloned : CallLowering.Cloned) (positions : CallLowering.PositionsClone)""")
    source = source.replace("CallLowering.unaryArgs", "CallLowering.namedArgs")
    source = once(source, "CallLowering.lower_conversion_one borrowed cloned stack root child a shape literal",
                  "CallLowering.lower_conversion_named stack borrowed cloned positions root child a shape literal")
    source = once(source, "borrowed cloned rangeClone stack root child a shape literal s s",
                  "rangeClone stack borrowed cloned positions root child a shape literal s s")
    source = source.replace("stack p i ctx root child a shape literal compiled valid",
                            "stack borrowed cloned positions p i ctx root child a shape literal compiled valid")
    for name in ("observed", "context", "basic"):
        source = source.replace(f"theorem {name} ", f"theorem {name}_named ")
        source = source.replace(f"ProgramString.{name}\n", f"ProgramString.{name}_named\n")
        source = source.replace(f":= {name} take borrowed cloned rangeClone lib", f":= {name}_named take rangeClone lib")
        source = source.replace(f"exact {name} take borrowed cloned rangeClone lib", f"exact {name}_named take rangeClone lib")
    return source



if __name__ == "__main__":
    here = Path(__file__).resolve().parent
    named = sys.argv[1:2] == ["--named"]
    parent, out = (Path(arg).resolve() for arg in sys.argv[1 + named:])
    prepare(here, parent, out, named)
    import_module("prepare-program").modules((out, parent, here), "ProgramString")
