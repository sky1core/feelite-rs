# SPDX-License-Identifier: Apache-2.0
from proof_sources import source_path
from importlib import import_module
from pathlib import Path
import re
import sys

from prepare_bindings import once


def observations(here, out):
    expression = import_module("prepare-expression")
    program = import_module("prepare-program")
    source = expression.observe_linear(
        source_path(here, "LinearAggregate.lean").read_text(),
        source_path(here, "OperationBudgetProbe.lean").read_text(),
        source_path(here, "OutcomeExecution.lean").read_text(),
    ).replace("LinearExact", "LinearAggregate")
    (out / "StackObservations.lean").write_text(expression.observe_instructions(source))
    wrapper = (out / "ProgramEvaluation.lean").read_text()
    wrapper = once(wrapper, "import LinearModel", "import StackObservations")
    wrapper = program.observe(wrapper.replace("LinearExtract.", "LinearExactExtract."))
    (out / "ProgramEvaluation.lean").write_text(
        wrapper.replace("LinearExactExtract.", "LinearAggregateExtract.").replace(
            "(polls : PowerBudgetExtract.Poll)", "(polls : PowerBudgetExtract.Polls)"))
    expression.linear_delivery(here, out)
    delivery = out / "StackDelivery.lean"
    delivery.write_text(delivery.read_text().replace("LinearExactExtract", "LinearAggregateExtract").replace(
        "PowerBudgetExtract.Poll}", "PowerBudgetExtract.Polls}"))
    for name in ("ProgramStart", "ProgramSource"):
        source = source_path(here, f"{name}.lean").read_text().replace("LinearExactExtract", "LinearAggregateExtract")
        (out / f"{name}.lean").write_text(source)


def calls(here, out):
    for name in ("CallInstructions", "CallLiteralLowering", "CallExecution", "CallRegisters",
                 "BuiltinCallInstruction", "CallLowering", "BuiltinCallRun"):
        source = source_path(here, f"{name}.lean").read_text().replace("LinearScalar", "LinearAggregate")
        if name == "BuiltinCallInstruction":
            source = source.split("theorem step_negate", 1)[0] + "end\nend Feelite.CallInstructions\n"
        if name == "CallInstructions":
            source = once(source, "import LinearAggregate", "import StackObservations")
            source = once(source, "let (result, budget') ← StepBudget.spend_step budget state.context",
                          "let (result, budget') ← StepBudget.spend_step.observed (polls machine.pc) budget state.context")
            source = source.replace("StepBudget.spend_step budget state.context",
                                    "StepBudget.spend_step.observed (polls machine.pc) budget state.context")
        if name == "BuiltinCallInstruction":
            source = source.replace("StepBudget.spend_step budget state.context",
                                    "StepBudget.spend_step.observed (polls machine.pc) budget state.context")
        if name == "BuiltinCallRun":
            source = source.replace("have stepCall := step_builtin ",
                                    "have stepCall := step_builtin (polls := polls) ")
        if name in ("CallInstructions", "BuiltinCallInstruction", "CallRegisters",
                    "CallExecution", "BuiltinCallRun"):
            source = re.sub(r"\bguarded (?=(?:state|s|t)\b)", "guarded polls ", source)
            source = import_module("prepare-expression").observed_calls(source, "polls")
            source = source.replace("def guarded (state", "def guarded (polls : PowerBudgetExtract.Polls) (state")
            source = source.replace("inductive Run (program", "inductive Run (polls : PowerBudgetExtract.Polls) (program")
            source = source.replace("Run program", "Run polls program")
            source = source.replace("StepBudget.spend_step ⟨", "StepBudget.spend_step.observed (polls 0#u32) ⟨")
            if name == "CallRegisters":
                source = source.replace("StepBudget.spend_step before state.context",
                                        "StepBudget.spend_step.observed (polls pc) before state.context")
            else:
                for index, budget in enumerate(("b₁", "b₂"), start=1):
                    source = source.replace(f"StepBudget.spend_step {budget} s.context",
                                            f"StepBudget.spend_step.observed (polls {index}#u32) {budget} s.context")
            source = source.replace("noncomputable section",
                "noncomputable section\n\nvariable {polls : PowerBudgetExtract.Polls}", 1)
        (out / f"{name}.lean").write_text(source)


def number_copy(here, out):
    expression = import_module("prepare-expression")
    (out / "ExactStack.lean").write_text(
        expression.exact_stack_copy(here, "LinearExact", "LinearExactExtract"))


if __name__ == "__main__":
    here = Path(__file__).resolve().parent
    parent, out = (Path(arg).resolve() for arg in sys.argv[1:3])
    out.mkdir(exist_ok=True)
    early = parent / "LinearProgramProof"
    for name in ("ProgramInputs", "ProgramEvaluation", "OperationBudgetProbe"):
        source = early / f"{name}.lean"
        (out / source.name).write_bytes(source.read_bytes())
    boundaries = import_module("prepare-call-boundaries")
    from prepare_bindings import operands
    (out / "OperandCalls.lean").write_text(operands(here))
    (out / "RootCallers.lean").write_text(boundaries.median_value_types(here, parent))
    (out / "OutcomeCalls.lean").write_text(once(source_path(here, "OutcomeCalls.lean").read_text(),
        "abbrev alloc.rcs.arc.Arc := PrepareInputExtract.alloc.rcs.arc.Arc",
        "abbrev alloc.rcs.arc.Arc := OperandCall.alloc.rcs.arc.Arc"))
    import_module("prepare-expression").aggregate_binary(here, parent / "BinaryCalls.lean", early, out)
    (out / "AggregateCallDispatch.lean").write_text(boundaries.dispatch(here, "LinearAggregate"))
    linear_exact = source_path(here, "LinearExact.lean").read_text()
    (out / "LinearExact.lean").write_text(once(linear_exact, "import DirectCalls", "import BinaryCalls"))
    (out / "LinearAggregate.lean").write_bytes(source_path(here, "LinearAggregate.lean").read_bytes())
    observations(here, out)
    calls(here, out)
    number_copy(here, out)
    division = (here / "DivisionDelivery.lean").read_text()
    (out / "DivisionDelivery.lean").write_text("""import AggregateSum

namespace Feelite.ProgramDivision

open Aeneas Aeneas.Std
open BoundarySpec DecimalStorage
open RestatementView (stored)
open feelite.diagnostic (Diagnostic)
open ProgramProof (Label OutsideRange)

noncomputable section

""" + division[division.index("def Published "):division.index("theorem deliver_numeric ")]
        + "end\nend Feelite.ProgramDivision\n")
    goals = sys.argv[3:] or (
        "SumResult", "SingleAggregate", "AggregateOutcomes", "MeanBoundary", "MeanResult", "SingleMean",
        "ProductResult", "SingleProduct",
        "StddevEvaluation", "SingleStddev", "OrderEvaluation", "ExtremaBoundary", "StddevBoundary",
        "ProductBoundary", "RankDispatch", "ModeBoundary", "ProductReader",
        "OperandSumView", "SumScalarBoundary", "SumScalarRounding",
    )
    import_module("prepare-program").modules((out, parent, here), *goals)
