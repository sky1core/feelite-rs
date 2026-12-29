# SPDX-License-Identifier: Apache-2.0
from proof_sources import source_path
from pathlib import Path
from importlib import import_module
import re
import sys

from prepare_bindings import operands, once


SHARED = ("CallInstructions", "CallLiteralLowering", "CallExecution", "CallRegisters")
SCALAR = ("LinearScalar", *SHARED, "BuiltinCallInstruction", "CallLowering", "BuiltinCallRun",
          "SingleNegateRun", "SinglePublicNull")
STRING = ("LinearString", *("String" + module for module in SHARED),
          "ConversionCallInstruction", "ConversionCallLowering", "ConversionCallRun")


def prepare_public(here, parent, out):
    expression = import_module("prepare-expression")
    program = import_module("prepare-program")
    public = parent / "LinearProgramProof"
    for name in ("ProgramInputs", "OperationBudgetProbe", "NumberPublication"):
        source = public / f"{name}.lean"
        (out / source.name).write_bytes(source.read_bytes())
    observations = expression.observe_linear(
        source_path(here, "LinearScalar.lean").read_text(),
        source_path(here, "OperationBudgetProbe.lean").read_text(),
        source_path(here, "OutcomeExecution.lean").read_text(),
    )
    (out / "StackObservations.lean").write_text(observations.replace("LinearExact", "LinearScalar"))
    wrapper = (public / "ProgramEvaluation.lean").read_text()
    wrapper = once(wrapper, "import LinearModel", "import StackObservations")
    wrapper = program.observe(wrapper.replace("LinearExtract.", "LinearExactExtract."))
    (out / "ProgramEvaluation.lean").write_text(wrapper.replace("LinearExactExtract.", "LinearScalarExtract."))
    for name in ("ProgramStart", "ProgramSource"):
        source = source_path(here, f"{name}.lean")
        (out / source.name).write_text(source.read_text().replace("LinearExactExtract", "LinearScalarExtract"))
    expression.linear_delivery(here, out)
    delivery = out / "StackDelivery.lean"
    delivery.write_text(delivery.read_text().replace("LinearExactExtract", "LinearScalarExtract"))


def prepare(here, parent, out):
    out.mkdir(parents=True, exist_ok=True)
    boundaries = import_module("prepare-call-boundaries")
    for module, source in (
        ("OperandCalls", operands(here)),
        ("OutcomeCalls", once(source_path(here, "OutcomeCalls.lean").read_text(),
                              "abbrev alloc.rcs.arc.Arc := PrepareInputExtract.alloc.rcs.arc.Arc",
                              "abbrev alloc.rcs.arc.Arc := OperandCall.alloc.rcs.arc.Arc")),
        ("ScalarCalls", boundaries.scalar(here)),
        ("ScalarCallDispatch", boundaries.dispatch(here, "LinearScalar")),
        ("RenderCalls", boundaries.render(here)),
    ):
        (out / f"{module}.lean").write_text(source)
    modules = {"LinearScalar": "LinearString", **{name: "String" + name for name in SHARED}}
    imports = re.compile(r"(?m)^import (" + "|".join(modules) + r")$")
    for name in SHARED:
        source = source_path(here, f"{name}.lean").read_text()
        source = imports.sub(lambda match: "import " + modules[match[1]], source)
        source = re.sub(r"\bLinearScalarExtract\b", "LinearStringExtract", source)
        (out / f"{modules[name]}.lean").write_text(source)
    generated = set(modules[name] for name in SHARED)
    for name in (*SCALAR, *STRING):
        if name not in generated:
            source = source_path(here, f"{name}.lean")
            (out / source.name).write_text(source.read_text())
    linear_exact = source_path(here, "LinearExact.lean").read_text()
    (out / "LinearExact.lean").write_text(once(linear_exact, "import DirectCalls", "import BinaryCalls"))
    prepare_public(here, parent, out)


if __name__ == "__main__":
    here = Path(__file__).resolve().parent
    parent, out = (Path(arg).resolve() for arg in sys.argv[1:])
    prepare(here, parent, out)
    import_module("prepare-program").modules((out, parent, here), *SCALAR, *STRING)
