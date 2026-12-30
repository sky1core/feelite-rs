# SPDX-License-Identifier: Apache-2.0
from proof_sources import source_path
from importlib import import_module
from pathlib import Path
import sys

from aeneas_declarations import copied, unrecorded
from linear_evaluation import observed_evaluation
from prepare_bindings import decl, once

expression = import_module("prepare-expression")
public = import_module("prepare-program")


def scheduled(observations, model):
    evaluation = observed_evaluation(
        model, ".scheduled", "U32 → PowerBudgetExtract.Poll", "(poll machine.pc)",
        "(fun _ => PowerBudgetExtract.Polls.fixed)")
    return once(observations, "end LinearArithmeticExtract",
                "\n\n".join(evaluation) + "\n\nend LinearArithmeticExtract")


def observe(here, parent, model, family):
    budget = (parent / "ExactProof/OperationBudgetProbe.lean").read_text()
    execution = source_path(here, "OutcomeExecution.lean").read_text()
    observations = expression.observe_linear(model, budget, execution)
    observations = observations.replace("LinearExact", "Linear" + family)
    return scheduled(observations, model) if family == "Arithmetic" else observations


def link_parser_pop(here, out):
    parser = source_path(here, "ParserCalls.lean").read_text()
    pop = "alloc.vec.Vec.pop"
    stack = source_path(here, "LinearExact.lean").read_text()
    shared = decl(stack, pop)
    original = decl(parser, pop)
    if original != shared:
        raise ValueError("Different parser and stack Vec::pop signatures")
    header = "namespace AtomExtract"
    parser = once(parser, header,
                  f"namespace StackExtract\n\n{copied(stack, pop, shared)}\n\nend StackExtract\n\n{header}")
    alias = f"abbrev {pop} := @StackExtract.{pop}"
    before, after = parser.split(header, 1)
    (out / "ParserCalls.lean").write_text(before + header + once(unrecorded(after, original), original, alias))


def prepare(here, parent, out, family):
    out.mkdir()
    name = "Linear" + family
    model = source_path(here, name + ".lean").read_text()
    (out / (name + ".lean")).write_text(model)
    (out / (family + "Observations.lean")).write_text(observe(here, parent, model, family))

    wrapper = (parent / "LinearProgramProof/ProgramEvaluation.lean").read_text()
    wrapper = once(wrapper, "import LinearModel", "import " + family + "Observations")
    wrapper = wrapper.replace("LinearExtract.", "LinearExactExtract.")
    (out / "ProgramEvaluation.lean").write_text(
        public.observe(wrapper).replace("LinearExactExtract.", name + "Extract."))
    for module in ("ProgramStart", "ProgramSource"):
        code = source_path(here, module + ".lean").read_text()
        (out / (module + ".lean")).write_text(code.replace("LinearExactExtract.", name + "Extract."))

    if family == "Arithmetic":
        goal = ("ArithmeticSource", "LiteralSource")
    else:
        delivery = expression.linear_delivery_source(here).replace("StackObservations", "DecimalObservations")
        (out / "DecimalDelivery.lean").write_text(delivery.replace("StackDelivery", "DecimalDelivery")
                                                  .replace("LinearExactExtract.", name + "Extract."))

        link_parser_pop(here, out)
        compiler = source_path(here, "LinearCompileCalls.lean").read_text()
        lowering = ".eval.linear.LinearProgram.lower"
        (out / "LinearCompileCalls.lean").write_text(
            once(compiler, "LinearExtract" + lowering, name + "Extract" + lowering))
        declared = (here / "CompileDeclared.lean").read_text()
        (out / "CompileDeclared.lean").write_text(
            once(declared, "open LinearExtract.eval.linear", "open LinearDecimalExtract.eval.linear"))
        numeric = (here / "NumericDispatch.lean").read_text()
        (out / "NumericDispatch.lean").write_text(once(numeric, "import BinaryCalls", "import DirectCalls"))
        goal = ("DecimalEvaluation",)

    public.modules((out, parent / "ProgramProof", parent / "LinearProgramProof",
                    parent / "ExpressionProof", parent / "ExactProof", parent, here), *goal)


if __name__ == "__main__":
    parent, out = map(Path, sys.argv[1:3])
    family = sys.argv[3]
    if family not in ("Arithmetic", "Decimal"):
        raise ValueError("Unknown arithmetic proof family " + family)
    prepare(Path(__file__).resolve().parent, parent, out, family)
