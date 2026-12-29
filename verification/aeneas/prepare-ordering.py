# SPDX-License-Identifier: Apache-2.0
from proof_sources import source_path
from importlib import import_module
from pathlib import Path
import sys

from linear_evaluation import observed_evaluation, observed_steps, replace
from prepare_bindings import bindings, once


def observations(model, family="LinearOrdering"):
    parts = [*observed_steps(model), *observed_evaluation(
        model, ".observed", "U32 → PowerBudgetExtract.Poll", "(poll machine.pc)",
        "(fun _ => PowerBudgetExtract.Polls.fixed)")]
    return (f"import {family}\nimport StackObservations\n\n"
            "open Aeneas Aeneas.Std Result ControlFlow Error\n"
            "set_option linter.unusedVariables false\nnoncomputable section\n\n"
            f"namespace {family}Extract\n\n" +
            "\n\n".join(parts) + f"\n\nend {family}Extract\n")


def public_stage(here, checked, out, family="LinearOrdering"):
    def write(module, text):
        (out / (module + ".lean")).write_text(text)

    execution = (checked / "ExpressionProof/StackObservations.lean").read_text()
    _, separator, body = execution.partition("\nnamespace OutcomeCall\n")
    if not separator or not body.endswith("end OutcomeCall\n"):
        raise ValueError("Missing the extracted evaluation publication wrapper")
    body = body.removesuffix("end OutcomeCall\n").replace("LinearExactExtract", family + "Extract")
    body = replace(body, "(poll : PowerBudgetExtract.Poll)",
                   "(poll : U32 → PowerBudgetExtract.Poll)", 2)
    write("OrderingExecution", """import OrderingObservations

open Aeneas Aeneas.Std Result ControlFlow Error

noncomputable section

namespace OutcomeCall.Ordering
""" + body + "end OutcomeCall.Ordering\n")

    delivery = (checked / "ExpressionProof/StackDelivery.lean").read_text()
    delivery = once(delivery, "import StackObservations", "import OrderingExecution")
    delivery = delivery.replace("Feelite.StackDelivery", "Feelite.OrderingPublication")
    delivery = delivery.replace("LinearExactExtract", family + "Extract")
    delivery = once(delivery, "open OutcomeCall.eval (evaluate_host_aware_from_state)",
                    "open OutcomeCall.Ordering.eval (evaluate_host_aware_from_state)")
    delivery = once(delivery, "open OutcomeCall.eval.publication (validate)",
                    "open OutcomeCall.Ordering.eval.publication (validate)")
    delivery = delivery.replace("OutcomeCall.eval.evaluate_host_aware.closure_4",
                                "OutcomeCall.Ordering.eval.evaluate_host_aware.closure_4")
    delivery = delivery.replace("OutcomeCall.core.result.Result.and_then",
                                "OutcomeCall.Ordering.core.result.Result.and_then")
    delivery = delivery.replace("OutcomeCall.outcome.RuntimeFailure.Insts.CoreConvertFromDiagnostic",
                                "OutcomeCall.Ordering.outcome.RuntimeFailure.Insts.CoreConvertFromDiagnostic")
    write("OrderingPublication", delivery.replace("poll : PowerBudgetExtract.Poll",
                                                  "poll : U32 → PowerBudgetExtract.Poll"))

    program = (checked / "ProgramProof/ProgramEvaluation.lean").read_text()
    program = once(program, "import StackObservations", "import OrderingExecution")
    program = program.replace("LinearExactExtract", family + "Extract")
    if program.count("(polls : PowerBudgetExtract.Poll)") != 3:
        raise ValueError("Unexpected public poll call sites")
    write("ProgramEvaluation", program.replace("(polls : PowerBudgetExtract.Poll)",
                                              "(polls : U32 → PowerBudgetExtract.Poll)"))

    start = (here / "ProgramStart.lean").read_text()
    start = start.replace("LinearExactExtract", family + "Extract")
    start = start.replace("observed Polls.fixed", "observed (fun _ => Polls.fixed)")
    start = once(start, "(polls : Polls)", "(polls : U32 → Polls)")
    write("ProgramStart", replace(start, "OutcomeCall.eval.evaluate_host_aware_from_state.observed",
                                  "OutcomeCall.Ordering.eval.evaluate_host_aware_from_state.observed", 2))

    source = (here / "ProgramSource.lean").read_text().replace("LinearExactExtract", family + "Extract")
    source = replace(source, "(polls : PowerBudgetExtract.Polls)",
                     "(polls : U32 → PowerBudgetExtract.Polls)", 2)
    write("ProgramSource", replace(source, "OutcomeCall.eval.evaluate_host_aware_from_state.observed",
                                   "OutcomeCall.Ordering.eval.evaluate_host_aware_from_state.observed", 3))

    prepared = (here / "OrderingProgram.lean").read_text()
    prepared = once(prepared, "open OutcomeCall.eval (evaluate_host_aware_from_state)",
                    "open OutcomeCall.Ordering.eval (evaluate_host_aware_from_state)")
    write("OrderingProgram", once(prepared, "{polls : Polls}", "{polls : U32 → Polls}"))


def prepare(here, checked, out):
    out.mkdir()
    public_stage(here, checked, out)
    model = source_path(here, "LinearOrdering.lean").read_text()
    (out / "OrderingObservations.lean").write_text(observations(model))
    direct = (checked / "ExactProof/DirectCalls.lean").read_text()
    (out / "PrepareInputProbe.lean").write_text(bindings(
        here, direct, host_module="LinearOrdering"))
    dispatch = (here / "NumericDispatch.lean").read_text()
    (out / "NumericDispatch.lean").write_text(once(dispatch, "import BinaryCalls", "import DirectCalls"))
    import_module("prepare-arithmetic-families").link_parser_pop(here, out)
    for module, reference in (
        ("LinearCompileCalls", "LinearExtract.eval.linear.LinearProgram.lower"),
        ("CompileDeclared", "open LinearExtract.eval.linear"),
    ):
        text = source_path(here, module + ".lean").read_text()
        (out / (module + ".lean")).write_text(
            once(text, reference, reference.replace("LinearExtract", "LinearOrderingExtract")))
    import_module("prepare-program").modules(
        (out, checked / "ProgramProof", checked / "LinearProgramProof",
         checked / "ExpressionProof", checked / "ExactProof", checked, here),
        "OrderingInputs", "DeclaredComparison", "DeclarationCapacity", "InputUpdate")


if __name__ == "__main__":
    if sys.argv[1] == "--selected-stage":
        prepare(Path(__file__).resolve().parent, *map(Path, sys.argv[2:]))
    elif sys.argv[1] == "--public-stage":
        checked, out = map(Path, sys.argv[2:])
        public_stage(Path(__file__).resolve().parent, checked, out)
    elif sys.argv[1] == "--prepared-input":
        direct, out = map(Path, sys.argv[2:])
        here = Path(__file__).resolve().parent
        out.write_text(bindings(here, direct.read_text(), host_module="LinearOrdering"))
    else:
        model, out = map(Path, sys.argv[1:])
        out.write_text(observations(model.read_text()))
