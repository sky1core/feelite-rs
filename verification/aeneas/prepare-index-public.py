# SPDX-License-Identifier: Apache-2.0
from proof_sources import source_path
from importlib import import_module
from pathlib import Path
import sys
from contextlib import redirect_stdout
from io import StringIO
import re

from prepare_bindings import decl, once
from aeneas_declarations import copied, unrecorded


def qualify_core_opens(out, selected):
    for module, root in selected.items():
        if not module.startswith("CoreWorld/"):
            continue
        source = source_path(root, module + ".lean").read_text()
        text = re.sub(r"(?m)^open .+$", lambda line: re.sub(
            r"(?<![.\w])feelite_decnum\b", "_root_.feelite.feelite_decnum", line[0]), source)
        if text == source:
            continue
        target = out / (module + ".lean")
        target.parent.mkdir(exist_ok=True, parents=True)
        target.write_text(text)
        selected[module] = out


def link_list_builder(model, interval):
    with_layout = "value.Collection.with_layout"
    model = once(model, "\nend StackExtract", "\n" +
                 copied(interval, with_layout, decl(interval, with_layout)) + "\n\nend StackExtract")
    builder = "eval.state.Evaluation.list_from"
    opaque = decl(model, builder)
    actual = decl(interval, builder)
    signature = " ".join(actual.partition(":= do")[0].split())
    expected = (" ".join(opaque.split()).replace("axiom ", "def ", 1)
                .replace(": PowerBudgetExtract.eval.state.Evaluation → feelite.diagnostic.Span → Str → Std.Usize → T1 →",
                         "(self : PowerBudgetExtract.eval.state.Evaluation) (span : feelite.diagnostic.Span) "
                         "(«name» : Str) (new_rows : Std.Usize) (build : T1) :"))
    if signature != expected:
        raise ValueError("Different Evaluation::list_from signature")
    declarations = []
    for name in (
            "core.mem.size_of",
            builder + ".closure",
            builder + ".closure.Insts.CoreOpsFunctionFnOnceTupleDepthLimitEvaluationFailure.call_once",
            builder + ".closure.Insts.CoreOpsFunctionFnOnceTupleDepthLimitEvaluationFailure",
            builder):
        code = decl(interval, name)
        for used in ("value.DepthLimit", "value.ValueLayout.check_depth", with_layout, "eval.collection_depth_limit"):
            code = code.replace(used, "StackExtract." + used)
        code = code.replace("eval.state.Evaluation.spend_memory", "BinaryExtract.eval.state.Evaluation.spend_memory")
        code = code.replace("core.num.Usize.saturating_mul", "feelite.core.num.Usize.saturating_mul")
        declarations.append(copied(interval, name, code))
    start = model.index("/-- [feelite::eval::state::{feelite::eval::state::Evaluation<'a>}::list_from]:")
    end = model.index(opaque, start) + len(opaque)
    return model[:start] + "\n\n".join(declarations) + model[end:]


def prepare(here, base, out):
    out.mkdir()
    expression = import_module("prepare-expression")
    public = import_module("prepare-program")

    def write(name, code):
        (out / (name + ".lean")).write_text(code)

    model = source_path(here, "LinearIndex.lean").read_text()
    result_test = "core.result.Result.is_err"
    opaque_test = decl(model, result_test)
    if " ".join(opaque_test.split()) != (
            "axiom core.result.Result.is_err {T : Type _} {E : Type _} : "
            "core.result.Result T E → Result Bool"):
        raise ValueError("Different Result discriminant test")
    tested = opaque_test.replace("axiom ", "abbrev ", 1) + " := @feelite.core.result.Result.is_err T E"
    model = once(unrecorded(model, opaque_test), opaque_test, tested)
    interval = source_path(here, "LinearInterval.lean").read_text()
    model = link_list_builder(model, interval)
    write("LinearIndex", model)
    budget = (base / "ExactProof/OperationBudgetProbe.lean").read_text()
    publication = (base / "ExactProof/NumberPublication.lean").read_text()
    collection = source_path(here, "CollectionIndexCalls.lean").read_text()
    layout = "value.Collection.layout"
    view = decl(collection, layout)
    stub = decl(publication, layout)
    if " ".join(stub.split()) != (
            "axiom value.Collection.layout {T : Type _} : "
            "OperandCall.value.Collection T → Result value.ValueLayout"):
        raise ValueError("Different collection publication signature")
    if not " ".join(view.split()).startswith(
            "def value.Collection.layout {T : Type _} (self : OperandCall.value.Collection T) : "
            "Result OperandCall.value.ValueLayout := do "):
        raise ValueError("Different collection backing view")
    domain = decl(publication, "value.Value.numeric_domain")
    domain = once(domain, "core.result.Result.err", "PublicationExtract.core.result.Result.err")
    for arg in ("list", "context"):
        domain = once(domain, f"{layout} {arg}", f"BinaryExtract.{layout} {arg}")
    validate = decl(publication, "eval.publication.validate")
    validate = once(validate, "number.DigitDomain.diagnostic_fields",
                    "PublicationExtract.number.DigitDomain.diagnostic_fields")
    write("IndexPublication", "import LinearIndex\nimport NumberPublication\n\n"
          "open Aeneas Aeneas.Std Result\nnoncomputable section\n\n"
          "namespace BinaryExtract\n\n" + view + "\n\nend BinaryExtract\n\n"
          "namespace IndexPublicationExtract\n\n" + domain + "\n\n" + validate +
          "\n\nend IndexPublicationExtract\n")

    execution = source_path(here, "OutcomeExecution.lean").read_text()
    observations = expression.observe_linear(model, budget, execution)
    first = observations.index("namespace PowerBudgetExtract")
    last = observations.index("end PowerBudgetExtract", first) + len("end PowerBudgetExtract\n\n")
    observations = observations[:first] + observations[last:]
    observations = once(observations, "import LinearExact\n",
                        "import IndexPublication\nimport StackObservations\n")
    observations = once(observations, "namespace OutcomeCall\n", "namespace OutcomeCall.Index\n")
    observations = once(observations, "end OutcomeCall\n", "end OutcomeCall.Index\n")
    validation = "PublicationExtract.eval.publication.validate"
    write("IndexObservations", once(observations, validation, "Index" + validation)
          .replace("LinearExactExtract", "LinearIndexExtract"))

    wrapper = (base / "LinearProgramProof/ProgramEvaluation.lean").read_text()
    wrapper = once(wrapper, "import LinearModel", "import IndexObservations")
    wrapper = once(wrapper, validation, "Index" + validation)
    write("ProgramEvaluation", public.observe(wrapper).replace("LinearExtract.", "LinearIndexExtract.")
          .replace("LinearExactExtract.", "LinearIndexExtract."))

    for module in ("ProgramStart", "ProgramSource", "ProgramInvalid", "OrderingProgram"):
        code = source_path(here, module + ".lean").read_text()
        write(module, code.replace("LinearExactExtract.", "LinearIndexExtract.")
              .replace("OutcomeCall.eval", "OutcomeCall.Index.eval"))

    delivery = expression.linear_delivery_source(here)
    write("IndexDelivery", delivery.replace("import StackObservations", "import IndexObservations")
          .replace("Feelite.StackDelivery", "Feelite.IndexDelivery")
          .replace("OutcomeCall.eval", "OutcomeCall.Index.eval")
          .replace("OutcomeCall.core.result.Result.and_then", "OutcomeCall.Index.core.result.Result.and_then")
          .replace("OutcomeCall.outcome.RuntimeFailure.Insts.CoreConvertFromDiagnostic",
                   "OutcomeCall.Index.outcome.RuntimeFailure.Insts.CoreConvertFromDiagnostic")
          .replace("LinearExactExtract", "LinearIndexExtract"))
    boundary = (here / "IndexOperand.lean").read_text()
    write("IndexOperand", once(boundary, "import DivisionProof",
          "import CoreWorld.DivisionProof\nset_option linter.unusedSimpArgs false"))
    modules = ("LinearOrdering", "OrderingKey", "OrderingHost", "OrderingLowering", "IntegerProjection",
               "IndexInstructions", "IndexCollection", "IndexLowering", "IndexSelection", "IndexRun", "IndexPreparedRun", "IndexLiteralRun", "IndexPublic")
    for module in modules:
        write(module, source_path(here, module + ".lean").read_text())
    listing = StringIO()
    with redirect_stdout(listing):
        public.modules((out, base / "ProgramProof", base / "LinearProgramProof", base / "ExpressionProof",
                        base / "ExactProof", base, here), "IndexLinearExports", "IndexCollection",
                       "ExactArithmeticTryFromPayload", "ArithmeticCombine", "ArithmeticMultiply", "ArithmeticExchange")
    selected = {}
    for row in listing.getvalue().splitlines():
        root, module = row.split("\t")
        selected[module] = Path(root)
    qualify_core_opens(out, selected)
    for module, root in selected.items():
        print(root, module, sep="\t")


if __name__ == "__main__":
    base, out = map(Path, sys.argv[1:])
    prepare(Path(__file__).resolve().parent, base, out)
