# SPDX-License-Identifier: Apache-2.0
from proof_sources import source_path
from pathlib import Path
import re
import sys

from aeneas_declarations import regenerated_models
from aeneas_declarations import declarations, statement, statements, unrecorded


source, output = map(Path, sys.argv[1:])
here = regenerated_models(__file__)
text = source.read_text()
raw = declarations(text)
budget = source_path(here, "OperationBudgetProbe.lean").read_text()
failures = statements(source_path(here, "FailureConversions.lean").read_text())

evaluation = "eval.state.Evaluation"
runtime = "outcome.RuntimeFailure"
failure = "eval.failure.EvaluationFailure"
outcome = "outcome.EvaluationOutcome"
projection = source_path(here, "OutcomeCalls.lean").read_text()
if not all(statement(raw[name]) == failures[name] for name in (runtime, failure)):
    raise ValueError("Outcome failure types differ from FailureConversions")
if statement(raw[evaluation]) not in budget:
    raise ValueError("Outcome state differs from OperationBudgetProbe")
if statement(raw[outcome]) not in projection:
    raise ValueError("Outcome type differs from OutcomeCalls")

wrapper = "eval.evaluate_host_aware"
closure = wrapper + ".closure_4"
conversion = runtime + ".Insts.CoreConvertFromDiagnostic"
deref = "alloc.rcs.arc.Arc.Insts.CoreOpsDerefDeref.deref"
if statement(raw[deref]) not in source_path(here, "PrepareInputProbe.lean").read_text():
    raise ValueError("Outcome operation name dereference differs from PrepareInputProbe")
for name in ("syntax.ast.Op", "syntax.ast.SourceType", "syntax.ast.NamedArguments",
             "syntax.ast.IterationKind", "syntax.ast.Conversion", "syntax.names.Builtin",
             "logic_truth.LogicalOp"):
    if statement(raw[name]) != f"axiom {name} : Type":
        raise ValueError(f"Unexpected outcome declaration for shared type: {name}")

execute = raw[wrapper]
evaluate_call = (
    "  let (value, state1, registers1) ←\n"
    "    eval.source_eval.evaluate\n"
    "      { state with callbacks := s1, division_mode := dm1 } program registers\n"
)
prefix, suffix = execute.split(evaluate_call)
if not prefix.startswith("/-- [feelite::eval::evaluate_host_aware]") or "eval.source_eval.evaluate" in prefix + suffix:
    raise ValueError("Unexpected evaluate call boundary")
header, separator, _ = prefix.partition("\ndef " + wrapper + "\n")
if not separator:
    raise ValueError("Missing extracted outcome wrapper")
kept = unrecorded(execute, statement(execute)).removesuffix(statement(execute))
answers, returned = re.subn(
    r"(?s)ok \(((?:(?!ok \().)*?),\s+registers1, state1\.wide_slots\)", r"ok (\1)", suffix)
if returned != 6 or "registers1" in answers or "wide_slots" in answers:
    raise ValueError("Unexpected evaluation results")
body = (
    kept + "def eval.evaluate_host_aware_from_state\n"
    "  (state : eval.state.Evaluation) (program : eval.linear.LinearProgram) :\n"
    "  Result (core.result.Result outcome.EvaluationOutcome outcome.RuntimeFailure) := do\n"
    "  let (value, state1) ← eval.source_eval.evaluate.answer state program\n" + answers
)
answer = """def eval.source_eval.evaluate.answer
  (state : eval.state.Evaluation) (program : eval.linear.LinearProgram) :
  Result ((core.result.Result value.Value eval.failure.EvaluationFailure) ×
    eval.state.Evaluation) := do
  let (result, state1, _) ←
    eval.source_eval.evaluate state program (alloc.vec.Vec.new value.Value)
  ok (result, state1)"""

parts = [
    text[:text.index("\n/--")].replace(
        "module\npublic import Aeneas\n@[expose] public section",
        "import OutcomeCalls\nimport OperationBudgetProbe"
    ).rstrip(),
    f"abbrev {evaluation} := PowerBudgetExtract.{evaluation}\n"
    f"abbrev {runtime} := feelite.{runtime}\n"
    f"abbrev {failure} := feelite.{failure}",
]
selected = {
    "core.result.Result.and_then", "eval.publication.validate", "eval.source_eval.evaluate",
    conversion, conversion + ".from",
}
for name, block in raw.items():
    if name in selected or name.startswith(("eval.linear.", closure)):
        if name.startswith("eval.linear.") and statement(block).startswith("axiom "):
            raise ValueError(f"Missing extracted linear program declaration: {name}")
        parts.append(block)
parts.extend((answer, body))
linked = "\n\n".join(parts) + "\n\nend OutcomeCall\n"
linked = linked.replace(deref, "PrepareInputExtract." + deref)
linked = linked.replace(runtime + ".Diagnostic", "feelite." + runtime + ".Diagnostic")
for constructor in ("Runtime", "SemanticStop", "SubsetStop", "Failure"):
    linked = linked.replace(f"| {failure}.{constructor} ", f"| feelite.{failure}.{constructor} ")
if "sorry" in linked or "native_decide" in linked:
    raise ValueError("Incomplete outcome execution")
output.write_text(linked)
