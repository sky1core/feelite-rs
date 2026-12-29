# SPDX-License-Identifier: Apache-2.0
from proof_sources import source_path
from pathlib import Path
import sys

from aeneas_declarations import regenerated_models
from aeneas_declarations import declarations, statement

source, operand, prepared, output = map(Path, sys.argv[1:])
here = regenerated_models(__file__)
domain = declarations(source_path(here, "NumberDomainProbe.lean").read_text())
reference = declarations(operand.read_text())
text = source.read_text()
head, _ = text.split("\nmutual\n")
raw = declarations(head)


def replace(old, new):
    global text
    if text.count(old) != 1:
        raise ValueError(f"Unexpected outcome declaration: {old[:80]}")
    text = text.replace(old, new)


def share(name, expected, namespace):
    if statement(raw[name]) != expected:
        raise ValueError(f"Outcome type differs: {name}")
    replace(raw[name], f"abbrev {name} := {namespace}.{name}")


replace("module\npublic import Aeneas\n@[expose] public section", "import OperandCalls\nimport PrepareInputProbe")
arc = "alloc.rcs.arc.Arc"
if prepared.read_text().count(f"structure {arc} (T : Type) : Type where\n  val : T\n") != 1:
    raise ValueError("Unexpected prepared input Arc")
if statement(raw[arc]) != f"axiom {arc} (T : Type _) : Type":
    raise ValueError("Unexpected syntax Arc")
replace(raw[arc], f"abbrev {arc} := PrepareInputExtract.{arc}")

replace("namespace feelite\n", "namespace OutcomeCall\n")
replace("end feelite\n", "end OutcomeCall\n")
for name in ("core.result.Result.Err.constructor", "P.Insts.CoreOpsFunctionFnOnceTupleEResult.call_once",
             "core.option.Option.map_or"):
    if not statement(raw[name]).startswith("def "):
        raise ValueError(f"Missing outcome callee: {name}")
if not statement(domain["diagnostic.Diagnostic"]).startswith("structure diagnostic.Diagnostic where\n"):
    raise ValueError("Expected the diagnostic record")
share("diagnostic.Span", statement(domain["diagnostic.Span"]), "feelite")
share("diagnostic.Diagnostic", "axiom diagnostic.Diagnostic : Type", "feelite")
for name in ("value.Entry", "value.ValueLayout", "value.CollectionBacking", "value.Collection",
             "value.FunctionValue", "number.Number", "value.Value"):
    if statement(raw[name]) != statement(reference[name]):
        raise ValueError(f"Operand type differs: {name}")
    if name in ("value.Entry", "number.Number", "value.Value"):
        replace(raw[name], f"abbrev {name} := OperandCall.{name}")
    else:
        replace(raw[name] + "\n\n", "")
replace("value.Value.Null warnings", "OperandCall.value.Value.Null warnings")
replace("value.Value diagnostic.Diagnostic) error (core.result.Result.Ok value)",
        "OperandCall.value.Value feelite.diagnostic.Diagnostic) error (core.result.Result.Ok value)")
replace("core.result.Result.Err.constructor value.Value",
        "core.result.Result.Err.constructor OperandCall.value.Value")
if statement(raw["syntax.ast.Op"]) != statement(reference["syntax.ast.Op"]):
    raise ValueError("Operand operator type differs")
replace(raw["syntax.ast.Op"], "abbrev syntax.ast.Op := OperandCall.syntax.ast.Op")
replace("  (diagnostic : diagnostic.Diagnostic)", "  (issue : diagnostic.Diagnostic)")
replace("then ok (outcome.EvaluationOutcome.NullWithError diagnostic)",
        "then ok (outcome.EvaluationOutcome.NullWithError issue)")
replace("value.Value.Null warnings (some\n      diagnostic))", "value.Value.Null warnings (some\n      issue))")
if "sorry" in text or "native_decide" in text:
    raise ValueError("Incomplete outcome body")
output.write_text("\n".join(line.rstrip() for line in text.split("\n")))
