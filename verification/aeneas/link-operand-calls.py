# SPDX-License-Identifier: Apache-2.0
from proof_sources import source_path
from pathlib import Path
import sys

from aeneas_declarations import regenerated_models
from aeneas_declarations import declarations, statement
from operand_guards import read_pairs

source, llbc, output = map(Path, sys.argv[1:])
here = regenerated_models(__file__)
probe = declarations(source.read_text())
root = declarations(source_path(here, "RootCallers.lean").read_text())
domain = declarations(source_path(here, "NumberDomainProbe.lean").read_text())

arc = "alloc.rcs.arc.Arc"
if statement(probe[arc]) != "axiom alloc.rcs.arc.Arc (T : Type _) : Type":
    raise ValueError("Unexpected operand Arc declaration")
if statement(probe["number.Number"]) != "axiom number.Number : Type":
    raise ValueError("Expected the abstract operand number")
common = (probe.keys() & domain.keys()) - {"number.Number"}
for name in common:
    if statement(probe[name]) != statement(domain[name]):
        raise ValueError(f"Operand declaration differs from NumberDomainProbe: {name}")
for name in ("value.Entry", "value.ValueLayout", "value.CollectionBacking", "value.Collection",
             "value.FunctionValue", "value.Value"):
    if statement(probe[name]) != statement(root[name]):
        raise ValueError(f"Operand type differs from RootCallers: {name}")
replacements = {
    arc: root[arc],
    "value.Value": probe["value.Value"].replace("@[discriminant isize]\n", ""),
    "number.Number": "abbrev number.Number := feelite.number.Number",
    "diagnostic.Span": "abbrev diagnostic.Span := feelite.diagnostic.Span",
    "eval.failure.EvaluationFailure":
        "abbrev eval.failure.EvaluationFailure := feelite.eval.failure.EvaluationFailure",
}
for name in ("alloc.string.String.Insts.CoreConvertFromShared0Str", "diagnostic.Diagnostic.new",
             "diagnostic.Diagnostic.at_operation", "eval.failure.semantic_stop"):
    if name not in common or not statement(probe[name]).startswith("def "):
        raise ValueError(f"Missing shared operand body: {name}")
    ns, item = name.rsplit(".", 1)
    replacements[name] = f"namespace {ns}\nexport feelite.{ns} ({item})\nend {ns}"
for name in ("value.Value.as_number", "syntax.ast.Op.text", "eval.failure.type_error"):
    if not statement(probe[name]).startswith("def ") or "sorry" in probe[name]:
        raise ValueError(f"Missing operand callee: {name}")
binding = "value.Value.Number value => ok (some value)"
callee = "value.Value.as_number"
if probe[callee].count(binding) != 1:
    raise ValueError("Unexpected as_number binding")
replacements[callee] = probe[callee].replace(binding, "value.Value.Number n => ok (some n)")
blocks = ["import NumberDomainProbe", "open Aeneas Aeneas.Std Result",
          "noncomputable section", "namespace OperandCall"]
for name, block in probe.items():
    if name.startswith(("syntax.ast.ScalarConversion", "syntax.ast.Conversion")):
        continue
    if name in common and name not in replacements:
        continue
    blocks.append(replacements.get(name, block))
for name, (left, right) in zip(("numericPair", "textPair"), read_pairs(llbc), strict=True):
    rows = [f"def {name} (a b : value.Value) : Bool := match a, b with"]
    for lhs in left:
        for rhs in right:
            a = ".Null" if lhs == "Null" else f".{lhs} _"
            b = ".Null" if rhs == "Null" else f".{rhs} _"
            rows.append(f"  | {a}, {b} => true")
    rows.append("  | _, _ => false")
    blocks.append("\n".join(rows))
blocks.append("end OperandCall")
output.write_text("\n\n".join(blocks) + "\n")
