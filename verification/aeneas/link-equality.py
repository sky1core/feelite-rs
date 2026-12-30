# SPDX-License-Identifier: Apache-2.0
from pathlib import Path
import re
import sys

from aeneas_declarations import arrow_type, declarations, statement

source, binary, operand, domain, output = map(Path, sys.argv[1:])
text = source.read_text()
if "sorry" in text or "native_decide" in text:
    raise ValueError("Incomplete equality extraction")
raw = declarations(text)
caller = declarations(binary.read_text())
values = declarations(operand.read_text())
kernel = declarations(domain.read_text())
base = "eval.builtin_collection_equal."
names = {}


def same(key, other):
    if statement(raw[key]).split() != statement(other[key]).split():
        raise ValueError("Different equality declaration: " + key)


def callee(key, external, body):
    signature = arrow_type(key, statement(body[key]))
    if statement(external[key]).split() != f"axiom {key} : {signature}".split():
        raise ValueError("Different equality signature: " + key)


for key in ("diagnostic.Span", "alloc.rcs.arc.Arc", "value.Entry", "value.ValueLayout",
            "value.CollectionBacking", "value.Collection", "value.FunctionValue",
            "number.Number", "value.Value"):
    same(key, caller)
    same(key, values)
    names[key] = "OperandCall." + key
names["diagnostic.Span"] = "PowerBudgetExtract.diagnostic.Span"
for case in ("Null", "Boolean", "Number", "String", "List", "Context", "Function"):
    names["value.Value." + case] = "OperandCall.value.Value." + case
same("eval.failure.EvaluationFailure", values)
names["eval.failure.EvaluationFailure"] = "feelite.eval.failure.EvaluationFailure"
same("eval.failure.type_error", caller)
callee("eval.failure.type_error", raw, values)
names["eval.failure.type_error"] = "OperandCall.eval.failure.type_error"
callee("number.Number.compare", raw, kernel)
names["number.Number.compare"] = "feelite.number.Number.compare"
callee(base + "check_operands", caller, raw)
pair = "value.Value × value.Value"
compare = base + "compare_expression"
header = statement(raw[compare]).split(":=", 1)[0]
expected = f"def {compare} (span : diagnostic.Span) (operation : Str) (p : ({pair})) :"
result = "Result (core.result.Result Bool eval.failure.EvaluationFailure)"
if header.split() != (expected + " " + result).split() or statement(caller[compare]).split() != (
        f"axiom {compare} : diagnostic.Span → Str → ({pair}) → {result}").split():
    raise ValueError("Different comparison pair signature")

head = text.split("/--", 1)[0]
blocks = [head.replace("module\npublic import Aeneas\n@[expose] public section",
                       "import OperationBudgetProbe").rstrip()]
identifier = re.compile(r"\b[A-Za-z_]\w*(?:\.\w+)+\b")
for key, block in raw.items():
    if not (key.startswith(("core.mem.", "Str.Insts.", base, "value.ValueKind")) or
            key in ("Bool.Insts.CoreCmpOrd.cmp", "core.slice.Slice.last_mut", "alloc.vec.Vec.clear",
                    "alloc.rcs.arc.Arc.Insts.CoreCmpOrd.cmp", "value.Value.kind")):
        continue
    if key in (base + "match_context_keys", base + "first_child"):
        continue
    code = statement(block)
    linked = identifier.sub(lambda m: names.get(m[0], m[0]), code)
    if code.split('"')[1::2] != linked.split('"')[1::2]:
        raise ValueError("Literal changed in " + key)
    blocks.append(block.removesuffix(code) + linked)
blocks.append("end EqualityExtract")
output.write_text("\n\n".join(blocks) + "\n")
