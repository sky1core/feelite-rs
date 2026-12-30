# SPDX-License-Identifier: Apache-2.0
from pathlib import Path
import sys

from aeneas_declarations import arrow_type, declarations, statement, opaque_product


source, operands, domain, output = map(Path, sys.argv[1:])
calls = declarations(source.read_text())
values = declarations(operands.read_text())
numbers = declarations(domain.read_text())
instance = "value.Value.Insts.CoreConvertFromI64"
roots = ("eval.builtin_list.count", instance + ".from", instance)
types = {"number.WideNumber": ("structure", ""),
         "number.Repr": ("inductive", " (Wide : Type _)")}
for name, block in calls.items():
    if name in roots:
        continue
    model = values if name.startswith(("alloc.", "value.")) else numbers
    if name in types:
        kind, parameters = types[name]
        if (statement(block) != f"axiom {name}{parameters} : Type"
                or not statement(numbers[name]).startswith(f"{kind} {name}{parameters} where\n")):
            sys.exit(f"Different integer caller type dependency: {name}")
        continue
    if name == "number.Number":
        expected = statement(numbers[name])
    elif name == "number.Number.from_parsed_literal":
        expected = f"axiom {name} : {arrow_type(name, statement(numbers[name]))}"
    else:
        expected = None
    if expected is not None and statement(block).split() == expected.split():
        continue
    if model.get(name) != block:
        sys.exit(f"Different integer caller dependency: {name}")

for name in roots:
    if opaque_product(calls[name]):
        raise ValueError(f"Extracted integer caller has no body: {name}")

method = instance + ".from"
calls[method] = calls[method].replace("Result value.Value", "Result OperandCall.value.Value").replace(
    "ok (value.Value.Number", "ok (OperandCall.value.Value.Number")
output.write_text("""import OperandCalls

open Aeneas Aeneas.Std Result

noncomputable section

namespace OperandCall

namespace number.Number
export feelite.number.Number (from_i64 from_u64)
end number.Number

""" + "\n\n".join(calls[name] for name in roots) + "\n\nend OperandCall\n")
