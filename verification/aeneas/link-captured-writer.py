# SPDX-License-Identifier: Apache-2.0
from pathlib import Path
import sys

from aeneas_declarations import statements

original, prepared, specialized, output = map(Path, sys.argv[1:])
generic = statements(original.read_text())
linked = statements(prepared.read_text())
raw = specialized.read_text()
defs = statements(raw)
split = "decimal_limb.Uint256.split_decimal_blocks"
writer = "fixed_decimal_coefficient.coefficient_into_decimal"
callback = writer + ".closure.Insts.CoreOpsFunctionFnMutTupleU64Tuple.call_mut"
next_back = "core.slice.iter.IterMut.Insts.CoreIterTraitsDouble_endedDoubleEndedIteratorMutT.next_back"
roots = [split + "_loop.body", split + "_loop", split, writer]
last = [writer + "_loop.body", writer + "_loop"]
if defs.keys() != linked.keys() | set(last) or any(
        defs[k] != (generic if k in last else linked)[k] for k in defs if k not in roots):
    raise ValueError("Changed decimal writer dependency")

model = """import BlockWriterProbe

namespace PowerWriter.feelite_decnum.Captured
open Aeneas Aeneas.Std Result ControlFlow Error
noncomputable section

abbrev Cursor := core.slice.iter.IterMut U8
abbrev Next := Cursor → Result (Option U8 × Cursor × (Cursor → Option U8 → Cursor))
variable (reverseNext : Next)

"""
dependencies = {
    callback + "_loop.body": (next_back, 1),
    callback + "_loop": (callback + "_loop.body", 1),
    callback: (callback + "_loop", 1),
    roots[0]: (callback, 2),
    roots[1]: (roots[0], 1),
    split: (roots[1], 1),
    writer: (split, 1),
}
for key, (callee, count) in dependencies.items():
    decl = defs[key]
    if not decl.startswith("def") or "sorry" in decl or raw.count(decl) != 1:
        raise ValueError(f"Expected one complete definition of {key}")
    if decl.count(callee) != count:
        raise ValueError(f"Unexpected references to {callee}")
    use = "reverseNext" if callee == next_back else callee + " reverseNext"
    model += decl.replace(callee, use) + "\n\n"
output.write_text(model + "end\nend PowerWriter.feelite_decnum.Captured\n")
