# SPDX-License-Identifier: Apache-2.0
"""usage: link-render-public.py MODEL

The backend's Step instance for i128 has no predecessor for a value below the step count, so its
reversed inclusive range fails at zero when the range continues below. The two definitions of
render_public that iterate such a range take the instance written here instead. The parameter
`number` of render_public hides the namespace of the same name, so its body names that namespace
from the root.
"""
from pathlib import Path
import sys

from aeneas_declarations import declarations

STEP = """
def signedStepI128 : core.iter.range.Step Std.I128 := {
  core.iter.range.StepI128 with
  backward_checked := fun start n =>
    if h : Std.I128.min ≤ start.val - n.val then
      ok (some (Std.I128.ofIntCore (start.val - n.val) (by scalar_tac)))
    else ok none
}
"""
NAME = "core.iter.range.StepI128"
RENDER = "number.decimal_text.render_public"
USES = {RENDER + "_loop.body": 1, RENDER: 2}
HEAD = f"\ndef {RENDER}\n  (number : "

path = Path(sys.argv[1])
text = path.read_text()
header = "\nnamespace feelite\n"
if text.count(header) != 1:
    raise ValueError("Unexpected number model")
model = declarations(text)
if {name: block.count(NAME) for name, block in model.items() if NAME in block} != USES or text.count(NAME) != 3:
    raise ValueError("Unexpected use of the i128 step")
for name in USES:
    block = model[name]
    linked = block.replace(NAME, "signedStepI128")
    if name == RENDER:
        signature, body = linked.split(HEAD)
        if body.count("number.decimal_text.") != 2:
            raise ValueError("Unexpected names in render_public")
        linked = signature + HEAD + body.replace("number.decimal_text.", "feelite.number.decimal_text.")
    if text.count(block) != 1:
        raise ValueError(f"Expected {name} once")
    text = text.replace(block, linked)
path.write_text(text.replace(header, STEP + header))
