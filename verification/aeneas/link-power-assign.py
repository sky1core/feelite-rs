# SPDX-License-Identifier: Apache-2.0
from proof_sources import source_path
from pathlib import Path
import sys

from aeneas_declarations import regenerated_models
from aeneas_declarations import arrow_type, declarations, statements, unrecorded

here = regenerated_models(__file__)
raw, read, write, stage, output, linked = map(Path, sys.argv[1:])
original = stage.read_text()
read_text = read.read_text()
write_text = write.read_text()
inputs = statements(read_text)
outputs = statements(write_text)
staged = statements(original)
increment = statements(source_path(here, "BoundIncrementProbe.lean").read_text())
prefix = statements(source_path(here, "PowerMultiplyProbe.lean").read_text())


def require(actual, expected):
    if actual.split() != expected.split():
        raise ValueError(f"Incompatible power multiplication declaration: {actual}")


def replace(text, before, after):
    if text.count(before) != 1:
        raise ValueError(f"Expected one occurrence of {before!r}")
    return text.replace(before, after)


bound = "rounded_power.Bound"
method = bound + ".multiply_assign"
access = bound + ".prefix"
carry = bound + ".increment"
mul = "rounded_power.multiply_prefix"
side = "rounded_power.BoundSide"
raw_code = statements(raw.read_text())
for source in (inputs, outputs, raw_code):
    require(source[side], staged[side])
for source in (inputs, outputs):
    require(source[bound], staged[bound])
    require(source[access], staged[access])
    require(source[mul], f"axiom {mul} : {arrow_type(mul, prefix[mul])}")
require(increment[bound], staged[bound])
require(outputs[carry], f"axiom {carry} : {arrow_type(carry, increment[carry])}")
wrapper = """def rounded_power.Bound.multiply_assign
  (self : rounded_power.Bound) (rhs : Option rounded_power.Bound)
  (side : rounded_power.BoundSide) (ring : Slice Std.U8) :
  Result (rounded_power.Bound × (rounded_power.Bound → rounded_power.Bound) ×
    (Option rounded_power.Bound) × (Slice Std.U8)) := do
  let view := fun (x : rounded_power.Bound) =>
    (⟨x.digits, x.len, x.exp⟩ : _root_.feelite_decnum.rounded_power.Bound)
  let pack := fun (x : _root_.feelite_decnum.rounded_power.Bound) =>
    (⟨x.digits, x.len, x.exp⟩ : rounded_power.Bound)
  let ((exp, position, lost), ring1) ←
    _root_.feelite_decnum.rounded_power.Bound.multiply_read (view self) (rhs.map view) ring
  let (out, back, ring2) ←
    _root_.feelite_decnum.rounded_power.Bound.multiply_write (view self) side ring1 exp position lost
  ok (pack out, fun x => pack (back (view x)), rhs, ring2)"""
require(staged[method], f"axiom {method} : {arrow_type(method, wrapper)}")
require(staged[method], f"axiom {method} : {arrow_type(method, raw_code[method])}")
reads = declarations(read_text)
writes = declarations(write_text)
loops = (method + "_loop.body", method + "_loop", method)
if any(not outputs[k].startswith("def ") for k in loops) or not inputs[method].startswith("def "):
    raise ValueError("Missing multiplication body")
head = read_text.split(reads[bound])[0]
head = replace(head, "public import Aeneas", "public import PowerMultiplyProbe\npublic import BoundIncrementProbe")
pre = replace(reads[method], "def " + method, "def " + bound + ".multiply_read")
post = "\n\n".join(writes[k] for k in loops).replace(method, bound + ".multiply_write")
output.write_text(head + reads[access] + "\n\n" + pre + "\n\n" + post + "\n\nend feelite_decnum\n")
adapter = """/-- [Endpoint direction in the multiplication contracts] -/
def rounded_power.Bound.multiply_assign
  (self : rounded_power.Bound) (rhs : Option rounded_power.Bound)
  (up : Bool) (ring : Slice Std.U8) :=
  rounded_power.Bound.multiply_assign.bySide self rhs (if up then .Upper else .Lower) ring"""
result = replace(original, declarations(original)[side], "")
implementation = method + ".bySide"
result = result.replace(method, implementation)
opaque = staged[method].replace(method, implementation)
result = replace(unrecorded(result, opaque), opaque, wrapper.replace(method, implementation) + "\n\n" + adapter)
result = result.replace(side, "_root_.feelite_decnum." + side)
linked.write_text(replace(result, "import Aeneas\n", "import Aeneas\nimport PowerAssignProbe\n"))
