# SPDX-License-Identifier: Apache-2.0
from proof_sources import source_path
from pathlib import Path
import sys

from aeneas_declarations import regenerated_models
from aeneas_declarations import arrow_type, declarations, statement, statements, unrecorded
from exact_arithmetic_repairs import EXCHANGE, STRIP

here = regenerated_models(__file__)
source, stage, output = map(Path, sys.argv[1:])
probe = source.read_text()
original = stage.read_text()
parts = declarations(probe)
old = declarations(original)
calls = statements(probe)
staged = statements(original)
division = statements(source_path(here, "DivisionProbe.lean").read_text())
callees = statements(source_path(here, "RoundedPowerCallees.lean").read_text())


def require(table, name, actual):
    if table[name].split() != actual.split():
        raise ValueError(f"Endpoint probe differs at {name}")


def replace(text, before, after, count=1):
    if text.count(before) != count:
        raise ValueError(f"Expected {count} occurrences of {before!r}")
    return text.replace(before, after)


quantize = "rounded_power.Bound.quantize"
convert = "rounded_power.convert_bracket"
equal_width = "radix_carry.combine_equal_width"
any_bytes = "core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.any"
arithmetic = {"radix_carry.multiply_add": 1, "round.half_even_increment": 4,
              "Uint256.cmp_mag": 8, "Uint256.add_with_status": 4}
add = "Uint256.add_with_status"
for name in (*(name for name in arithmetic if name != add), "Uint256",
             "payload.compare_equal_width", "radix_carry.LimbOp", "radix_carry.combine",
             "radix_carry.multiply_add_loop", "radix_carry.multiply_add_loop.body"):
    require(division, name, calls[name])
require(calls, add, """def Uint256.add_with_status
  (self : Uint256) (rhs : Uint256) : Result (Uint256 × Bool) := do
  let (low, carry) ← radix_carry.combine self rhs radix_carry.LimbOp.Add
  ok (low, ¬ carry)""")
require(calls, equal_width, f"axiom {equal_width} : {arrow_type(equal_width, division[equal_width])}")
require(staged, quantize, f"axiom {quantize} : {arrow_type(quantize, calls[quantize])}")
body = []
for name, decl in parts.items():
    if name in ("rounded_power.append_bounded", "rounded_power.ZERO"):
        require(callees, name, calls[name])
        body.append(decl)
    elif name.startswith((quantize, "rounded_power.quantize_loop")):
        if calls[name].split()[0] not in ("def", "impl_def"):
            raise ValueError(f"Missing endpoint implementation for {name}")
        body.append(decl)
    elif name in (any_bytes, "core.iter.traits.iterator.Iterator.any.default"):
        if not calls[name].startswith("axiom "):
            raise ValueError(f"Expected the extracted iterator declaration: {name}")
    elif name not in (equal_width, "round.half_even_increment", "Uint256.add_with_status",
                      "radix_carry.LimbOp", "radix_carry.combine", "Slice.Insts.CoreCmpPartialEqSlice", convert):
        shared = calls[name]
        for before, after in EXCHANGE if name == STRIP + "_loop.body" else ():
            shared = replace(shared, before, after)
        require(staged, name, shared)
quantized = "\n\n".join(body)
for name, count in arithmetic.items():
    quantized = replace(quantized, name, "_root_.feelite_decnum." + name, count)
quantized = replace(quantized, any_bytes, "_root_.feelite." + any_bytes)

raw = parts[convert]
plain = replace(raw, "def " + convert, "def " + convert + "_raw")
with_state = replace(unrecorded(raw, statement(raw)), "Result rounded_power.RoundedPower\n  := do",
                     "Result (rounded_power.RoundedPower × T0)\n  := do")
with_state = replace(with_state, "then rounded_power.rounded_bracket lower lower",
                     "then\n      let rp ← rounded_power.rounded_bracket lower lower\n      ok (rp, image1)")
with_state = replace(with_state, "(upper, _)", "(upper, image2)", 2)
for indent in ("      ", "    "):
    with_state = replace(with_state, "\n" + indent + "rounded_power.rounded_bracket lower upper",
                         "\n" + indent + "let rp ← rounded_power.rounded_bracket lower upper\n"
                         + indent + "ok (rp, image2)")

signature = " ".join(statement(with_state).partition(":=")[0].split())
signature = replace(signature, "def " + convert, "axiom " + convert)
signature = replace(signature, "(lo : rounded_power.Bound) (hi : rounded_power.Bound) (image : T0) :",
                    ": rounded_power.Bound → rounded_power.Bound → T0 →")
require(staged, convert, signature)

linked = replace(original, old[quantize], quantized)
linked = replace(linked, old[convert], plain + "\n\n" + with_state)
linked = replace(linked, "public import Aeneas\n",
                 "public import Aeneas\npublic import DivisionProbe\n"
                 "public import NormalizeReference.NumberDomainProbe\n")
linked = replace(linked, "namespace PowerStage.feelite_decnum\n",
                 "namespace feelite\n\n" + parts[any_bytes] + "\n\nend feelite\n\n" +
                 "namespace feelite_decnum\n\n" + parts[add] + "\n\nend feelite_decnum\n\n" +
                 "namespace PowerStage.feelite_decnum\n")
output.write_text(linked)
