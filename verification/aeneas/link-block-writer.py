# SPDX-License-Identifier: Apache-2.0
from proof_sources import source_path
from pathlib import Path
import sys

from aeneas_declarations import regenerated_models
from aeneas_declarations import arrow_type, declarations, statement, statements, unrecorded

here = regenerated_models(__file__)
outer, prepared, output = map(Path, sys.argv[1:])
raw, linked = outer.read_text(), prepared.read_text()
original, changed = statements(raw), statements(linked)
caller = declarations(raw)
body = declarations(linked)
writer = statements(source_path(here, "PowerWriterProbe.lean").read_text())
target = "fixed_decimal_coefficient.coefficient_into_decimal"
closure = target + ".closure"
instance = closure + ".Insts.CoreOpsFunctionFnMutTupleU64Tuple"
visit = instance + ".call_mut"
split = "decimal_limb.Uint256.split_decimal_blocks"
next_back = "core.slice.iter.IterMut.Insts.CoreIterTraitsDouble_endedDoubleEndedIteratorMutT.next_back"


def once(text, old, new):
    if text.count(old) != 1:
        raise ValueError(f"Expected one occurrence of {old}")
    return text.replace(old, new)


def equal(name, decl, required):
    if decl.split() != required.split():
        raise ValueError(f"Different writer declaration for {name}")


for name, decl in writer.items():
    expected = decl
    if name == "div_word.div_word_in_place":
        expected = f"axiom {name} : Slice Std.U64 → Std.U64 → Result (Std.U64 × (Slice Std.U64))"
        equal(name, decl, expected.replace("axiom ", "def ") + " := WordDivisionInPlace." + name)
    equal(name, original[name], expected)
    if name not in (target + "_loop", target + "_loop.body"):
        equal(name, changed[name], expected)
equal(target, changed[target], f"axiom {target} : {arrow_type(target, original[target])}")
equal(closure, changed[closure], original[closure])
equal(next_back, changed[next_back], f"""axiom {next_back}
    {{T : Type _}} :
    core.slice.iter.IterMut T → Result ((Option T) × (core.slice.iter.IterMut
    T) × (core.slice.iter.IterMut T → Option T → core.slice.iter.IterMut T))""")
parts = (split + "_loop.body", split + "_loop", split,
         closure, visit + "_loop.body", visit + "_loop", visit)
for key in parts:
    if not changed[key].startswith("def") or "sorry" in changed[key]:
        raise ValueError(f"Incomplete block writer at {key}")
probe = once("\n\n".join(body[k] for k in parts), next_back, "Feelite.ReverseWrite.next")
adapter = f"""/-- Recover both captured fields from the updated closure. -/
def write_block (c : {closure}) (w : Std.U64) :
    Result (Unit × {closure}) := do
  let (state, position, buffer) ← {visit} c w
  ok ((), (position state).1, (buffer state).2)

/-- State for repeated calls to the decimal block writer. -/
def block_callback : core.ops.function.FnMut {closure} Std.U64 Unit where
  FnOnceInst := ⟨fun c w => do
    let (r, _) ← write_block c w
    ok r⟩
  call_mut := write_block"""
entry = once(unrecorded(caller[target], statement(caller[target])), f"""let (top, c, c1) ←
    {split}
      {instance}
      input (first, out)
  let (_, out1) := c1
  let (first1, _) := c""",
             f"let (top, first1, out1) ← {split} block_callback input (first, out)")
output.write_text("""module
public import PowerWriterProbe
@[expose] public section

namespace PowerWriter.feelite_decnum

open Aeneas Aeneas.Std Result ControlFlow Error

noncomputable section

""" + probe + "\n\n" + adapter + "\n\n" + entry + "\n\nend\n\nend PowerWriter.feelite_decnum\n")
