# SPDX-License-Identifier: Apache-2.0
from proof_sources import source_path
from pathlib import Path
import sys

from aeneas_declarations import regenerated_models
from aeneas_declarations import arrow_type, declarations, rewritten, statement, statements

here = regenerated_models(__file__)
source, out = map(Path, sys.argv[1:])
raw = source.read_text()
calls = statements(raw)
parts = declarations(raw)
ops = statements(source_path(here, "RoundedPowerCallees.lean").read_text())


def replace(s, a, b):
    if s.count(a) != 1:
        raise ValueError(f"Expected one {a}")
    return s.replace(a, b)


def ensure(k, s):
    if calls[k].split() != s.split():
        raise ValueError(f"Unexpected definition in subtraction: {k}")


order = "rounded_power.residue_order"
lt = "core.cmp.Ordering.is_lt"
ensure(lt, f"axiom {lt} : Ordering → Result Bool")
ensure(order, f"axiom {order} : " + arrow_type(order, ops[order]))
ensure("core.slice.iter.IterMut.Insts.CoreIterTraitsIteratorIteratorMutAT",
       """impl_def core.slice.iter.IterMut.Insts.CoreIterTraitsIteratorIteratorMutAT (T :
       Type _) : core.iter.traits.iterator.Iterator (core.slice.iter.IterMut T) T
       := { next := core.slice.iter.IteratorIterMut.next }""")
names = ("rounded_power.subtract_digits_loop.body", "rounded_power.subtract_digits_loop",
         "rounded_power.subtract_digits", "rounded_power.subtract_residue")
if not all(calls[k].startswith("def ") for k in names):
    raise ValueError("Expected both the subtraction loop and caller")
header = raw.split(parts[lt])[0]
header = replace(header, "module\npublic import Aeneas\n@[expose] public section",
                 "import RoundedPowerCallees\nimport MutableSliceZip")
zip_calls = (("""core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair.next
      (core.slice.iter.IterMut.Insts.CoreIterTraitsIteratorIteratorMutAT
      Std.U8) (core.iter.traits.iterator.IteratorSliceIter Std.U8) iter""", "Feelite.MutableSliceZip.next iter"),
             ("""core.iter.traits.iterator.Iterator.zip.trait_default
      (core.slice.iter.IterMut.Insts.CoreIterTraitsIteratorIteratorMutAT
      Std.U8) (SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter
      Std.U8) im denominator""", "Feelite.MutableSliceZip.init im denominator"))
for old, _ in zip_calls:
    if sum(parts[k].count(old) for k in (lt, *names)) != 1:
        raise ValueError(f"Expected one {old}")
blocks = []
for k in (lt, *names):
    code = linked = statement(parts[k])
    for old, new in zip_calls:
        linked = linked.replace(old, new)
    blocks.append(rewritten(parts[k], code, linked))
out.write_text(header + "\n\n".join(blocks) + "\n\nend feelite_decnum\n")
