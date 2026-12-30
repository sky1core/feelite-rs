# SPDX-License-Identifier: Apache-2.0
from pathlib import Path
import sys

from aeneas_declarations import arrow_type, declarations, statements, opaque_product


source, division, output = map(Path, sys.argv[1:])
raw = source.read_text()
kernel = statements(division.read_text())
probe = statements(raw)
default = "feelite_decnum.wide.Wide.Insts.CoreDefaultDefault.default"
fresh = "alloc.vec.Vec.Insts.CoreDefaultDefault.default"
kept = [default, "eval.builtin_aggregate.merge", "eval.builtin_aggregate.fold_band_loop.body",
        "eval.builtin_aggregate.fold_band_loop", "eval.builtin_aggregate.fold_band"]
for full, body in probe.items():
    if full in kept:
        continue
    name = full.removeprefix("feelite_decnum.")
    other = kernel[name]
    if name == "wide.WideRead":
        if not other.startswith("structure wide.WideRead where"):
            sys.exit("Unexpected read view")
        other = "axiom wide.WideRead : Type"
    elif body.startswith("axiom ") and name != fresh:
        other = f"axiom {name} : {arrow_type(name, other)}"
    if body.replace("feelite_decnum.", "").split() != other.split():
        sys.exit(f"Unexpected fold dependency {name}")

header = raw[:raw.index("/--")]
if header.count("public import Aeneas") != 1 or "namespace FoldBandExtract\n" not in header:
    sys.exit("Unexpected fold header")
header = header.replace("public import Aeneas", "public import DivisionProbe")
blocks = declarations(raw)
for name in kept:
    if opaque_product(blocks[name]):
        raise ValueError(f"Extracted band fold declaration has no body: {name}")
init = blocks[default]
if init.count(fresh) != 1:
    sys.exit("Unexpected vector initialization")
init = init.replace(fresh, "feelite_decnum." + fresh)
output.write_text("\n\n".join([header.rstrip(), init, *(blocks[n] for n in kept[1:]),
                               "end FoldBandExtract\n"]))
