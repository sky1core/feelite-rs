# SPDX-License-Identifier: Apache-2.0
from proof_sources import source_path
from pathlib import Path
import re
import sys

from aeneas_declarations import regenerated_models

head = re.compile(r"(?:^|\] )(?:def|axiom|structure|inductive|impl_def)(?:\n  | )(\S+)", re.M)
span = re.compile(r", lines [0-9]+:[0-9]+-[0-9]+:[0-9]+")


def declarations(text):
    body = text[text.index("\nnamespace feelite_decnum\n"):text.index("\nend feelite_decnum")]
    found = {}
    for block in body.split("\n/--")[1:]:
        name = head.search(block, block.index("-/\n")).group(1)
        if name in found:
            raise ValueError(f"duplicate declaration: {name}")
        found[name] = "/--" + block.rstrip()
    return found


def rename_duplicate_parent(text):
    for old, new in [
        ('(parentClauses := ["markerCopyInst", "markerCopyInst"])',
         '(parentClauses := ["markerCopyInst", "markerCopyInst1"])'),
        ("  markerCopyInst : core.marker.Copy Self_NonZeroInner\n",
         "  markerCopyInst1 : core.marker.Copy Self_NonZeroInner\n"),
        ("  markerCopyInst := core.num.niche_types.NonZeroU64Inner.Insts.CoreMarkerCopy\n",
         "  markerCopyInst1 := core.num.niche_types.NonZeroU64Inner.Insts.CoreMarkerCopy\n"),
    ]:
        if text.count(old) != 1:
            raise ValueError(f"expected one duplicate Copy-parent pattern: {old!r}")
        text = text.replace(old, new)
    return text


def module(parent, blocks):
    return "".join([
        f"import {parent}\n\nset_option linter.unusedVariables false\nset_option linter.dupNamespace false\n\n"
        "open Aeneas Aeneas.Std Result ControlFlow Error\n\n"
        "noncomputable section\n\nnamespace feelite_decnum\n\n",
        *(block + "\n\n" for block in blocks),
        "end feelite_decnum\n"])


raw, construction, out = map(Path, sys.argv[1:4])
here = regenerated_models(__file__)
base = declarations(source_path(here, "DivisionProbe.lean").read_text())
mean = declarations(source_path(here, "MeanQuotientCalculate.lean").read_text())
if overlap := base.keys() & mean.keys():
    raise ValueError(f"duplicate imported declarations: {sorted(overlap)}")
base.update(mean)
text = "\n".join(span.sub("", line) if line.lstrip().startswith("Source: '") else line
                 for line in raw.read_text().split("\n"))
source = declarations(rename_duplicate_parent(text))
nonzero = ["core.num.nonzero.NonZero.new", "core.num.nonzero.NonZeroU64NonZeroU64Inner.MIN"]
constructors, code = [], []
opaque = set()
for name, block in source.items():
    if name in base:
        if block != base[name]:
            raise ValueError(f"imported declaration differs: {name}")
        continue
    if re.search(r"(?:^|\] )axiom\b", block, re.M):
        opaque.add(name)
    (constructors if name in nonzero else code).append(block)
if opaque != {"core.bool.Bool.then_some", nonzero[0]} or len(constructors) != len(nonzero):
    raise ValueError(f"unexpected opaque declarations: {sorted(opaque)}")
construction.write_text(module("MeanQuotientCalculate", constructors))
out.write_text(module("NonZeroConstruction", code))
