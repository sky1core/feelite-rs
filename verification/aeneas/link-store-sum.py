# SPDX-License-Identifier: Apache-2.0
from proof_sources import source_path
from pathlib import Path
import re
import sys

from aeneas_declarations import regenerated_models

HEAD = re.compile(r"(?:^|\] )(?:def|axiom|structure|inductive|impl_def)(?:\n  | )(\S+)", re.M)


def declarations(text):
    body = text[text.index("\nnamespace feelite_decnum\n"):text.index("\nend feelite_decnum")]
    found = {}
    for block in body.split("\n/--")[1:]:
        match = HEAD.search(block, block.index("-/\n"))
        if match is None:
            raise ValueError("cannot identify extracted declaration")
        name = match.group(1)
        if name in found:
            raise ValueError(f"duplicate declaration: {name}")
        found[name] = "/--" + block.rstrip()
    return found


raw, out = map(Path, sys.argv[1:3])
here = Path(sys.argv[3]) if len(sys.argv) == 4 else regenerated_models(__file__)
base = declarations(source_path(here, "DivisionProbe.lean").read_text())
mean = declarations(source_path(here, "MeanQuotientCalculate.lean").read_text())
if overlap := base.keys() & mean.keys():
    raise ValueError(f"duplicate imported declarations: {sorted(overlap)}")
base.update(mean)
new = {}
for name, block in declarations(raw.read_text()).items():
    if name in base:
        if block != base[name]:
            raise ValueError(f"imported declaration differs: {name}")
    else:
        new[name] = block
if set(new) != {"wide.mean.store_sum"} or re.search(r"(?:^|\] )axiom\b", new["wide.mean.store_sum"], re.M):
    raise ValueError(f"unexpected store_sum declarations: {sorted(new)}")
out.write_text("import MeanQuotientCalculate\n\nset_option linter.unusedVariables false\nset_option linter.dupNamespace false\n\n"
               "open Aeneas Aeneas.Std Result ControlFlow Error\n\nnoncomputable section\n\n"
               "namespace feelite_decnum\n\n" + new["wide.mean.store_sum"] +
               "\n\nend feelite_decnum\n")
