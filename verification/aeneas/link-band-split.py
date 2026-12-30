# SPDX-License-Identifier: Apache-2.0
from proof_sources import source_path
from pathlib import Path
import hashlib
import sys

from aeneas_declarations import regenerated_models
from aeneas_declarations import arrow_type, declarations, statements


source, output = map(Path, sys.argv[1:])
directory = regenerated_models(__file__)
raw = source.read_text()
blocks = declarations(raw)
probe = statements(raw)
division = statements(source_path(directory, "DivisionProbe.lean").read_text())
mean = statements(source_path(directory, "MeanQuotientCalculate.lean").read_text())
fold = statements(source_path(directory, "FoldBandProbe.lean").read_text())
providers = [name for name, body in probe.items()
             if name.startswith(("core.iter.", "core.slice.", "core.option."))
             and body.split()[0] == "axiom"]
external = "\n".join(" ".join(probe[name].split()) for name in providers)
if hashlib.sha256(external.encode()).hexdigest() != "ce26e2d37247cb829b640a182ed7510c54769eb641169c114bc8783eb94cf49a":
    sys.exit("Unexpected iterator or option signatures")

header = raw[:raw.index("/--")]
imports = "module\npublic import Aeneas\n@[expose] public section"
if header.count(imports) != 1 or header.count("namespace feelite\n") != 1:
    sys.exit("Unexpected band split header")
header = header.replace(imports, "import BandIterator\nimport MeanQuotientCalculate")
header = header.replace("namespace feelite\n", "namespace BandSplitExtract\n")
pieces = [header.rstrip()]
for full, body in probe.items():
    if full in providers:
        continue
    if full.startswith(("core.num.", "feelite_decnum.")) or full in fold:
        if full == "feelite_decnum.wide.Wide.Insts.CoreDefaultDefault":
            pieces.append(blocks[full])
            continue
        name = full.removeprefix("feelite_decnum.")
        other = fold.get(full) or division.get(name) or mean[name]
        other = other.replace("feelite_decnum.", "")
        if name == "wide.WideRead":
            if not other.startswith("structure wide.WideRead where"):
                sys.exit("Expected a concrete read view")
            other = "axiom wide.WideRead : Type"
        elif body.split()[0] == "axiom" and other.startswith("def "):
            other = f"axiom {name} : {arrow_type(name, other)}"
        if body.replace("feelite_decnum.", "").split() != other.split():
            sys.exit(f"Unexpected aggregate dependency {name}")
    elif body.split()[0] == "axiom":
        sys.exit(f"Unlinked aggregate dependency {full}")
    else:
        pieces.append(blocks[full])

text = "\n\n".join([*pieces, "end BandSplitExtract\n"])
for name in ("core.num.niche_types.NonZeroU64Inner", "core.num.nonzero.NonZero",
             "core.num.I128.unsigned_abs"):
    text = text.replace(name, "feelite_decnum." + name)
for name in ("feelite_decnum.wide.Wide.Insts.CoreDefaultDefault.default",
             "eval.builtin_aggregate.merge", "eval.builtin_aggregate.fold_band"):
    text = text.replace(name, "FoldBandExtract." + name)
output.write_text(text.replace("core.iter.sources.once.once ", "BandSplitExtract.once "))
