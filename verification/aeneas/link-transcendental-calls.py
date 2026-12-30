# SPDX-License-Identifier: Apache-2.0
"""Link the extracted transcendental declarations used by the kernel proofs."""
from proof_sources import source_path
from pathlib import Path
import sys

from aeneas_declarations import regenerated_models
from aeneas_declarations import declarations, statement


def link(source, roots):
    here = regenerated_models(__file__)
    raw = declarations(source)
    root = declarations(roots)
    domain = declarations(source_path(here, "NumberDomainProbe.lean").read_text())
    sample = declarations(source_path(here, "SampleRatioProbe.lean").read_text())
    division = " ".join(source_path(here, "DivisionProbe.lean").read_text().split())
    for name in ("number.Number.exact_operand", "feelite_decnum.Uint256.is_zero", "core.bool.Bool.then_some"):
        if statement(raw[name]) != statement(domain[name]):
            raise ValueError(f"Different declaration in NumberDomainProbe: {name}")
    if statement(raw["number.Number"]) != statement(root["number.Number"]):
        raise ValueError("Different Number in RootCallers")
    if statement(raw["core.bool.Bool.then_some"]) != statement(sample["core.bool.Bool.then_some"]):
        raise ValueError("Different then_some in SampleRatioProbe")
    for name in ("Uint256", "Uint256.is_zero", "fixed_exact.normalized.FixedExactDecimal",
                 "positive_decimal.PositiveDecimal"):
        body = statement(raw["feelite_decnum." + name]).replace("feelite_decnum.", "")
        if " ".join(body.split()) not in division:
            raise ValueError(f"Different declaration in DivisionProbe: {name}")

    positive = "feelite_decnum.positive_decimal.PositiveDecimal.new"
    typed = statement(raw[positive]).replace("let b ←", "let b : Bool ←")
    if typed.split() != statement(domain[positive]).split():
        raise ValueError("Different positive check in NumberDomainProbe")
    blocks = ["import RootCallers", "open Aeneas Aeneas.Std Result", "noncomputable section",
              "namespace TransCall", "open RootCall feelite_decnum",
              statement(raw["syntax.names.TranscendentalBuiltin"]),
              "abbrev number.Number.exact_operand := feelite.number.Number.exact_operand",
              typed, "end TransCall"]
    linked = "\n\n".join(blocks) + "\n"
    if "sorry" in linked or "axiom" in linked:
        raise ValueError("Unexpected incomplete declaration")
    return linked


if __name__ == "__main__":
    lean, output, roots = map(Path, sys.argv[1:])
    output.write_text(link(lean.read_text(), roots.read_text()))
