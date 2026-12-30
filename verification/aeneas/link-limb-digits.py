# SPDX-License-Identifier: Apache-2.0
"""Link the digit count to the shared division declarations."""
from proof_sources import source_path
from pathlib import Path
import re
import sys

from aeneas_declarations import regenerated_models
from aeneas_declarations import declarations, statement, statements
from prepare_bindings import once


def link(raw, division):
    raw = re.sub(r"(?m)^(@\[[^\n]*?\]) (def |axiom )", r"\1\n\2", raw)
    probe = declarations(raw)
    reference = statements(division)
    digits = "decimal_limb.Uint256.digits"
    bit_width = "core.num.U64.bit_width"
    names = {digits, bit_width, "payload.coefficient_width", "decimal_limb.POWERS10",
             "decimal_limb.digits_u128", "decimal_limb.estimate_decimal_digits",
             "decimal_limb.powers10", "decimal_limb.powers10_loop0",
             "decimal_limb.powers10_loop0.body", "decimal_limb.powers10_loop0_loop0",
             "decimal_limb.powers10_loop0_loop0.body"}
    if statement(probe[bit_width]) != f"axiom {bit_width} : Std.U64 → Result Std.U32":
        raise ValueError("Unexpected bit width signature")
    if probe.keys() != reference.keys() | names:
        raise ValueError("Unexpected declarations in the standalone digit probe")
    for name in reference.keys() - {digits}:
        if statement(probe[name]).split() != reference[name].split():
            raise ValueError(f"Mismatched dependency: {name}")
    for name in names - {bit_width}:
        body = statement(probe[name])
        if not body.startswith("def ") or "sorry" in body:
            raise ValueError(f"Expected an extracted definition: {name}")
    blocks = [block for name, block in probe.items() if name in names]
    return "\n\n".join(["import DivisionProbe", "open Aeneas Aeneas.Std Result ControlFlow",
                        "open feelite_decnum", "noncomputable section",
                        "namespace LimbDigitsCall", *blocks, "end LimbDigitsCall"]) + "\n"


def share_operand_types(arithmetic, division):
    names = ("Uint256", "fixed_exact.normalized.FixedExactDecimal",
             "fixed_exact.normalized.ExactDecimalRef")
    exact_decls = declarations(arithmetic)
    division_decls = declarations(division)
    shared = []
    for name in names:
        block = exact_decls[name]
        if block != division_decls[name]:
            raise ValueError(f"Mismatched decimal operand type: {name}")
        arithmetic = once(arithmetic, block + "\n\n", "")
        division = once(division, block + "\n\n", "")
        shared.append(block)
    header = "public import Aeneas\n"
    imports = header + "public import DecimalOperandTypes\n"
    types = "\n\n".join(["module\n" + header + "@[expose] public section",
                          "open Aeneas Aeneas.Std", "namespace feelite_decnum",
                          *shared, "end feelite_decnum"]) + "\n"
    return once(arithmetic, header, imports), once(division, header, imports), types


def callers(out):
    """Split the division probe at the digit count and define the count by the linked body."""
    here = regenerated_models(__file__)
    probe = out / "DivisionProbe.lean"
    text = probe.read_text()
    count = "axiom decimal_limb.Uint256.digits : Uint256 → Result Std.I64"
    digits = "decimal_limb.Uint256.digits"
    namespace = "namespace feelite_decnum"
    header = text[text.index("@[expose] public section"):text.index(namespace) + len(namespace)]
    marker = "/-- [feelite_decnum::decimal_limb::{feelite_decnum::Uint256}::digits]:"
    if text.count(marker) != 1 or text.count(count) != 1:
        raise ValueError("Expected one digit declaration in the division probe")
    prefix, rest = text.split(marker)
    declaration, rest = rest.split("\n\n", 1)
    if not declaration.endswith(count):
        raise ValueError("Unexpected digit signature at its source marker")
    text = prefix + rest
    cmp_mag = "/-- [feelite_decnum::{feelite_decnum::Uint256}::cmp_mag]:"
    if text.count(cmp_mag) != 1:
        raise ValueError("Expected one coefficient comparison declaration")
    split = text.index("\n/--", text.index(cmp_mag) + len(cmp_mag))
    base, users = text[:split], text[split:]
    if digits in base or digits not in users:
        raise ValueError("Expected the digit call after the coefficient comparison")
    exact = out / "ExactArithmeticProbe.lean"
    arithmetic, base, types = share_operand_types(exact.read_text(), base + "end feelite_decnum\n")
    linked = source_path(here, "LimbDigitsCall.lean").read_text()
    head, _, body = linked.partition("\n")
    if head != "import DivisionProbe":
        raise ValueError("Expected import DivisionProbe")
    exact.write_text(arithmetic)
    (out / "DecimalOperandTypes.lean").write_text(types)
    (out / "DivisionBase.lean").write_text(base)
    (out / "LimbDigitsCall.lean").write_text(
        f"module\npublic import DivisionBase\n@[expose] public section\n{body}")
    call = count.replace("axiom ", "def ", 1) + " :=\n  LimbDigitsCall." + digits
    probe.write_text("module\npublic import LimbDigitsCall\n" + header + "\n\n" + call + "\n" + users)


if __name__ == "__main__":
    if sys.argv[1] == "--callers":
        callers(Path(sys.argv[2]))
    else:
        source, division, target = map(Path, sys.argv[1:])
        target.write_text(link(source.read_text(), division.read_text()))
