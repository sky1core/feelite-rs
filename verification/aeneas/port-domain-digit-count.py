# SPDX-License-Identifier: Apache-2.0
"""Check the digit-count proofs against the number domain model's digit count.

usage: port-domain-digit-count.py SOURCE_DIR OUTPUT_DIR

The number domain probe extracts `Uint256::digits`, its width helper and the
power table with the text of the standalone digit probe. The script requires
these declarations, the division-probe callees they share and the two opaque
standard-library calls to be the same, then writes the power-table and
digit-count proofs into OUTPUT_DIR/CoreWorld with their references moved to the
number domain model. Lean checks the written files.
"""
from proof_sources import source_path
from pathlib import Path
import sys

from aeneas_declarations import statements

DIGITS = ("decimal_limb.Uint256.digits", "decimal_limb.digits_u128",
          "decimal_limb.estimate_decimal_digits", "payload.coefficient_width", "decimal_limb.POWERS10",
          "decimal_limb.powers10", "decimal_limb.powers10_loop0", "decimal_limb.powers10_loop0.body",
          "decimal_limb.powers10_loop0_loop0", "decimal_limb.powers10_loop0_loop0.body")
SHARED = ("payload.integer_words", "payload.compare_equal_width", "Uint256.cmp_mag",
          "decimal_limb.coefficient_u128", "decimal_limb.power10_u128")
OPAQUE = {"core.num.U64.bit_width": "axiom core.num.U64.bit_width : Std.U64 → Result Std.U32",
          "I64.Insts.CoreConvertFromU32.from":
              "axiom I64.Insts.CoreConvertFromU32.from : Std.U32 → Result Std.I64"}


def replace(text, old, new, count):
    if text.count(old) != count:
        raise ValueError(f"Expected {count} occurrences of {old!r}")
    return text.replace(old, new)


def compare(here):
    digit = statements(source_path(here, "LimbDigitsCall.lean").read_text())
    division = statements(source_path(here, "DivisionProbe.lean").read_text())
    domain = statements(source_path(here, "NumberDomainProbe.lean").read_text())

    def local(name):
        return domain["feelite_decnum." + name].replace("feelite_decnum.", "").split()

    for name in DIGITS:
        if digit[name].split() != local(name):
            raise ValueError(f"Different digit-count declaration: {name}")
    for name in SHARED:
        if division[name].split() != local(name):
            raise ValueError(f"Different shared callee: {name}")
    for name, declaration in OPAQUE.items():
        source = digit if name in digit else division
        if source[name] != declaration or domain[name] != declaration:
            raise ValueError(f"Different opaque declaration: {name}")


def wrap(text, imports, ported_imports):
    head = "".join(f"import {name}\n" for name in imports)
    text = replace(text, head, "", 1)
    if not text.startswith("\n"):
        raise ValueError("Expected a blank line after the imports")
    lines = "".join(f"import {name}\n" for name in ported_imports)
    return lines + "\nnamespace feelite\n" + text.rstrip("\n") + "\n\nend feelite\n"


def port(here, out):
    table = (here / "DecimalPowerTable.lean").read_text()
    table = wrap(table, ["LimbDigitsCall", "DivisionWordProofs", "Mathlib.Tactic.LinearCombination"],
                 ["NumberDomainProbe", "CoreWorld.DivisionWordProofs", "Mathlib.Tactic.LinearCombination"])
    table = replace(table, "\nopen feelite_decnum (Uint256)\n",
                    "\nopen _root_.feelite.feelite_decnum (Uint256)\n", 1)
    table = replace(table, "\nopen LimbDigitsCall\n", "\nopen _root_.feelite.feelite_decnum\n", 1)
    replace(table, "LimbDigitsCall", "", 0)

    count = (here / "LimbDigitCount.lean").read_text()
    count = wrap(count, ["DecimalPowerTable", "DecimalDigitCount", "DivisionLimbQuotientNarrow", "IntegerProjectionDiscard"],
                 ["CoreWorld.DecimalPowerTable", "CoreWorld.DivisionLimbQuotientNarrow", "CoreWorld.IntegerProjectionDiscard"])
    start = count.index("\ntheorem decimal_digits ")
    end = count.index("\nend Feelite.LimbDigitCount\n")
    if start > end or count.count("\ntheorem ") != 3:
        raise ValueError("Unexpected theorems in the digit-count proof")
    count = count[:start] + count[end:]
    count = replace(count, "#print axioms Feelite.LimbDigitCount.decimal_digits\n"
                    "#print axioms Feelite.LimbDigitCount.writer_iff\n", "", 1)
    count = replace(count, "LimbDigitsCall.core.num.U64.bit_width", "core.num.U64.bit_width", 2)
    count = count.replace("LimbDigitsCall.", "feelite_decnum.")
    count = count.replace("feelite_decnum.I64.Insts.CoreConvertFromU32.from",
                          "I64.Insts.CoreConvertFromU32.from")
    count = replace(count, " from IntegerProjectionDiscard\n", " from CoreWorld.IntegerProjectionDiscard\n", 1)
    count = replace(count, "\nopen feelite_decnum (Uint256)\n",
                    "\nopen _root_.feelite.feelite_decnum (Uint256)\n", 1)

    target = out / "CoreWorld"
    target.mkdir(exist_ok=True)
    (target / "DecimalPowerTable.lean").write_text(table)
    (target / "LimbDigitCount.lean").write_text(count)


if __name__ == "__main__":
    here, out = (Path(arg).resolve() for arg in sys.argv[1:])
    compare(here)
    port(here, out)
    print("CoreWorld/DecimalPowerTable CoreWorld/LimbDigitCount")
