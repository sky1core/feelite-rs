# SPDX-License-Identifier: Apache-2.0
from proof_sources import source_path
from pathlib import Path
import sys

from aeneas_declarations import regenerated_models
from aeneas_declarations import arrow_type, declarations, rewritten, statement, statements

here = regenerated_models(__file__)
source, stage, output = map(Path, sys.argv[1:])
probe = source.read_text()
original = stage.read_text()
calls = statements(probe)
staged = statements(original)
digits = statements(source_path(here, "PowerDigitsProbe.lean").read_text())
driver = statements(source_path(here, "RoundedPowerDriverCallees.lean").read_text())


def require(name, actual):
    if calls[name].split() != actual.split():
        raise ValueError(f"Digit probe differs at {name}")


def replace(text, before, after):
    if text.count(before) != 1:
        raise ValueError(f"Expected one occurrence of {before!r}")
    return text.replace(before, after)


for name, decl in digits.items():
    if name == "fixed_decimal_coefficient.coefficient_into_decimal":
        provider = statements(source_path(here, "BlockWriterProbe.lean").read_text())
        signature = arrow_type(name, provider[name])
        if decl.split() != f"def {name} : {signature} := PowerWriter.feelite_decnum.{name}".split():
            raise ValueError("Unexpected writer binding")
        decl = f"axiom {name} : {signature}"
    require(name, decl)
for name in ("core.iter.adapters.rev.Rev.Insts.CoreIterTraitsIteratorIterator",
             "core.slice.iter.Iter.Insts.CoreIterTraitsDouble_endedDoubleEndedIteratorSharedT",
             "rounded_power.Bound", "Uint256"):
    require(name, staged[name])
length = ("core.iter.traits.exact_size.ExactSizeIterator.len.default",
          "core.ops.range.RangeUsize.Insts.CoreIterTraitsExact_sizeExactSizeIteratorUsize")
for name in length:
    require(name, driver[name])

target = "rounded_power.Bound.from_nonzero_words"
if staged[target].split() != f"axiom {target} : {arrow_type(target, calls[target])}".split():
    raise ValueError("Incompatible digit constructor")
parts = declarations(probe)
names = ("rounded_power.write_bytes_loop.body", "rounded_power.write_bytes_loop",
         "rounded_power.write_bytes", target)
if any(calls[k].split()[0] != "def" for k in names):
    raise ValueError("Missing body in the digit constructor")
zip_calls = (("""core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair.next
      (core.slice.iter.IterMut.Insts.CoreIterTraitsIteratorIteratorMutAT
      Std.U8) (core.iter.adapters.rev.Rev.Insts.CoreIterTraitsIteratorIterator
      (core.slice.iter.Iter.Insts.CoreIterTraitsDouble_endedDoubleEndedIteratorSharedT
      Std.U8)) iter""", "Feelite.PowerDigitZip.next iter"),
             ("""core.iter.traits.iterator.Iterator.zip.trait_default
      (core.slice.iter.IterMut.Insts.CoreIterTraitsIteratorIteratorMutAT
      Std.U8) (core.iter.traits.collect.IntoIterator.Blanket
      (core.iter.adapters.rev.Rev.Insts.CoreIterTraitsIteratorIterator
      (core.slice.iter.Iter.Insts.CoreIterTraitsDouble_endedDoubleEndedIteratorSharedT
      Std.U8))) im r""", "Feelite.PowerDigitZip.init im r"))
for old, _ in zip_calls:
    if sum(parts[k].count(old) for k in names) != 1:
        raise ValueError(f"Expected one occurrence of {old!r}")
blocks = []
for k in names:
    code = zipped = statement(parts[k])
    for old, new in zip_calls:
        zipped = zipped.replace(old, new)
    blocks.append(rewritten(parts[k], code, zipped))
body = "\n\n".join(blocks)
for name in length:
    body = replace(body, name, "_root_.feelite." + name)
coefficient = "fixed_decimal_coefficient.significant_digit_range"
body = replace(body, coefficient, "_root_.PowerDigits.feelite_decnum." + coefficient)
linked = replace(original, declarations(original)[target], body)
linked = replace(linked, "module\npublic import Aeneas\n",
                 "import Aeneas\nimport RoundedPowerDriverCallees\nimport PowerDigitZip\n")
linked = replace(linked, "public import DivisionProbe\npublic import NormalizeReference.NumberDomainProbe\n"
                 "@[expose] public section\n", "import DivisionProbe\nimport NormalizeReference.NumberDomainProbe\n")
output.write_text(linked)
