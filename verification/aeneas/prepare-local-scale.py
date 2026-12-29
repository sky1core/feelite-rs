# SPDX-License-Identifier: Apache-2.0
from pathlib import Path
import sys

source, target = map(Path, sys.argv[1:])
s = source.read_text()
start='theorem signedCastInRange '
if s.count(start) != 1:
    raise ValueError("expected one signedCastInRange boundary")
s=s[:s.index(start)]
def change(old, new, n):
    global s
    if s.count(old) != n:
        raise ValueError(f"expected {n} occurrences of {old!r}, got {s.count(old)}")
    s=s.replace(old,new)

change('import NormalizeReference.CoreWorld.NumberContractDefinitions',
    'import NormalizeTerminal\nimport NormalizeReference.CoreWorld.NumberContractDefinitions',1)
change('namespace Feelite.DivisionOperandScale','namespace Feelite.NormalizeExternalScale\n\nset_option linter.concreteInstances false\nvariable [DecimalNormalizeExtract.ExternalFunctions]',1)
change('feelite_decnum.core.num.U64.carrying_mul_add','DecimalNormalizeExtract.core.num.U64.carrying_mul_add',4)
change('feelite_decnum.core.slice.Slice.first_mut','DecimalNormalizeExtract.core.slice.Slice.first_mut',4)
change('open Feelite.AggregateDecimalDownshift (small_power10_correct)','open Feelite.TrailingZeros (small_power10_correct)',1)
change('decimal_limb.small_power10 ','DecimalNormalizeExtract.decimal_limb.small_power10 ',1)
change('radix_carry.multiply_add','DecimalNormalizeExtract.radix_carry.multiply_add',8)
change('decimal_limb.scale_words','DecimalNormalizeExtract.decimal_limb.scale_words',6)
change('decimal_limb.POWER10_CHUNK_DIGITS','DecimalNormalizeExtract.decimal_limb.POWER10_CHUNK_DIGITS',2)
change('decimal_limb.MAX_POWER10_SHIFT','DecimalNormalizeExtract.decimal_limb.MAX_POWER10_SHIFT',1)
change('decimal_limb.Uint256.scale','DecimalNormalizeExtract.decimal_limb.Uint256.scale',2)
change('rw [is_zero_correct, coefficient_words, Aeneas.Std.bind_ok]',
       'have hz : DecimalNormalizeExtract.Uint256.is_zero x = .ok (decide (coefficientValue x = 0)) :=\n    is_zero_correct x\n  rw [hz, coefficient_words, Aeneas.Std.bind_ok]',1)
for decl in (
    'private theorem V_bound ', 'private theorem zero_array_value ',
    'private theorem carry_step ', 'private theorem four_value_agrees ',
    'private theorem split_full ', 'theorem zero_iff_val_zero ',
    'private theorem cap_chunk_le_total ', 'private theorem large_shift_overflows ',
):
    change(decl, 'omit [DecimalNormalizeExtract.ExternalFunctions] in\n'+decl, 1)

target.write_text(s+'#print axioms scale_correct\nend Feelite.NormalizeExternalScale\n')
