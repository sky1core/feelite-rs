#!/usr/bin/env python3
from pathlib import Path
import sys

src, dest = map(Path, sys.argv[1:3])
world = sys.argv[3] if len(sys.argv) >= 4 else "exact"
if world not in {"exact", "division", "number"}:
    raise ValueError(f"Unknown scale proof world: {world}")
text = src.read_text()
old = """import IntegerProjectionWords

namespace Feelite.IntegerProjectionProofs

open Aeneas Aeneas.Std Result ControlFlow Error
open feelite_decnum IntegerProjectionPremises ExactComparisonPremiseModels
open NumberMultiply (Iter radix)
"""
new = """import ExactDecimalArithmeticWords

namespace Feelite.ExactArithmeticOperandScale

open Aeneas Aeneas.Std Result ControlFlow Error
open ExactDecimalArithmeticPremises ExactDecimalArithmeticSpec ExactDecimalArithmeticProof
open feelite_decnum
open Feelite.ExactDecimalArithmeticCanonical.Words (radix)

private abbrev Iter := core.slice.iter.IterMut U64
"""
changes = (
    (old, new, 1),
    ('FirstMutPremise.{0}', 'FirstMutPremise', 3),
    ('IntrinsicPremise', 'CarryingMulAddPremise', 4),
    ('obtain ⟨write, run, written⟩ := h s\n', 'obtain ⟨write, run, written⟩ := h s (by simp [hs])\n', 1),
    ('using words_bound xs', 'using wordsValue_lt xs', 1),
    ('ok_of_spec', 'checked', 2),
    ('end Feelite.IntegerProjectionProofs', '#print axioms scale_correct\nend Feelite.ExactArithmeticOperandScale', 1),
)
if world == "division":
    new = """import DivisionWordProofs
import AggregateDecimalDownshiftPrefix
import NormalizeReference.CoreWorld.NumberContractDefinitions

namespace Feelite.DivisionOperandScale

open Aeneas Aeneas.Std Result ControlFlow Error
open DivisionCorePremises DivisionSpec DivisionProof
open Feelite.AggregateDecimalDownshift (small_power10_correct)
open feelite_decnum
open feelite.Feelite.ExactComparisonPremiseModels (FirstMutPremise IntrinsicPremise)

private abbrev Iter := core.slice.iter.IterMut U64
"""
    changes = (
        (old, new, 1),
        ('using words_bound xs', 'using wordsValue_lt xs', 1),
        ('ok_of_spec', 'checked', 2),
        ('end Feelite.IntegerProjectionProofs', '#print axioms scale_correct\nend Feelite.DivisionOperandScale', 1),
    )
if world == "number":
    new = old.replace("open feelite_decnum ", "open feelite.feelite_decnum ")
    changes = (
        (old, new, 1),
        ("feelite_decnum.core.", "feelite.core.", 8),
        ("by rw [hf, WP.spec_ok]", """by
        have same : decimal_limb.small_power10 k = feelite_decnum.decimal_limb.small_power10 k := by
          unfold decimal_limb.small_power10 feelite_decnum.decimal_limb.small_power10
          unfold decimal_limb.WORD_POWERS10 feelite_decnum.decimal_limb.WORD_POWERS10
          rfl
        rw [same, hf, WP.spec_ok]""", 1),
        ("  rw [is_zero_correct, coefficient_words, Aeneas.Std.bind_ok]", """  have zero_eq :
    feelite.feelite_decnum.Uint256.is_zero x = feelite_decnum.Uint256.is_zero x := rfl
  rw [zero_eq, is_zero_correct, coefficient_words, Aeneas.Std.bind_ok]""", 1),
    )
for before, after, count in changes:
    if text.count(before) != count:
        raise ValueError(f'Unexpected scaling proof port shape: {before!r}')
    text = text.replace(before, after)
if world == "division":
    if len(sys.argv) != 5:
        raise ValueError("Division scale proof requires the cast proof source")
    std = Path(sys.argv[4]).read_text()
    start, end = 'theorem signedCastInRange ', '#print axioms fromU32'
    if std.count(start) != 1 or std.count(end) != 1:
        raise ValueError('Unexpected cast proof source shape')
    casts = std[std.index(start):std.index(end)]
    marker = '#print axioms scale_correct'
    if text.count(marker) != 1:
        raise ValueError('Unexpected scale proof insertion point')
    text = text.replace(marker, casts + '#print axioms toI64\n#print axioms toU64\n' + marker, 1)
dest.write_text(text)
