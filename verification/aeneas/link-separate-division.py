# SPDX-License-Identifier: Apache-2.0
from proof_sources import source_path
from pathlib import Path
import sys

from aeneas_declarations import regenerated_models
from aeneas_declarations import declarations, rewritten, statement, statements

here = regenerated_models(__file__)
source, output = map(Path, sys.argv[1:])
text = source.read_text()
decls = declarations(text)
calls = statements(text)
limb = "div_word.divide_limb"
digit = statements(source_path(here, "WordDivisionDigitExtract.lean").read_text())
if calls[limb].split() != digit[limb].split():
    raise ValueError("Different division limb")
parts = ("div_word.div_word_loop.body", "div_word.div_word_loop", "div_word.div_word")
for name in parts:
    if not calls[name].startswith("def ") or "sorry" in calls[name]:
        raise ValueError(f"Incomplete separate division: {name}")


def once(body, old, new):
    if body.count(old) != 1:
        raise ValueError(f"Expected one occurrence of {old}")
    return body.replace(old, new)


zip_calls = (("""core.iter.traits.iterator.Iterator.zip.trait_default
      (core.iter.traits.iterator.IteratorSliceIter Std.U64)
      (core.iter.traits.collect.IntoIterator.Blanket
      (core.slice.iter.IterMut.Insts.CoreIterTraitsIteratorIteratorMutAT
      Std.U64)) i im\n""", "Feelite.DivisionZip.init i im\n"),
             ("""core.iter.adapters.zip.Zip.Insts.CoreIterTraitsDouble_endedDoubleEndedIteratorPair.next_back
      (core.slice.iter.Iter.Insts.CoreIterTraitsDouble_endedDoubleEndedIteratorSharedT
      Std.U64)
      (core.slice.iter.Iter.Insts.CoreIterTraitsExact_sizeExactSizeIteratorSharedT
      Std.U64)
      (core.slice.iter.IterMut.Insts.CoreIterTraitsDouble_endedDoubleEndedIteratorMutT
      Std.U64)
      (core.slice.iter.IterMut.Insts.CoreIterTraitsExact_sizeExactSizeIteratorMutT
      Std.U64) z\n""", "Feelite.DivisionZip.next z\n"))
for old, _ in zip_calls:
    if sum(decls[name].count(old) for name in parts) != 1:
        raise ValueError(f"Expected one occurrence of {old}")
blocks = []
for name in parts:
    code = linked = statement(decls[name])
    for old, new in zip_calls:
        linked = linked.replace(old, new)
    blocks.append(rewritten(decls[name], code, linked))
body = "\n\n".join(blocks)
if body.count("div_word.div_word") != 5:
    raise ValueError("Unexpected separate division names")
body = body.replace("div_word.div_word", "div_word")
body = once(body, limb, "WordDivisionDigitExtract." + limb)
if body.count("let z3 := next_back_back z2 (some (word, next_quotient))\n") != 1:
    raise ValueError("Missing quotient writeback")
output.write_text("""module
public import WordDivisionDigitExtract
public import DivisionZip
@[expose] public section

namespace SeparateDivision

open Aeneas Aeneas.Std Result ControlFlow Error

""" + body + "\n\nend SeparateDivision\n")
