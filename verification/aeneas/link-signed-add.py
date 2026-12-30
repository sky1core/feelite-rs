# SPDX-License-Identifier: Apache-2.0
from proof_sources import source_path
from pathlib import Path
import re
import sys

from aeneas_declarations import regenerated_models
from aeneas_declarations import arrow_type, declarations, statements


here = regenerated_models(__file__)
workspace = "wide.mean.limb_workspace."
add = workspace + "add_to"
closure = add + ".closure"
combine = workspace + "combine"
truncate = "alloc.vec.Vec.truncate"
iterator = "core.iter.traits.iterator.Iterator."
adapter = "core.iter.adapters.map."
mutable = "(core.slice.iter.IterMut.Insts.CoreIterTraitsIteratorIteratorMutAT Std.U64)"
indexed = f"(core.iter.traits.iterator.IteratorEnumerate {mutable})"
signature = f"alloc.vec.Vec Std.U64 → Bool → {workspace}SignedWords → Result (Bool × (alloc.vec.Vec Std.U64))"


def once(text, old, new):
    if text.count(old) != 1:
        raise ValueError(f"Expected one occurrence of {old}")
    return text.replace(old, new)


def extract(original, prepared):
    raw = statements(original.read_text())
    code = statements(prepared.read_text())
    visit, = (k for k in code if k.startswith(closure + ".") and k.endswith(".call_mut"))
    call_once, = (k for k in code if k.startswith(closure + ".") and k.endswith(".call_once"))
    instance = visit.removesuffix(".call_mut")
    standard = adapter + "Map.Insts.CoreIterTraitsIteratorIterator"
    steps = [combine + "_loop.body", combine + "_loop", combine]
    specialized = {adapter + "next_signed", adapter + "into_iter_signed"}
    if (raw.keys() - code.keys() != {standard, standard + ".next"} or
            code.keys() - raw.keys() != specialized or
            {k for k in raw.keys() & code.keys() if raw[k] != code[k]} !=
            {visit, call_once, add, *steps}):
        raise ValueError("Unexpected signed addition specialization")
    direct = once(" ".join(raw[add].split()), f"{combine} ({standard} {indexed} {instance}) words op",
                  f"{combine} words op")
    if direct != " ".join(code[add].split()) or arrow_type(add, code[add]) != signature:
        raise ValueError("The unspecialized add_to caller changed")
    shared = statements(source_path(here, "DivisionProbe.lean").read_text())
    shared[truncate] = statements(source_path(here, "MeanQuotientCalculate.lean").read_text())[truncate]
    order = "Shared0A.Insts.CoreCmpOrd"
    shared[order] = once(shared[order], f"  min := core.cmp.Ord.min.trait_default ({order} OrdInst)\n", "")
    unique = {add, closure, visit, call_once, instance, call_once.removesuffix(".call_once"),
              "core.option.OptionShared0T.copied", iterator + "map.default", *steps, *specialized}
    if code.keys() - shared.keys() != unique - {add}:
        raise ValueError("Unexpected signed addition dependencies")
    for k in code.keys() - unique:
        if code[k] != shared[k]:
            raise ValueError(f"Signed addition differs from the existing definition of {k}")

    result = ["@[reducible]\n" + code[closure],
              "section\nvariable (lib : Feelite.MappedWords.Calls " + closure + ")"]
    body = once(code[visit], visit, add + ".visit")
    result.append(once(body, "core.option.OptionShared0T.copied", "lib.copied"))
    for k in steps:
        binder = "{F : Type _} " if k == steps[0] else "  {F : Type _}\n"
        body = re.sub(r"\bF\b", closure, once(code[k], binder, ""))
        if k == steps[0]:
            body = once(body, adapter + "next_signed", "lib.next (" + add + ".visit lib)")
        elif k == steps[1]:
            body = once(body, steps[0] + "\n", steps[0] + " lib\n")
        else:
            body = once(body, adapter + "into_iter_signed", "lib.intoIter")
            body = once(body, steps[1] + "\n", steps[1] + " lib\n")
        result.append(body)
    body = once(code[add], "def " + add + "\n", "def " + add + ".withIter\n")
    start = body.index("    " + iterator + "enumerate.trait_default")
    stop = body.index("  let (carry, m)", start)
    if " ".join(body[start:stop].split()) != (
            f"{iterator}enumerate.trait_default {mutable} im let (words, map_back) ← "
            f"{iterator}map.default {indexed} {instance} e (b.words, reversed, op)"):
        raise ValueError("Unexpected mapping callback or capture")
    body = once(body, body[start:stop], "    lib.enumerate im\n"
                "  let (words, map_back) ← lib.map e (b.words, reversed, op)\n")
    body = once(body, workspace + "signed_order ", workspace + "signed_order.byOp ")
    result.append(once(body, combine + " words op", combine + " lib words op"))
    result += ["end", f"def {add} := {add}.withIter Feelite.MappedWords.model"]
    return "\n\n".join(result) + "\n"


def link(out):
    division = out / "DivisionProbe.lean"
    code = division.read_text()
    old = statements(code)[add]
    if old.split() != f"axiom {add} : {signature}".split():
        raise ValueError("Unexpected opaque add_to signature")
    mean = source_path(here, "MeanQuotientCalculate.lean").read_text()
    mean_declarations = declarations(mean)
    trim = mean_declarations[truncate]
    first = "core.slice.Slice.first"
    integer = declarations(source_path(here, "DecnumIntegerProbe.lean").read_text())
    if mean_declarations[first] != integer[first]:
        raise ValueError(f"Mean and integer probes disagree at {first}")
    mean = once(mean, mean_declarations[first] + "\n\n", "")
    mean = once(mean, "import DivisionProbe\n", "import DecnumIntegerProbe\n")
    start = code.rindex("/--", 0, code.index(old))
    block = code[start:code.index(old) + len(old)]
    code = once(code, "public import LimbDigitsCall\n", "public import LimbDigitsCall\npublic import MappedWords\n")
    addition = source_path(here, "SignedAdd.lean.in").read_text().rstrip()
    division.write_text(once(code, block, trim + "\n\n" + addition))
    (out / "MeanQuotientCalculate.lean").write_text(once(mean, trim + "\n\n", ""))


if sys.argv[1] == "--callers":
    link(Path(sys.argv[2]))
else:
    original, prepared, output = map(Path, sys.argv[1:])
    output.write_text(extract(original, prepared))
