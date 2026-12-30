# SPDX-License-Identifier: Apache-2.0
from proof_sources import source_path
from pathlib import Path

from prepare_bindings import qualify_collection_arc
import re
import sys

from aeneas_declarations import regenerated_models
from aeneas_declarations import arrow_type, declarations, statements


here = regenerated_models(__file__)
workspace = "wide.mean.limb_workspace."
add = workspace + "combine_ordered"
closure = add + ".closure"
combine = workspace + "combine"
iterator = "core.iter.traits.iterator.Iterator."
adapter = "core.iter.adapters.map."
mutable = "(core.slice.iter.IterMut.Insts.CoreIterTraitsIteratorIteratorMutAT Std.U64)"
source = "(core.iter.traits.iterator.IteratorSliceIter Std.U64)"
target = "MutASlice.Insts.CoreIterTraitsCollectIntoIteratorMutATIterMut"
zip_iter = "core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair"
pair = f"({zip_iter} {source} {mutable})"
indexed = f"(core.iter.traits.iterator.IteratorEnumerate {pair})"
signature = "Slice Std.U64 → Slice Std.U64 → radix_carry.LimbOp → Slice Std.U64 → Result (Std.Usize × (Slice Std.U64))"


def project(s, count):
    s, n = re.subn(r"\bb :=", "snd :=", s)
    if n != count:
        raise ValueError("Unexpected Zip update")
    return re.sub(r"\.b\b", ".snd", s)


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
    specialized = {adapter + "next_ordered", adapter + "into_iter_ordered"}
    if (raw.keys() - code.keys() != {standard, standard + ".next"} or
            code.keys() - raw.keys() != specialized or
            {k for k in raw.keys() & code.keys() if raw[k] != code[k]} !=
            {visit, call_once, add, *steps}):
        raise ValueError("Unexpected ordered combination specialization")
    direct = once(" ".join(raw[add].split()), f"{combine} ({standard} {indexed} {instance}) words op",
                  f"{combine} words op")
    if direct != " ".join(code[add].split()) or arrow_type(add, code[add]) != signature:
        raise ValueError("The unspecialized combine_ordered caller changed")
    shared = statements(source_path(here, "DivisionProbe.lean").read_text())
    unique = {add, closure, visit, call_once, instance, call_once.removesuffix(".call_once"),
              "core.option.OptionShared0T.copied", iterator + "map.default", zip_iter, target,
              *steps, *specialized}
    if code.keys() - shared.keys() != unique:
        raise ValueError("Unexpected ordered combination dependencies")
    for k in code.keys() - unique:
        if code[k] != shared[k]:
            raise ValueError(f"Ordered combination disagrees with the existing definition of {k}")
    result = ["@[reducible]\n" + code[closure], "section\nvariable (lib : Feelite.OrderedWords.Calls)"]
    body = once(code[visit], visit, add + ".visit")
    result.append(once(body, "core.option.OptionShared0T.copied", "lib.copied"))
    for k, updates in zip(steps, (2, 0, 2), strict=True):
        body = once(code[k], "  {F : Type _} {A : Type _}" + (" " if k == steps[0] else "\n"),
                    "  " if k == steps[0] else "")
        body = re.sub(r"\bF\b", closure, body)
        body = re.sub(r"\bA\b", "(core.slice.iter.Iter Std.U64)", body)
        if k == steps[0]:
            body = once(body, adapter + "next_ordered", "lib.next (" + add + ".visit lib)")
        elif k == steps[1]:
            body = once(body, steps[0] + "\n", steps[0] + " lib\n")
        else:
            body = once(body, adapter + "into_iter_ordered", "lib.intoIter")
            body = once(body, "⟨ _, im, _, _ ⟩", "⟨ _, im ⟩")
            body = once(body, steps[1] + "\n", steps[1] + " lib\n")
        result.append(project(body, updates))
    body = once(code[add], "def " + add + "\n", "def " + add + ".withIter\n")
    start = body.index("    " + iterator + "zip.trait_default")
    stop = body.index("  let (carry, m)", start)
    if " ".join(body[start:stop].split()) != (
            f"{iterator}zip.trait_default {source} ({target} Std.U64) i s "
            f"let (e, trait_default_back1) ← {iterator}enumerate.trait_default {pair} z "
            f"let (words, map_back) ← {iterator}map.default {indexed} {instance} e b"):
        raise ValueError("Unexpected iterator inputs or mapping callback")
    body = once(body, body[start:stop], "    lib.zip i s\n"
                "  let (e, trait_default_back1) ← lib.enumerate z\n"
                "  let (words, map_back) ← lib.map e b\n")
    result.append(project(once(body, combine + " words op", combine + " lib words op"), 9))
    result += ["end", f"def {add} := {add}.withIter Feelite.OrderedWords.model"]
    return re.sub(r"\b(wide\.mean\.limb_workspace|payload|radix_carry)\.",
                  r"feelite_decnum.\1.", "\n\n".join(result) + "\n")


def link(out):
    root = source_path(here, "RootCallers.lean")
    code = root.read_text()
    name = "feelite_decnum." + add
    old = statements(code)[name]
    expected = signature.replace("radix_carry.", "feelite_decnum.radix_carry.")
    if old.split() != f"axiom {name} : {expected}".split():
        raise ValueError("Unexpected ordered combination signature")
    block = declarations(code)[name]
    body = source_path(here, "OrderedCombine.lean.in").read_text().rstrip()
    code = once(code, block, body)
    classifier = "feelite.number.decimal_text.classify_digits"
    code = once(code, ":= " + classifier, ":= @" + classifier)
    if code.count("\nimpl_def Pair.Insts.CoreCmpOrd {") != 1:
        raise ValueError("Unexpected median tuple Ord implementation")
    code = once(code, "| value.Value.Number value => ok (some value)",
                      "| value.Value.Number n => ok (some n)")
    (out / root.name).write_text(qualify_collection_arc("import OrderedWords\n" + code))


if sys.argv[1] == "--callers":
    link(Path(sys.argv[2]))
else:
    original, prepared, output = map(Path, sys.argv[1:])
    output.write_text(extract(original, prepared))
