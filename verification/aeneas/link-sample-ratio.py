# SPDX-License-Identifier: Apache-2.0
from proof_sources import source_path
from pathlib import Path
import re
import sys

from aeneas_declarations import declarations as caller_declarations, regenerated_models, statement, unrecorded

head = re.compile(r"(?:^|\] )(?:def|axiom|structure|inductive|impl_def)(?:\n  | )(\S+)", re.M)
span = re.compile(r", lines [0-9]+:[0-9]+-[0-9]+:[0-9]+")


def declarations(text):
    body = text[text.index("\nnamespace feelite_decnum\n"):text.index("\nend feelite_decnum")]
    found = {}
    for block in body.split("\n/--")[1:]:
        name = head.search(block, block.index("-/\n")).group(1)
        if name in found:
            raise ValueError(f"duplicate declaration: {name}")
        found[name] = "/--" + block.rstrip()
    return found


def rename_duplicate_parent(text):
    for old, new in [
        ('(parentClauses := ["markerCopyInst", "markerCopyInst"])',
         '(parentClauses := ["markerCopyInst", "markerCopyInst1"])'),
        ("  markerCopyInst : core.marker.Copy Self_NonZeroInner\n",
         "  markerCopyInst1 : core.marker.Copy Self_NonZeroInner\n"),
        *((f"  markerCopyInst := core.num.niche_types.NonZeroU{width}Inner.Insts.CoreMarkerCopy\n",
           f"  markerCopyInst1 := core.num.niche_types.NonZeroU{width}Inner.Insts.CoreMarkerCopy\n")
          for width in (64, 128)),
    ]:
        if text.count(old) != 1:
            raise ValueError(f"expected one duplicate Copy-parent pattern: {old!r}")
        text = text.replace(old, new)
    return text


def module(parents, blocks):
    return "".join([
        *(f"import {parent}\n" for parent in parents),
        "\nset_option linter.unusedVariables false\nset_option linter.dupNamespace false\n\n"
        "open Aeneas Aeneas.Std Result ControlFlow Error\n\n"
        "noncomputable section\n\nnamespace feelite_decnum\n\n",
        *(block + "\n\n" for block in blocks),
        "end feelite_decnum\n"])


def once(text, old, new):
    if text.count(old) != 1:
        raise ValueError(f"Unexpected sample-ratio iterator form: {old}")
    return text.replace(old, new)


def repair_reverse_division(source):
    iterator = "core.slice.iter.IterMut.Insts.CoreIterTraitsDouble_endedDoubleEndedIteratorMutT"
    next_back = iterator + ".next_back"
    expected = f"""axiom {next_back} {{T : Type _}} :
        core.slice.iter.IterMut T → Result ((Option T) × (core.slice.iter.IterMut T) ×
          (core.slice.iter.IterMut T → Option T → core.slice.iter.IterMut T))"""
    if statement(source.pop(next_back)).split() != expected.split():
        raise ValueError("Unexpected mutable next_back signature")
    source.pop(iterator)
    divide = "fixed_sqrt.sample_ratio.divide_ratio"
    for name in (divide, divide + "_loop", divide + "_loop.body"):
        block = source[name]
        code = statement(block)
        body = re.sub(r"core\.iter\.adapters\.rev\.Rev\s+\(core\.slice\.iter\.IterMut\s+Std\.U64\)",
                      "Feelite.ReverseWrite.Cursor Std.U64", code)
        if name.endswith(".body"):
            body = once(body, f"""let (o, iter1, next_back, _) ←
    core.iter.adapters.rev.Rev.Insts.CoreIterTraitsIteratorIterator.next
      ({iterator}
      Std.U64) iter""", "let (o, iter1, next_back) ← Feelite.ReverseWrite.next iter")
            body = once(body, "next_back iter1", "next_back iter1 none")
            body = once(body, "let _ ← Array.index_usize a 0#usize", "let digit ← Array.index_usize a 0#usize")
            body = once(body, "next_back r\n", "next_back r (some digit)\n")
        if name == divide:
            body = once(body, f"""    let (iter, trait_default_back) ←
      core.iter.traits.iterator.Iterator.rev.trait_default
        (core.slice.iter.IterMut.Insts.CoreIterTraitsIteratorIteratorMutAT
        Std.U64)
        ({iterator}
        Std.U64) im
""", "")
            body = once(body, f"{divide}_loop iter ", f"{divide}_loop im ")
            body = once(body, "    let im1 := trait_default_back back\n    let s1 := iter_mut_back im1",
                        "    let s1 := iter_mut_back back")
        if code == body:
            raise ValueError(f"Missing mutable reverse iterator in {name}")
        source[name] = unrecorded(block, code).removesuffix(code) + body


raw, mean_caller, construction, out = map(Path, sys.argv[1:])
here = regenerated_models(__file__)
base = declarations(source_path(here, "DivisionProbe.lean").read_text())
mean = declarations(source_path(here, "MeanQuotientCalculate.lean").read_text())
if overlap := base.keys() & mean.keys():
    raise ValueError(f"duplicate imported declarations: {sorted(overlap)}")
base.update(mean)
text = "\n".join(span.sub("", line) if line.lstrip().startswith("Source: '") else line
                 for line in raw.read_text().split("\n"))
source = declarations(rename_duplicate_parent(text))
repair_reverse_division(source)
nonzero = ["core.num.nonzero.NonZero.new", "core.num.nonzero.NonZeroU64NonZeroU64Inner.MIN"]
constructors, code = [], []
opaque = set()
for name, block in source.items():
    if name in base:
        if block != base[name]:
            raise ValueError(f"imported declaration differs: {name}")
        continue
    if re.search(r"(?:^|\] )axiom\b", block, re.M):
        opaque.add(name)
    (constructors if name in nonzero else code).append(block)
if opaque != {"core.bool.Bool.then_some", nonzero[0],
              "core.num.niche_types.NonZeroU128Inner",
              "core.num.niche_types.NonZeroU128Inner.Insts.CoreCloneClone.clone"}:
    raise ValueError(f"unexpected opaque declarations: {sorted(opaque)}")
mean_min = caller_declarations(mean_caller.read_text())[nonzero[1]]
if not statement(mean_min).startswith(f"def {nonzero[1]}\n"):
    raise ValueError("Missing extracted mean divisor constant")
constructors.append(mean_min)
construction.write_text(module(("MeanQuotientCalculate",), constructors))
out.write_text(module(("NonZeroConstruction", "ReverseWrite"), code))
