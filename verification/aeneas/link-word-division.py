# SPDX-License-Identifier: Apache-2.0
from proof_sources import source_path
from pathlib import Path
import re
import sys

from aeneas_declarations import regenerated_models
from aeneas_declarations import arrow_type, declarations, statement, statements, unrecorded

here = regenerated_models(__file__)


def once(text, old, new):
    if text.count(old) != 1:
        raise ValueError(f"Expected one occurrence of {old}")
    return text.replace(old, new)


def traversal(probe):
    raw = declarations(probe)
    calls = statements(probe)
    limb = "div_word.divide_limb"
    digit = statements(source_path(here, "WordDivisionDigitExtract.lean").read_text())
    if calls[limb].split() != digit[limb].split():
        raise ValueError("Different division limb")
    step = "core.slice.iter.IterMut.Insts.CoreIterTraitsDouble_endedDoubleEndedIteratorMutT.next_back"
    if calls[step].split() != f"""axiom {step}
        {{T : Type _}} :
        core.slice.iter.IterMut T → Result ((Option T) × (core.slice.iter.IterMut
        T) × (core.slice.iter.IterMut T → Option T → core.slice.iter.IterMut T))""".split():
        raise ValueError("Different mutable iterator signature")
    name = "div_word.div_word_in_place"
    parts = (name + "_loop.body", name + "_loop", name)
    for key in parts:
        if not calls[key].startswith("def ") or "sorry" in calls[key]:
            raise ValueError(f"Incomplete traversal: {key}")
    body = "\n\n".join(raw[k] for k in parts)
    body = once(body, step, "Feelite.ReverseWrite.next")
    body = once(body, limb, "WordDivisionDigitExtract." + limb)
    return """module
public import WordDivisionDigitExtract
public import ReverseWrite
@[expose] public section

namespace WordDivisionInPlace

open Aeneas Aeneas.Std Result ControlFlow Error

""" + body + "\n\nend WordDivisionInPlace\n"


def provide(probe, module, name, namespace, prefix="", type_prefix=""):
    impl = statements(source_path(here, module + ".lean").read_text())[name]
    signature = arrow_type(name, impl)
    if type_prefix:
        signature = once(signature, "Uint256", type_prefix + "Uint256")
    decl = statements(probe)[prefix + name]
    if decl.split() != f"axiom {prefix}{name} : {signature}".split():
        raise ValueError(f"Expected opaque {prefix}{name} with the extracted signature")
    return once(unrecorded(probe, decl), decl, decl.replace("axiom ", "def ", 1) + " :=\n  " +
                namespace + "." + name)


def division(probe, prefix=""):
    return provide(probe, "WordDivisionInPlace", "div_word.div_word_in_place", "WordDivisionInPlace", prefix)


def separate_division(probe, prefix=""):
    return provide(probe, "SeparateDivisionProbe", "div_word", "SeparateDivision", prefix + "div_word.")


def quantize(probe, separate):
    raw = declarations(probe)
    reference = declarations(separate)
    name = "div_word.div_word"
    closure = name + ".closure"
    methods = tuple(
        f"{closure}.Insts.CoreOpsFunction{trait}TuplePairShared2U64Mut3U64PairU64Mut4U64"
        for trait in ("FnOnce", "FnMut")
    )
    closures = {closure, *methods, methods[0] + ".call_once", methods[1] + ".call_mut"}
    for model in (raw, reference):
        if {key for key in model if key.startswith(name + ".")} != closures:
            raise ValueError("Unexpected separate division closure declarations")
    for key in (*sorted(closures), name, "div_word.divide_limb",
                "div_word.divide_words_loop.body", "div_word.divide_words_loop", "div_word.divide_words"):
        if statement(raw[key]).split() != statement(reference[key]).split():
            raise ValueError(f"Quantize and separate division differ at {key}")
    iter_mut = "core.slice.iter.IterMut.Insts."
    removed = closures | {
        "div_word.divide_words_loop.body", "div_word.divide_words_loop", "div_word.divide_words",
        iter_mut + "CoreIterTraitsIteratorIteratorMutAT",
        iter_mut + "CoreIterTraitsIteratorIteratorMutAT.rposition",
        iter_mut + "CoreIterTraitsDouble_endedDoubleEndedIteratorMutT",
        iter_mut + "CoreIterTraitsDouble_endedDoubleEndedIteratorMutT.next_back",
        iter_mut + "CoreIterTraitsExact_sizeExactSizeIteratorMutT",
    }
    for key in sorted(removed):
        probe = once(probe, raw[key] + "\n\n", "")
    for key in removed:
        if re.search(r"(?<![.\w])" + re.escape(key) + r"(?![.\w])", probe):
            raise ValueError(f"Quantize still refers to the separate division declaration: {key}")
    if closure in probe or re.search(r"(?m)^\s*(?:sorry|admit)\s*$", probe):
        raise ValueError("Incomplete quantize translation after linking separate division")
    probe = separate_division(probe)
    header = "module\npublic import Aeneas\n"
    return once(probe, header, header + "public import SeparateDivisionProbe\n")


def link(probe):
    if "namespace PowerWriter.feelite_decnum" in probe:
        probe = once(probe, "public import Aeneas\n", "public import Aeneas\npublic import WordDivisionInPlace\n")
    elif "namespace PowerStage.feelite_decnum" in probe:
        probe = once(probe, "import Aeneas\n", "import Aeneas\nimport WordDivisionInPlace\n")
        probe = once(probe, "import WordDivisionInPlace\n", "import WordDivisionInPlace\nimport SeparateDivisionProbe\n")
        probe = separate_division(probe)
    else:
        raise ValueError("Unexpected division caller")
    return division(probe)


def callers(out):
    for name in ("ExactArithmeticProbe", "DivisionProbe", "ModuloProbe", "QuantizeProbe",
                 "NormalizeReference/NumberDomainProbe"):
        path = out / (name + ".lean")
        probe = path.read_text()
        if name == "NormalizeReference/NumberDomainProbe":
            probe = separate_division(division(probe, "feelite_decnum."), "feelite_decnum.")
            probe = provide(probe, "BlockWriterProbe", "fixed_decimal_coefficient.coefficient_into_decimal",
                            "PowerWriter.feelite_decnum", "feelite_decnum.", "feelite_decnum.")
            models = ["WordDivisionInPlace", "SeparateDivisionProbe", "BlockWriterProbe"]
        elif name in ("ExactArithmeticProbe", "DivisionProbe", "ModuloProbe"):
            probe = separate_division(division(probe))
            models = ["WordDivisionInPlace", "SeparateDivisionProbe"]
        else:
            probe = division(probe)
            models = ["WordDivisionInPlace"]
        header = "module\npublic import Aeneas\n"
        imports = "".join(f"public import {model}\n" for model in models)
        path.write_text(once(probe, header, header + imports))


if sys.argv[1] == "--callers":
    _, dest = sys.argv[1:]
    callers(Path(dest))
elif sys.argv[1] == "--quantize":
    source, separate, output = map(Path, sys.argv[2:])
    output.write_text(quantize(source.read_text(), separate.read_text()))
else:
    source, output = map(Path, sys.argv[1:])
    text = source.read_text()
    output.write_text(traversal(text) if output.name == "WordDivisionInPlace.lean" else link(text))
