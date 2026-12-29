# SPDX-License-Identifier: Apache-2.0
"""Link the extracted scale constructor."""
from proof_sources import source_path
from pathlib import Path
import sys

from aeneas_declarations import regenerated_models
from aeneas_declarations import declarations, statement


def link(text, scale):
    name = "feelite_decnum.DecimalScale"
    source = "namespace feelite_decnum"
    if scale.count(source) != 1 or not scale.endswith("end feelite_decnum\n"):
        raise ValueError("Unexpected namespace for the scale extraction")
    body = scale[scale.index(source):].rstrip()
    defs = declarations(body.replace("@[global_simps, irreducible] def ", "@[global_simps, irreducible]\ndef "))
    if list(defs) != ["I32.Insts.CoreConvertFromU8.from", "DecimalScale", "DecimalScale.DEFAULT",
                      "DecimalScale.new", "DecimalScale.get"]:
        raise ValueError("Unexpected scale declarations")
    if statement(defs["DecimalScale"]) != "def DecimalScale := Std.U8":
        raise ValueError("Unexpected scale representation")
    raw = declarations(text)
    if statement(raw[name]) != f"def {name} := Std.U8":
        raise ValueError("Unexpected environment scale representation")
    constructor = f"axiom {name}.new : Std.I32 → Result (Option {name})"
    if " ".join(statement(raw[name + ".new"]).split()) != constructor:
        raise ValueError("Unexpected external scale constructor")
    external = raw[name] + "\n\n" + raw[name + ".new"]
    if text.count(external) != 1:
        raise ValueError("Expected a single scale type and constructor")
    text = text.replace(external, body)

    header = "module\npublic import Aeneas\n@[expose] public section"
    domain = declarations((source_path(regenerated_models(__file__), "NumberDomainProbe.lean")).read_text())
    if text.count(header) != 1:
        raise ValueError("Unexpected budget header")
    text = text.replace(header, "import OperandCalls")
    failures = declarations((source_path(regenerated_models(__file__), "FailureConversions.lean")).read_text())
    runtime = "outcome.RuntimeFailure"
    payload = "outcome.HostErrorPayload"
    for name in (runtime, payload, "environment.BindingError"):
        if statement(raw[name]) != statement(failures[name]):
            raise ValueError("Unexpected budget type: " + name)
        linked = "" if name == payload else f"abbrev {name} := feelite.{name}"
        text = text.replace(raw[name], linked)
    for name in (runtime + ".Cancelled", "environment.BindingError.InvalidOptions"):
        text = text.replace(name, "feelite." + name)
    for name in ("diagnostic.Span", "diagnostic.Diagnostic",
                 "environment.DivisionMode", "value.Value"):
        expected = statement(domain[name]) if name == "diagnostic.Span" else (
            f"axiom {name} : Type")
        if statement(raw[name]) != expected or text.count(raw[name]) != 1:
            raise ValueError(f"Invalid budget type: {name}")
        ns = "OperandCall" if name.startswith("value.") else "feelite"
        text = text.replace(raw[name], f"abbrev {name} := {ns}.{name}")
    for name in ("number.render_segments.DigitDomain", "number.WideNumber", "number.WideSlots"):
        if statement(raw[name]) != statement(domain[name]) or text.count(raw[name]) != 1:
            raise ValueError("Different budget number storage: " + name)
        text = text.replace(raw[name], f"abbrev {name} := feelite.{name}")
    string = "alloc.string.String.Insts.CoreConvertFromShared0Str"
    if any(statement(raw[n]) != statement(domain[n]) for n in (string, string + ".from")):
        raise ValueError("Unexpected budget string conversion")
    for name in (string, "diagnostic.Diagnostic.new", "diagnostic.Diagnostic.at_operation"):
        if not statement(domain[name]).startswith("def ") or text.count(raw[name]) != 1:
            raise ValueError(f"Missing shared body: {name}")
        ns, item = name.rsplit(".", 1)
        text = text.replace(raw[name], f"namespace {ns}\nexport feelite.{ns} ({item})\nend {ns}")
    text = text.replace(raw[string + ".from"] + "\n\n", "")
    return text.replace("\n\n\n\n", "\n\n")


if __name__ == "__main__":
    source, scale, target = map(Path, sys.argv[1:])
    target.write_text(link(source.read_text(), scale.read_text()))
