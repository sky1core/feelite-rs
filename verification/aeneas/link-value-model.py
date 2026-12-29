# SPDX-License-Identifier: Apache-2.0
from proof_sources import source_path
from pathlib import Path
import sys

from aeneas_declarations import regenerated_models
from aeneas_declarations import declarations, statement, unrecorded


source, output = map(Path, sys.argv[1:])
text = source.read_text()
namespace = {"PrepareInputProbe": "PrepareInputExtract",
             "IterationProbe": "IterationExtract"}[source.stem]
if text.count("namespace " + namespace + "\n") != 1:
    sys.exit("Unexpected value model namespace")
arc = "axiom alloc.rcs.arc.Arc (T : Type _) : Type"
if text.count(arc) != 1:
    sys.exit("Unexpected value model Arc declaration")
text = unrecorded(text, arc).replace(arc, "structure alloc.rcs.arc.Arc (T : Type) : Type where\n  val : T")
names = {"value.Entry.mk «name» value": 2}
if namespace == "PrepareInputExtract":
    names.update({"value.Value.layout value": 1, "value.ValueLayout.check_size layout": 1})
    if "read_discriminant" in text:
        sys.exit("Unexpected discriminant read in prepared input")
    for name in ("environment.BindingError", "environment.DivisionMode",
                 "number.render_segments.DigitDomain", "value.Value", "value.SizeLimit"):
        tag = "@[discriminant isize]\ninductive " + name + " where"
        if text.count(tag) != 1:
            sys.exit(f"Unexpected prepared input discriminant for {name}")
        text = text.replace(tag, "inductive " + name + " where")
else:
    tag = "@[discriminant isize]\ninductive number.render_segments.DigitDomain where"
    if text.count(tag) != 1 or "read_discriminant" in text:
        sys.exit("Unexpected digit domain discriminant in iteration")
    text = text.replace(tag, "inductive number.render_segments.DigitDomain where")
    integer = (source_path(regenerated_models(__file__), "DecnumIntegerProbe.lean"))
    kernel = declarations(integer.read_text())
    prefix, _ = text.split("/-- [feelite::diagnostic::Span]", 1)
    caller = declarations(prefix)
    for name in ("fixed_exact.normalized.ExactDecimalRef",
                 "fixed_index.IntegerEndpointError", "fixed_index.bounded_integer_endpoint"):
        block = caller["feelite_decnum." + name]
        stub = statement(block).replace("feelite_decnum.", "").split()
        body = statement(kernel[name]).split()
        if name == "fixed_index.bounded_integer_endpoint":
            signature = "Result (core.result.Result Std.I64 fixed_index.IntegerEndpointError)"
            decimal = "fixed_exact.normalized.ExactDecimalRef"
            if (stub != f"axiom {name} : {decimal} → {signature}".split() or
                    not statement(kernel[name]).startswith(
                        f"def {name}\n  (input : {decimal}) :\n  {signature}\n  := do\n")):
                sys.exit("Unexpected iteration endpoint signature")
        elif stub != body:
            sys.exit(f"Iteration model differs from DecnumIntegerProbe for {name}")
        if text.count(block + "\n\n") != 1:
            sys.exit(f"Unexpected declaration count for {name}")
        text = text.replace(block + "\n\n", "")
    text = text.replace("public import Aeneas\n", "public import Aeneas\npublic import DecnumIntegerProbe\n")
    shadowed = "(operation : Str) (value : value.Value) :"
    if text.count(shadowed) != 1:
        sys.exit("Unexpected iteration endpoint argument")
    before, after = text.split(shadowed)
    text = (before + shadowed.replace("(value ", "(v ") +
            after.replace("match value with", "match v with", 1))
    names.update({"iteration.Cursor.List cursor": 2, "iteration.Cursor.Inclusive next": 2,
                  "iteration.ListCursor.next cursor": 1})
for name, count in names.items():
    if text.count(name) != count:
        sys.exit(f"Unexpected {namespace} name {name}")
    text = text.replace(name, namespace + "." + name)
output.write_text(text)
