# SPDX-License-Identifier: Apache-2.0
from proof_sources import source_path
from pathlib import Path
import re
import sys

from aeneas_declarations import regenerated_models
from aeneas_declarations import copied, statements
from prepare_bindings import decl


def qualify(code):
    for namespace, pattern in (
        ("OperandCall", r"value\.(?:CollectionBacking|LayoutUse(?!\.(?:scalar|ATOM_BYTES|append))|"
         r"ValueLayout(?!\.(?:scalar|empty|push_sized|child_size|with_child_size|check_size|push_checked))|"
         r"Value(?!\.(?:layout|kind))|Collection(?!\.(?:as_slice|layout|with_layout)))"),
        ("BinaryExtract", r"alloc\.rcs\.arc\.Arc\.Insts\.CoreOpsDerefDeref\.deref|"
         r"eval\.failure\.EvaluationFailure(?=\.Insts)"),
        ("feelite", r"diagnostic\.(?:Span|Diagnostic)|eval\.failure\.EvaluationFailure|"
         r"alloc\.string\.String\.Insts\.CoreConvertFromShared0Str|"
         r"number\.(?:Number(?!\.public_domain)|render_segments\.DigitDomain)|"
         r"feelite_decnum\.fixed_index|core\.num\.I64\.unsigned_abs|"
         r"core\.result\.Result\.ok|core\.option\.Option\.map_or"),
        ("OperandCall", r"alloc\.rcs\.arc\.Arc(?!\.new|\.Insts)"),
    ):
        code = re.sub(r"(?<![.\w])(?:" + pattern + r")\b",
                      lambda match: namespace + "." + match[0], code)
    return code


LAYOUT = (
    "value.Kinds.EMPTY", "value.ValueLayout.scalar", "value.LayoutUse.scalar",
    "value.ValueLayout.empty", "value.SizeLimit", "value.LayoutUse.ATOM_BYTES",
    "number.LOGICAL_NUMBER_BYTES", "number.Number.public_domain", "value.Value.layout",
    "value.ValueKind", "value.ValueKind.Insts.CoreCmpPartialEqValueKind.eq",
    "value.Collection.layout", "value.Value.kind", "value.Kinds.union", "value.Kinds.of",
    "value.ValueLayout.push_sized", "limits.MAX_VALUE_BYTES",
    "limits.MAX_VALUE_ITEMS", "limits.MAX_VALUE_DEPTH", "limits.MAX_VALUE_STRING_BYTES",
    "value.LayoutUse.append", "value.ValueLayout.child_size",
    "value.ValueLayout.with_child_size", "value.ValueLayout.check_size",
    "value.ValueLayout.push_checked", "iteration.iteration_output.Size.check_child_layout",
    "iteration.iteration_output.Size.check_value",
)


SHARED_INPUT = (
    "value.Kinds", "value.LayoutUse", "value.ValueLayout", "value.Collection",
    "value.CollectionBacking", "value.Value", "value.ValueLayout.scalar",
    "value.LayoutUse.scalar", "value.SizeLimit", "value.LayoutUse.ATOM_BYTES",
    "number.LOGICAL_NUMBER_BYTES", "number.Number.public_domain", "number.NarrowFlags.public_domain",
    "number.Number", "number.Repr", "number.NarrowNumber", "number.NarrowFlags", "number.WideNumber",
    "alloc.rcs.arc.Arc.Insts.CoreOpsDerefDeref.deref",
    "value.Value.layout", "value.Collection.layout", "limits.MAX_VALUE_BYTES",
    "limits.MAX_VALUE_ITEMS", "limits.MAX_VALUE_DEPTH", "limits.MAX_VALUE_STRING_BYTES",
    "value.ValueLayout.check_size",
)


def link(source, input_model):
    roots = (
        "core.option.Option.or", "core.str.Str.len", "alloc.rcs.arc.Arc.new",
        "Tuple.Insts.CoreOpsFunctionFnOnceTupleShared0StrUsize",
        "Tuple.Insts.CoreOpsFunctionFnOnceTupleShared0StrUsize.call_once",
        "iteration.iteration_output.Size",
        "value.Collection.as_slice", "value.Collection.layout", "value.Collection.with_layout",
        "eval.collection_size_limit",
    )
    extracted = statements(source)
    for key in SHARED_INPUT:
        shared = decl(input_model, key)
        if extracted[key] != shared:
            raise ValueError("Different prepared-input collection declaration: " + key)
        extracted[key] = shared
    missing = set(roots + LAYOUT) - extracted.keys()
    if missing:
        raise ValueError("Missing collection and index declarations: " + ", ".join(sorted(missing)))
    blocks = []
    for key, body in extracted.items():
        if key in roots or key in LAYOUT:
            if key.startswith(("value.", "iteration.", "eval.", "number.", "limits.", "Tuple.")) and not body.startswith(
                    ("def ", "def\n", "structure ", "inductive ")):
                raise ValueError("Missing extracted product body: " + key)
            head, tail = body.split(key, 1)
            if key == "value.ValueKind":
                head = "@[discriminant isize]\n" + head
            if key == "iteration.iteration_output.Size.check_value":
                tail = re.sub(r"(?<![.\w])value\.(?:SizeLimit|Value\.(?:layout|kind))\b",
                              lambda match: "StackExtract." + match[0], tail)
            if key == "number.Number.public_domain":
                tail = re.sub(r"(?<![.\w])(?:number\.(?:Repr|NarrowFlags)\.\w+|"
                              r"alloc\.rcs\.arc\.Arc\.Insts\.CoreOpsDerefDeref\.deref)\b",
                              lambda match: "feelite." + match[0], tail)
            blocks.append(copied(source, key, head + key + qualify(tail)))
    return "\n\n".join(blocks) + "\n"


if __name__ == "__main__":
    source, output = map(Path, sys.argv[1:])
    here = regenerated_models(__file__)
    input_model = source_path(here, "PrepareInputProbe.lean")
    output.write_text(link(source.read_text(), input_model.read_text()))
