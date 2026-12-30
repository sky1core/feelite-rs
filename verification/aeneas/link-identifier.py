# SPDX-License-Identifier: Apache-2.0
"""Make the external functions parameters of the extracted identifier check."""
from pathlib import Path
import re
import sys

from aeneas_declarations import declarations, statement


def link(text):
    raw = declarations(text)
    index = "core.ops.range.RangeFromUsize.Insts.CoreSliceIndexSliceIndexStrStr"
    external = {
        "U32.Insts.CoreConvertFromChar.from": "code",
        "core.char.methods.Char.len_utf8": "width",
        "core.num.U8.is_ascii": "ascii",
        "core.num.U8.is_ascii_alphabetic": "alpha",
        "core.num.U8.is_ascii_digit": "digit",
        "core.str.Str.len": "length",
        "core.str.Str.is_empty": "empty",
        "core.str.Str.as_bytes": "asBytes",
        "core.str.Str.is_ascii": "asciiText",
        "unicode_ident.is_xid_start": "xidStart",
        "unicode_ident.is_xid_continue": "xidContinue",
        "unicode_normalization.quick_check.is_nfc": "nfc",
        "Str.Insts.CoreOpsIndexIndex.index": "suffix",
    }
    for method in ["index", "index_mut", "get", "get_mut", "get_unchecked", "get_unchecked_mut"]:
        external[index + "." + method] = method
    fields = []
    names = {}
    for name, field in external.items():
        body = " ".join(statement(raw.pop(name)).split())
        prefix = f"axiom {name} "
        if not body.startswith(prefix):
            raise ValueError(f"Expected an external function: {name}")
        fields.append(f"  {field} " + body[len(prefix):].replace("Type _", "Type"))
        names[name] = "ops." + field
    expected = {"syntax.names." + name for name in [
        "ascii_name_char", "excluded_non_ascii", "non_ascii_name_char", "nfc",
        "name_prefix_len_loop.body", "name_prefix_len_loop", "name_prefix_len", "identifier",
    ]}
    if set(raw) != expected | {index}:
        raise ValueError("Unexpected identifier extraction")
    fields.append("  next : core.str.iter.Chars → Result (Option Char × core.str.iter.Chars)")
    names["core.str.iter.IteratorChars.next"] = "ops.next"
    blocks = ["import Aeneas", "open Aeneas Aeneas.Std Result ControlFlow",
              "noncomputable section", "namespace IdentifierCall",
              "structure Operations where\n" + "\n".join(fields)]
    for name, block in raw.items():
        source = statement(block)
        header, body = source.split(name, 1)
        if header.strip() != "def" or "sorry" in body:
            raise ValueError(f"Expected an extracted definition: {name}")
        pattern = r"(?<![\w.])(" + "|".join(map(re.escape, names)) + r")(?![\w.])"
        body, count = re.subn(pattern, lambda m: names[m[1]], body)
        if not count:
            raise ValueError(f"Expected a call with external dependencies in {name}")
        body = " (ops : Operations)" + body
        names[name] = f"({name} ops)"
        blocks.append(header + name + body)
    blocks.append("end IdentifierCall")
    return "\n\n".join(blocks) + "\n"


if __name__ == "__main__":
    source, output = map(Path, sys.argv[1:])
    output.write_text(link(source.read_text()))
