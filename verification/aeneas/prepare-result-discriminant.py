# SPDX-License-Identifier: Apache-2.0
import json
from pathlib import Path
import sys

llbc = Path(sys.argv[1])
decls = json.loads(llbc.read_text())["translated"]["type_decls"]
name = [{"Ident": [part, 0]} for part in ("core", "result", "Result")]
[result] = [d for d in decls if d and d["item_meta"]["name"] == name]
variants = [(v["name"], v["discriminant"]) for v in result["kind"]["Enum"]]
if variants != [("Ok", {"Signed": ["Isize", "0"]}), ("Err", {"Signed": ["Isize", "1"]})]:
    raise ValueError("Unexpected Result discriminants")
if llbc.stem == "NumberDomainProbe":
    source = llbc.with_suffix(".lean").read_text()
    header = "\nnamespace feelite\n"
    if source.count(header) != 1 or source.count("def core.result.Result.is_err\n") != 1:
        raise ValueError("Unexpected Result extraction")
    instance = """
instance resultDiscriminant {T E : Type} : Discriminant (core.result.Result T E) Std.Isize where
  read_discriminant
    | .Ok _ => 0#isize
    | .Err _ => 1#isize
"""
    llbc.with_name("NumberWithTags.lean").write_text(source.replace(header, instance + header))
