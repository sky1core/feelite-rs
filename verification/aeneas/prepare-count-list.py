# SPDX-License-Identifier: Apache-2.0
import json
from pathlib import Path
import sys

from syntax_llbc import declared, name, nodes, reject, require, statements, variants


def drop_uncalled(c, path, method):
    trait, = (t for t in c["trait_decls"] if t and name(t) == path)
    default, = (f for f in c["fun_decls"] if f and name(f) == path + "::" + method)
    slot = default["src"]["TraitDefault"]["item_id"]
    for f in c["fun_decls"]:
        for node in nodes(f["body"]) if f else ():
            require(node.get("Fun") != default["def_id"], "excluded iterator call")
            if isinstance(node.get("Trait"), list):
                ref, called = node["Trait"]
                require(called != slot or ref["Untagged"]["trait_decl_ref"]["id"] != trait["def_id"],
                        "excluded iterator call")
    entry = {"TraitMethod": [trait["def_id"], slot]}
    require(trait["methods"][slot]["kind"] == entry, "iterator method")
    for item in [trait] + [impl for impl in c["trait_impls"] if impl]:
        if slot < len(item["methods"]) and (item["methods"][slot] or {}).get("kind") == entry:
            item["methods"][slot] = None


def prepare(c):
    evaluate = declared(c, "fun_decls", "eval::builtin_list::evaluate")
    arms, = (s["kind"]["Switch"] for s in statements(evaluate) if "Switch" in s["kind"])
    target, enum, labels = variants(c, arms["data"], "feelite::syntax::names::ListBuiltin")
    pair, field = target["kind"]["Projection"]
    slots = evaluate["body"]["Structured"]["locals"]["locals"]
    pair_assign, = (s["kind"]["Assign"][1] for s in statements(evaluate)
                    if "Assign" in s["kind"] and s["kind"]["Assign"][0] == pair)
    operation, arguments = pair_assign["Aggregate"][1]
    sources = tuple(next(s["kind"]["Assign"][1]["Use"][0]["Copy"][0]["kind"]
                         for s in statements(evaluate) if "Assign" in s["kind"] and
                         s["kind"]["Assign"][0] == value["Move"])
                    for value in (operation, arguments))
    require(field == {"Field": [None, 0]} and sources == ({"Local": 2}, {"Local": 5})
            and slots[2]["name"] == "operation" and slots[5]["name"] == "args"
            and arms["data"]["fallback"] is None,
            "list builtin match")
    require(len(arms["data"]["branches"]) == len(labels), "list operation coverage")
    seen = set()
    which = []
    for value, index in arms["data"]["branches"]:
        tag, slot = value["Untagged"]["kind"]["Discriminant"]
        require(tag == enum and 0 <= slot < len(labels) and slot not in seen
                and 0 <= index < len(arms["branches"]), "list operation tag")
        seen.add(slot)
        if labels[slot] == "Count":
            which.append(index)
    count, = which
    require(sum(i == count for _, i in arms["data"]["branches"]) == 1, "separate count branch")
    for i, branch in enumerate(arms["branches"]):
        if i != count:
            reject(branch["statements"])
    drop_uncalled(c, "core::iter::traits::iterator::Iterator", "cloned")


if __name__ == "__main__":
    raw = json.loads(Path(sys.argv[1]).read_bytes())
    require(not raw["has_errors"], "Charon errors")
    prepare(raw["translated"])
    Path(sys.argv[2]).write_text(json.dumps(raw))
