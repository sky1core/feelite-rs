# SPDX-License-Identifier: Apache-2.0
import json
from pathlib import Path
import re
import sys

from syntax_llbc import fresh_ids, function_items, name, nodes, reject, require, statements, variants


def restore_call(c, call, mir):
    match, = re.findall(
        r"^fn eval::builtin_list::evaluate::\{closure#0\}\(.*"
        r"fn\(\(\)\) -> std::result::Result<&'\?(\d+) \[value::Value\], eval::failure::EvaluationFailure> "
        r"upvar_tys=\(&'\?\d+ diagnostic::Span, &'\?\d+ str, &'\?(\d+) \[value::Value\]\)\}\) "
        r"-> std::result::Result<&'\?(\d+) \[value::Value\], eval::failure::EvaluationFailure> \{$",
        mir, re.M)
    output, captured, result = match
    edges = set(re.findall(r"^\| '\?(\d+): '\?(\d+) due to BoringNoLocation at All\(", mir, re.M))
    (parent, child), = re.findall(r"^\| where '\?(\d+): '\?(\d+)$", mir, re.M)
    before, after = mir.split("| Free Region Constraints\n")
    require(before and after.startswith(f"| where '?{parent}: '?{child}\n|\nfn "), "count read constraint")
    for a, b in ((parent, captured), (child, output), (child, result)):
        require((a, b) in edges and (b, a) in edges, "count read lifetimes")

    signature = call["signature"]
    env, unit = signature["inputs"]
    receiver, closure, access = env["Untagged"]["Ref"]
    identity = closure["Untagged"]["Adt"]
    record = c["type_decls"][identity["id"]]
    args = record["kind"]["Struct"]
    outer = signature["output"]["Untagged"]["Adt"]
    returned, _ = outer["generics"]["types"]
    require(len(args) == 3 and record["item_meta"]["name"][-1] == {"Builtin": ["Closure", 0]}
            and name(record) == "feelite::eval::builtin_list::evaluate"
            and name(c["type_decls"][outer["id"]]) == "core::result::Result"
            and signature["abi"] == "RustCall" and access == "Shared"
            and unit["Untagged"]["Adt"]["builtin"] == "Tuple"
            and not unit["Untagged"]["Adt"]["generics"]["types"], "count reader")

    def lifetime(ty):
        region, data, mode = ty["Untagged"]["Ref"]
        item, _ = data["Untagged"]["Slice"]
        require(mode == "Shared" and name(c["type_decls"][item["Untagged"]["Adt"]["id"]])
                == "feelite::value::Value", "borrowed values")
        return region

    source, target = lifetime(args[2]["ty"]), lifetime(returned)
    regions = identity["generics"]["regions"]
    require(regions == [{"Var": {"Free": i}} for i in range(8)] and receiver == {"Var": {"Free": 8}}
            and source == regions[7] and target == regions[4] and
            [b["skip_binder"] for b in call["generics"]["outlives"]] == [[r, receiver] for r in regions],
            "count reader inputs")
    call["generics"]["outlives"].append({"regions": [], "outlives": [], "skip_binder": [source, target]})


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


def prepare(c, mir):
    def function(path):
        f, = (f for f in c["fun_decls"] if f and name(f) == "feelite::" + path)
        return f

    restore_call(c, function("eval::builtin_list::evaluate::call"), mir)
    fs = c["fun_decls"]
    evaluate, = (f for f in fs if f and name(f) == "feelite::eval::builtin_list::evaluate"
                 and f["signature"]["inputs"])
    arms, = (s["kind"]["Switch"] for s in statements(evaluate) if "Switch" in s["kind"])
    target, enum, labels = variants(c, arms["data"], "feelite::syntax::names::ListBuiltin")
    slots = evaluate["body"]["Structured"]["locals"]["locals"]
    require(slots[2]["name"] == "operation" and target["kind"] == {"Local": 2}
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
    view = function("value::as_slice")
    read = function("eval::builtin_collection::require_list")
    wrapper = function("value::call_once")
    instance = c["trait_impls"][wrapper["src"]["TraitImpl"]["impl_ref"]["id"]]
    function_items(c, [(read, {view["def_id"]: 1})], fresh_ids(c), projection=view["def_id"],
                   scope=([read, wrapper], [instance]))


if __name__ == "__main__":
    raw = json.loads(Path(sys.argv[1]).read_bytes())
    require(not raw["has_errors"], "Charon errors")
    mir, = (Path(sys.argv[1]).parent / "mir").glob("feelite.eval-builtin_list-evaluate-{closure#0}.*.nll.*.mir")
    prepare(raw["translated"], mir.read_text())
    Path(sys.argv[2]).write_text(json.dumps(raw))
