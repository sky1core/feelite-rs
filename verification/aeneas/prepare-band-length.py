# SPDX-License-Identifier: Apache-2.0
"""Represent slice-pattern lengths as calls to the same slice's len."""
from collections import Counter
from copy import deepcopy
import itertools
import json
import sys
from pathlib import Path

from syntax_llbc import boolean_list_length, clone, name, number_items


def walk(value):
    if isinstance(value, dict):
        yield value
        for item in value.values():
            yield from walk(item)
    elif isinstance(value, list):
        for item in value:
            yield from walk(item)


def path(name):
    return [{"Ident": [p, 0]} for p in name.split("::")]


def length_id(functions):
    def length(f):
        name = f["item_meta"]["name"]
        if len(name) != 4 or name[:2] != path("core::slice") or name[-1:] != path("len"):
            return False
        impl = name[2]["Impl"]["Ty"]
        item = {"Untagged": {"TypeVar": {"Bound": [0, 0]}}}
        return impl["skip_binder"] == {"Untagged": {"Slice": [item, None]}}

    index, = (i for i, f in enumerate(functions) if f and length(f))
    return index



def import_slice_length(crate, source):
    origin = json.loads(source.read_bytes())["translated"]
    old = length_id(origin["fun_decls"])
    length = deepcopy(origin["fun_decls"][old])
    if length["body"] != "Opaque" or length["item_meta"]["lang_item"] != "SliceLen":
        raise ValueError("Expected the extracted standard slice length declaration")
    span = length["item_meta"]["span"]["Untagged"]["data"]
    file = origin["files"][span["file_id"]]
    if file not in crate["files"]:
        crate["files"].append(file)
    span["file_id"] = crate["files"].index(file)
    index = len(crate["fun_decls"])
    length["def_id"] = index
    crate["fun_decls"].append(length)
    for table in ("item_names", "short_names"):
        crate[table].extend(dict(item, key={"Fun": index}) for item in origin[table]
                            if item["key"] == {"Fun": old})
    crate["ordered_decls"].insert(0, {"Fun": {"NonRec": index}})
    return index


def metadata(body):
    for node in walk(body):
        seq = node.get("statements", [])
        for i, statement in enumerate(seq):
            kind = statement["kind"]
            if "Assign" not in kind:
                continue
            dest, expression = kind["Assign"]
            if "Use" not in expression:
                continue
            operand, tag = expression["Use"]
            if "Copy" not in operand or tag != "No":
                continue
            source, _ = operand["Copy"]
            projection = source["kind"].get("Projection")
            if projection and projection[1] == "PtrMetadata":
                yield seq, i, dest, source


def prepare(functions, name, length, ids):
    target = path("feelite::eval::builtin_aggregate::" + name)
    function, = (f for f in functions if f and f["item_meta"]["name"] == target)
    body = function["body"]["Structured"]
    locals_ = body["locals"]["locals"]
    (seq, i, dest, source), = metadata(body)
    pointer = source["kind"]["Projection"][0]
    if name == "expanded_sum":
        patterns(body, [(seq, i, dest, source)], length, ids)
    else:
        if pointer["kind"] != {"Local": 1}:
            raise ValueError("Expected the slice argument of separated_sum_cannot_fit")
        replace_length(locals_, seq, i, pointer, dest, source, length, ids)


def patterns(body, lengths, length, ids, field=1, variant=None):
    copies = Counter()
    for seq, i, dest, source in lengths:
        if not i:
            raise ValueError("Missing raw slice pointer")
        tmp, raw = seq[i - 1]["kind"]["Assign"]
        if source["kind"]["Projection"][0] != tmp:
            raise ValueError("Expected metadata of the preceding slice borrow")
        copies[tmp["kind"]["Local"]] += 2
        base, deref = raw["RawPtr"]["place"]["kind"]["Projection"]
        if deref != "Deref" or base["kind"]["Projection"][1] != {"Field": [variant, field]}:
            raise ValueError("Expected the slice of the matched pair")
    for node in walk(body):
        kind = node.get("kind")
        if isinstance(kind, dict) and kind.get("Local") in copies:
            copies[kind["Local"]] -= 1
    if any(copies.values()):
        raise ValueError("The raw pointer also has another use")
    for seq, i, dest, source in reversed(lengths):
        raw = seq[i - 1]["kind"]["Assign"][1]
        base, _ = raw["RawPtr"]["place"]["kind"]["Projection"]
        replace_length(body["locals"]["locals"], seq, i, base, dest, source, length, ids, raw)


def replace_length(locals_, seq, i, base, dest, source, length, ids, raw=None):
    stmt = seq[i]
    region, slice_ty, access = base["ty"]["Untagged"]["Ref"]
    item, size = slice_ty["Untagged"]["Slice"]
    usize = {"Untagged": {"Scalar": {"Integer": {"Unsigned": "Usize"}}}}
    if access != "Shared" or size is not None or source["ty"] != usize or dest["ty"] != usize:
        raise ValueError("Expected the usize length of a shared slice")
    read = {"kind": {"Projection": [base, "PtrMetadata"]}, "ty": usize}
    ref = {"place": {"kind": {"Projection": [base, "Deref"]}, "ty": slice_ty},
           "kind": "Shared", "ptr_metadata": {"Read": read}}
    if raw is not None:
        if raw != {"RawPtr": ref}:
            raise ValueError("Raw pointer and metadata do not borrow the same slice")
        seq[i - 1]["kind"] = "Nop"
    index = len(locals_)
    locals_.append(dict(locals_[1], index=index, name=None, ty=base["ty"], mutable=True,
                        span=stmt["span"], borrowck_constraints=[], drop_flag_for=None))
    local = {"kind": {"Local": index}, "ty": base["ty"]}
    generics = {"regions": [region], "types": [item], "const_generics": [], "trait_refs": []}
    func = {"Regular": {"kind": {"Fun": length}, "generics": generics}}
    call = {"func": func, "args": [{"Move": local}], "safety": "Inherit"}
    resume = dict(stmt, id=next(ids), kind="UnwindResume")
    unwind = {"span": stmt["span"], "id": next(ids), "statements": [resume]}
    kinds = [{"StorageLive": index}, {"Assign": [local, {"Ref": ref}]},
             {"Call": {"call": call, "dest": dest, "on_unwind": unwind}}, {"StorageDead": index}]
    seq[i:i + 1] = [dict(stmt, kind=k, id=next(ids)) for k in kinds]


def width(functions, length, ids):
    target = path("feelite::syntax::token::numeric_width")
    function, = (f for f in functions if f and f["item_meta"]["name"] == target)
    body = function["body"]["Structured"]
    locals_ = body["locals"]["locals"]
    (seq, i, dest, source), = metadata(body)
    base = source["kind"]["Projection"][0]
    byte = {"Untagged": {"Scalar": {"Integer": {"Unsigned": "U8"}}}}
    if base["ty"]["Untagged"]["Ref"][1] != {"Untagged": {"Slice": [byte, None]}}:
        raise ValueError("Expected the slice of remaining bytes")

    def constant(n):
        literal = {"Integer": {"Unsigned": ["Usize", str(n)]}}
        return {"Const": {"Untagged": {"kind": literal, "ty": source["ty"]}}}

    uses = []
    for node in walk(body):
        branch = node.get("statements", [])
        for k, stmt in enumerate(branch):
            if "Assign" in stmt["kind"]:
                place, expr = stmt["kind"]["Assign"]
                if expr == {"BinaryOp": [{"Sub": "UB"}, {"Read": source}, constant(0)]}:
                    uses.append((branch, k, place))
    (branch, k, length_of_tail), (last, j, end) = uses
    if branch is not last or j <= k + 2:
        raise ValueError("Expected both suffix bounds in the same match arm")
    lhs, copy = seq[i + 1]["kind"]["Assign"]
    rhs, two = seq[i + 2]["kind"]["Assign"]
    ok, test = seq[i + 3]["kind"]["Assign"]
    guard = seq[i + 4]["kind"]["Switch"]
    boolean = {"Untagged": {"Scalar": "Bool"}}
    false = {"Untagged": {"kind": {"Bool": False}, "ty": boolean}}
    if (copy != {"Use": [{"Move": dest}, "Yes"]} or two != {"Use": [constant(2), "Yes"]} or
            test != {"BinaryOp": ["Ge", {"Move": lhs}, {"Move": rhs}]} or ok["ty"] != boolean or
            guard["data"] != {"scrutinee": {"Value": {"Move": ok}}, "branches": [[false, 1]],
                              "fallback": 0}):
        raise ValueError("Expected remaining length >= 2 before testing the decimal point")
    matched, short = guard["branches"]
    point = matched["statements"][-1]["kind"]["Switch"]
    dot = {"Untagged": {"kind": {"Integer": {"Unsigned": ["U8", "46"]}}, "ty": byte}}
    yes, no = point["branches"]
    if (short["statements"] or no["statements"] or point["data"]["branches"] != [[dot, 0]] or
            point["data"]["fallback"] != 1 or branch is not yes["statements"]):
        raise ValueError("Expected the fraction tail only below the guarded decimal point")
    live, load, slot_live, read, _ = matched["statements"]
    suffix, borrow = load["kind"]["Assign"]
    indexed = read["kind"]["Call"]
    call = indexed["call"]
    pointer = indexed["dest"]
    entry = call["func"]["Regular"]
    method = functions[entry["kind"]["Fun"]]
    head = method["item_meta"]["name"]
    params = method["src"]["TraitImpl"]["trait_ref"]["generics"]["types"]
    item = {"Untagged": {"TypeVar": {"Free": 0}}}
    access = {"kind": {"Projection": [base, "Deref"]}, "ty": base["ty"]["Untagged"]["Ref"][1]}
    if (live["kind"] != {"StorageLive": suffix["kind"]["Local"]} or
            borrow != {"Ref": {"place": access, "kind": "Shared", "ptr_metadata": {"Read": source}}} or
            len(head) != 5 or head[:3] != path("core::slice::index") or head[4:] != path("index") or
            params != [source["ty"], {"Untagged": {"Slice": [item, None]}}, item] or
            entry["generics"]["types"] != [byte] or call["args"] != [constant(0), {"Move": suffix}] or
            slot_live["kind"] != {"StorageLive": pointer["kind"]["Local"]} or
            pointer["ty"]["Untagged"]["Ref"][1:] != [byte, "Shared"] or
            point["data"]["scrutinee"]["Value"]["Copy"][0] !=
            {"kind": {"Projection": [pointer, "Deref"]}, "ty": byte}):
        raise ValueError("Expected the first byte of the remaining slice as the decimal point test")
    slot = base["kind"]["Local"]
    for part in (matched["statements"][:-1], branch[:j]):
        for step in part:
            for obj in walk(step):
                if (obj.get("dest") == base or obj.get("Assign", [None])[0] == base or
                        obj.get("StorageDead") == slot or obj.get("StorageLive") == slot):
                    raise ValueError("The checked suffix changed before use")
    size, minus = branch[k + 2]["kind"]["Assign"]
    if branch[k + 1]["kind"] != {"StorageLive": size["kind"]["Local"]}:
        raise ValueError("Expected the fraction tail length variable")
    if minus != {"BinaryOp": [{"Sub": "UB"}, {"Read": length_of_tail}, constant(2)]}:
        raise ValueError("Expected the two-byte prefix before the fraction tail")
    minus["BinaryOp"][0] = {"Sub": "Panic"}
    replace_length(locals_, branch, j, base, end, source, length, ids)
    replace_length(locals_, branch, k, base, length_of_tail, source, length, ids)
    replace_length(locals_, seq, i, base, dest, source, length, ids)


def slot_tails(body, length, ids):
    def constant(n):
        literal = {"Integer": {"Unsigned": ["Usize", str(n)]}}
        return {"Const": {"Untagged": {"kind": literal, "ty": source["ty"]}}}

    rows = []
    for block in walk(body):
        seq = block.get("statements", [])
        uses = [(i, *s["kind"]["Assign"]) for i, s in enumerate(seq)
                if "Assign" in s["kind"] and
                s["kind"]["Assign"][1].get("BinaryOp", [None])[0] == {"Sub": "UB"}]
        if uses:
            rows.append((seq, uses))
    if len(rows) != 10:
        raise ValueError("Unexpected integer-slot suffixes")
    for seq, uses in rows:
        (i, size, full), (j, tail, minus), (k, end, bound) = uses
        source = full["BinaryOp"][1]["Read"]
        base, metadata = source["kind"]["Projection"]
        if (metadata != "PtrMetadata" or base["kind"]["Projection"][1] != {"Field": [None, 1]} or
                full != {"BinaryOp": [{"Sub": "UB"}, {"Read": source}, constant(0)]} or bound != full or
                j != i + 2 or k != i + 6 or minus != {"BinaryOp": [{"Sub": "UB"}, {"Read": size}, constant(2)]}):
            raise ValueError("Expected the length of the slice after two integer-slot arguments")
        borrow, reference = seq[j + 2]["kind"]["Assign"]
        index, interval = seq[k + 2]["kind"]["Assign"]
        access = seq[k + 4]["kind"]["Call"]
        rest = seq[k + 5]["kind"]["Assign"][1]["Ref"]
        item = base["ty"]["Untagged"]["Ref"][1]
        if (reference != {"Ref": {"place": {"kind": {"Projection": [base, "Deref"]}, "ty": item},
                                 "kind": "Shared", "ptr_metadata": {"Read": source}}} or
                interval["Aggregate"][1] != [constant(2), {"Read": end}] or
                access["call"]["args"] != [{"Move": index}, {"Move": borrow}] or
                rest != {"place": {"kind": {"Projection": [access["dest"], "Deref"]}, "ty": item},
                         "kind": "Shared", "ptr_metadata": {"Read": tail}}):
            raise ValueError("Expected the shared suffix of the integer-slot arguments")
        minus["BinaryOp"][0] = {"Sub": "Panic"}
        replace_length(body["locals"]["locals"], seq, k, base, end, source, length, ids)
        replace_length(body["locals"]["locals"], seq, i, base, size, source, length, ids)


def builtin_caller(crate, functions, length, ids, aggregate, count=False):
    types = crate["translated"]["type_decls"]
    wanted = {"Builtin": {"Regular"}, "RegularBuiltin": {"Aggregate"} if aggregate else {"Scalar", "Transcendental"}}
    if count:
        wanted.update(RegularBuiltin={"Collection"}, CollectionBuiltin={"List"}, ListBuiltin={"Count"})
    if aggregate:
        wanted.update(Aggregate={"Numeric", "Extremum"}, NumericAggregate={"Sum", "Mean", "Median", "Product", "Stddev", "Mode"})
    keep = {}
    for kind, labels in wanted.items():
        ty, = (ty for ty in types if ty and ty["item_meta"]["name"] == path("feelite::syntax::names::" + kind))
        keep[ty["def_id"]] = labels

    if aggregate:
        bound, = (t for t in types if t and
                  t["item_meta"]["name"] == path("feelite::eval::builtin_aggregate::BoundAggregate"))
        keep[bound["def_id"]] = {"Numeric", "NumberExtremum", "StringExtremum", "EmptyExtremum"}

    def select(switch):
        data = switch["data"]
        term = data["scrutinee"].get("Discriminant")
        if not term:
            return
        key = term["ty"]["Untagged"]["Adt"]["id"]
        if key not in keep:
            return
        cases = types[key]["kind"]["Enum"]
        labels = {case["name"] for case in cases}
        if len(labels) != len(cases) or not keep[key] <= labels:
            raise ValueError("Unexpected scalar discriminants")
        targets = [set() for _ in switch["branches"]]
        for test, dest in data["branches"]:
            ty, tag = test["Untagged"]["kind"]["Discriminant"]
            if ty["id"] != key or not 0 <= tag < len(cases) or cases[tag]["id"] != tag or not 0 <= dest < len(targets):
                raise ValueError("Unexpected scalar branch")
            label = cases[tag]["name"]
            labels.remove(label)
            targets[dest].add(label)
        if labels:
            dest = data["fallback"]
            if dest is None or not 0 <= dest < len(targets):
                raise ValueError("Missing scalar case")
            targets[dest].update(labels)
        for branch, labels in zip(switch["branches"], targets, strict=True):
            if not labels:
                raise ValueError("Unmatched scalar case")
            if keep[key].isdisjoint(labels):
                block = branch["statements"]
                rejected = dict(block[0], kind="UndefinedBehavior") if block else {
                    "span": branch["span"], "id": next(ids), "kind": "UndefinedBehavior", "comments_before": [],
                }
                block[:] = [rejected]

    def function(key):
        item, = (f for f in functions if f and
                 [p for p in f["item_meta"]["name"] if "Ident" in p] == path("feelite::eval::" + key))
        return item

    bind = function("builtin_binding::bind")
    ty = bind["src"]["InherentImpl"]["self_ty"]["Untagged"]["Adt"]["id"]
    if types[ty]["item_meta"]["name"] != path("feelite::eval::builtin_binding::IntegerSlots"):
        raise ValueError("Unexpected integer-slot receiver")
    selected = [bind, function("builtin_binding::validate_call"), function("eval_builtin_values")]
    if aggregate:
        boolean_list_length(crate["translated"], selected[-1], ids)

        def function_body(key):
            entry, = (f for f in functions if f and
                      f["item_meta"]["name"] == path("feelite::eval::" + key))
            return entry
        evaluate = function_body("builtin_aggregate::evaluate")
        selected.extend([function_body("builtin_aggregate::inputs"), evaluate])
    for f in selected:
        if f is bind and not aggregate:
            continue
        for node in walk(f["body"]["Structured"]):
            if "Switch" in node:
                select(node["Switch"])
    if count:
        if bind["body"] != "Opaque":
            raise ValueError("Expected separately extracted integer binding")
        return
    body = bind["body"]["Structured"]
    lengths = list(metadata(body))
    if bool(lengths) == aggregate:
        raise ValueError("Unexpected integer-slot slice lengths")
    if not aggregate:
        patterns(body, lengths, length, ids)
        slot_tails(body, length, ids)

    seq = body["body"]["statements"]
    i, _ = [i for i, s in enumerate(seq) if "Switch" in s["kind"]]
    suffix = seq[i + 1:]
    test = types[seq[i]["kind"]["Switch"]["data"]["scrutinee"]["Discriminant"]["ty"]["Untagged"]["Adt"]["id"]]
    if (suffix[-1]["kind"] != "Return" or
            test["item_meta"]["name"] != path("feelite::syntax::names::RegularBuiltin")):
        raise ValueError("Unexpected integer-slot continuation")

    distribute(seq, i, 1 if aggregate else 43, ids, borrowck=not aggregate)
    if aggregate:
        aggregate_items(crate, functions, function_body("builtin_binding::call_items"),
                        function_body("builtin_binding::unwrapped_kinds"), length, ids)
        number_items(crate["translated"], evaluate, ids, maps=6,
                     references=function_body("builtin_aggregate::number_references"))


def distribute(seq, i, leaves, ids, borrowck=False):
    suffix = seq[i + 1:]

    def finish(block):
        if not block or any("Switch" in s["kind"] or "Loop" in s["kind"] or
                            s["kind"] in ("Return", "UndefinedBehavior") for s in block[:-1]):
            raise ValueError("Unexpected continuation path")
        last = block[-1]["kind"]
        if last == "UndefinedBehavior":
            return 0
        if "Switch" in last:
            return sum(finish(b["statements"]) for b in last["Switch"]["branches"])
        if not all("Assign" in s["kind"] or "Call" in s["kind"] or "StorageLive" in s["kind"]
                   or "StorageDead" in s["kind"] or (borrowck and "Borrowck" in s["kind"]) for s in block):
            raise ValueError("Unexpected selection before continuation")
        block.extend(clone(suffix, ids))
        return 1

    if finish(seq[:i + 1]) != leaves:
        raise ValueError("Unexpected number of continuation paths")
    del seq[i + 1:]


def aggregate_items(crate, functions, items, unwrapped, length, ids):
    body = items["body"]["Structured"]
    patterns(body, list(metadata(body)), length, ids, field=0)
    restore_variant(crate, functions, body, "List", "args")
    body = unwrapped["body"]["Structured"]
    loop, = (node["Loop"]["statements"] for node in walk(body) if "Loop" in node)
    step = loop[8:]
    distribute(step, 8, 3, ids, borrowck=True)
    loop[8:] = step
    first, inner, each = metadata(body)
    for (seq, i, dest, source), check in ((first, lambda p: p == {"Local": 1}), (inner, lambda p: "Local" in p)):
        pointer = source["kind"]["Projection"][0]
        if not check(pointer["kind"]):
            raise ValueError("Unexpected slice of unwrapped arguments")
        replace_length(body["locals"]["locals"], seq, i, pointer, dest, source, length, ids)
    patterns(body, [each], length, ids, field=0, variant=1)
    restore_variant(crate, functions, body, "List", "values")


def scalar(crate, functions, length, ids):
    target = path("feelite::eval::builtin_scalar::evaluate")
    function, = (f for f in functions if f and f["item_meta"]["name"] == target)
    body = function["body"]["Structured"]
    lengths = list(metadata(body))
    if not lengths:
        raise ValueError("Missing scalar argument patterns")
    patterns(body, lengths, length, ids)
    restore_variant(crate, functions, body, "Number", "scalar")


def restore_variant(crate, functions, body, variant, source):
    types = crate["translated"]["type_decls"]
    value_id, = (i for i, t in enumerate(types) if t and
                 t["item_meta"]["name"] == path("feelite::value::Value"))
    tag, = (i for i, v in enumerate(types[value_id]["kind"]["Enum"]) if v["name"] == variant)
    writes = Counter()
    starts = Counter()
    consumed = set()
    for node in walk(body):
        if "Move" in node:
            place = node["Move"]
            while "Projection" in place["kind"]:
                place = place["kind"]["Projection"][0]
            consumed.add(place["kind"]["Local"])
        kind = node.get("kind")
        if isinstance(kind, dict):
            if "Assign" in kind:
                dest, expr = kind["Assign"]
                writes[dest["kind"]["Local"]] += 1
                if "Ref" in expr and expr["Ref"]["kind"] not in ("Shared", "Shallow"):
                    place = expr["Ref"]["place"]
                    while "Projection" in place["kind"]:
                        place = place["kind"]["Projection"][0]
                    consumed.add(place["kind"]["Local"])
            if "Call" in kind:
                writes[kind["Call"]["dest"]["kind"]["Local"]] += 1
            if "Drop" in kind:
                consumed.add(kind["Drop"]["place"]["kind"]["Local"])
            if "StorageLive" in kind:
                starts[kind["StorageLive"]] += 1

    def local(place):
        index = place["kind"]["Local"]
        if writes[index] != 1 or starts[index] != 1:
            raise ValueError("Pattern local reused")
        return index

    def access(seq, i):
        op = seq[i]["kind"]["Call"]
        call = op["call"]
        fun = call["func"].get("Regular", {})
        target = fun.get("kind", {}).get("Fun")
        if target is None:
            return None
        method = functions[target]
        name = method["item_meta"]["name"]
        if name[:3] != path("core::slice::index") or name[-1:] != path("index"):
            return None
        place = op["dest"]
        _, value, access_kind = place["ty"]["Untagged"]["Ref"]
        usize = {"Untagged": {"Scalar": {"Integer": {"Unsigned": "Usize"}}}}
        item = {"Untagged": {"TypeVar": {"Free": 0}}}
        params = method["src"]["TraitImpl"]["trait_ref"]["generics"]["types"]
        offset, moved = call["args"]
        index = offset["Const"]["Untagged"]
        pos = index["kind"]["Integer"]["Unsigned"]
        if (value["Untagged"]["Adt"]["id"] != value_id or access_kind != "Shared" or
                len(name) != 5 or params != [usize, {"Untagged": {"Slice": [item, None]}}, item] or
                fun["generics"] != {"regions": ["Erased"], "types": [value], "const_generics": [],
                                    "trait_refs": []} or index["ty"] != usize or pos[0] != "Usize" or i < 3):
            raise ValueError("Expected a constant usize index into a slice of Value")
        tmp, start = seq[i - 2]["kind"]["Assign"]
        ref = start["Ref"]
        base, deref = ref["place"]["kind"]["Projection"]
        metadata, md = ref["ptr_metadata"]["Read"]["kind"]["Projection"]
        if source == "values":
            if "Local" not in base["kind"]:
                return None
            root, field = base, None
        else:
            root, field = base["kind"]["Projection"]
        expected_field = {"values": None, "args": {"Field": [None, 0]}, "scalar": {"Field": [None, 1]}, "count": {"Field": [None, 1]}}[source]
        if (ref["kind"] != "Shared" or deref != "Deref" or md != "PtrMetadata" or metadata != base or
                field != expected_field or moved != {"Move": tmp} or
                base["ty"]["Untagged"]["Ref"][1:] != [{"Untagged": {"Slice": [value, None]}}, "Shared"] or
                seq[i - 3]["kind"] != {"StorageLive": local(tmp)} or
                seq[i - 1]["kind"] != {"StorageLive": local(place)}):
            raise ValueError("Expected a shared index of the matched argument slice")
        idx = root["kind"]["Local"]
        if source in ("scalar", "count") or (source == "values" and idx != 1):
            local(root)
        elif idx != (1 if source == "values" else 3) or writes[idx] or starts[idx]:
            raise ValueError("Unexpected aggregate input")
        if idx in consumed or local(place) in consumed:
            raise ValueError("Moved, dropped or mutably borrowed pattern input")
        return idx, target, pos[1]

    def visit(block, known, checked):
        seq = block["statements"]
        known = known.copy()
        checked = checked.copy()
        count = 0
        for i, statement in enumerate(seq):
            q = statement["kind"]
            if not isinstance(q, dict):
                continue
            if "Switch" in q:
                switch = q["Switch"]
                data = switch["data"]
                test = data["scrutinee"].get("Discriminant")
                updated = {}
                if test and test["ty"]["Untagged"].get("Adt", {}).get("id") == value_id:
                    obj, deref = test["kind"]["Projection"]
                    expected = {"Discriminant": [test["ty"]["Untagged"]["Adt"], tag]}
                    arms = [at for label, at in data["branches"] if label["Untagged"]["kind"] == expected]
                    if source == "scalar" and (len(data["branches"]) != 1 or not arms):
                        raise ValueError("Expected the Number branch")
                    if arms:
                        at, = arms
                        if deref != "Deref" or at == data["fallback"] or sum(n == at for _, n in data["branches"]) != 1:
                            raise ValueError("Expected a unique value variant")
                        updated[at] = {known[local(obj)]: obj}
                for n, child in enumerate(switch["branches"]):
                    count += visit(child, known, checked | updated.get(n, {}))
                if source == "scalar" and updated:
                    (matched, fields), = updated.items()
                    branches = switch["branches"]
                    if (not branches[matched]["statements"] and
                            all(child["statements"] and
                                "Panic" in child["statements"][-1]["kind"]
                                for n, child in enumerate(branches) if n != matched)):
                        checked.update(fields)
            elif "Call" in q:
                token = access(seq, i)
                if token is not None:
                    known[local(q["Call"]["dest"])] = token
            elif "Assign" in q:
                _, arg = q["Assign"]
                ref = arg.get("Ref", {})
                place = ref.get("place", {})
                proj = place.get("kind", {}).get("Projection")
                if (proj and proj[1] == {"Field": [tag, 0]} and
                        proj[0]["ty"]["Untagged"].get("Adt", {}).get("id") == value_id):
                    elem, deref = proj[0]["kind"]["Projection"]
                    first = checked[known[local(elem)]]
                    if deref != "Deref" or first["ty"] != elem["ty"] or first == elem:
                        raise ValueError("Expected the same shared payload on a repeated read")
                    proj[0]["kind"]["Projection"][0] = first
                    count += 1
            elif "StorageDead" in q:
                old = q["StorageDead"]
                known.pop(old, None)
                checked = {k: v for k, v in checked.items() if local(v) != old and k[0] != old}
        return count

    if not visit(body["body"], {}, {}):
        raise ValueError("Missing repeated pattern arguments")


source, dest, *dependencies = map(Path, sys.argv[1:])
crate = json.loads(source.read_bytes())
functions = crate["translated"]["fun_decls"]
ids = itertools.count(1 + max(n["id"] for n in walk(functions) if "span" in n and "id" in n
                              and isinstance(n["id"], int)))
if source.name == "WidthProbe.llbc":
    length_source, = dependencies
    length = import_slice_length(crate["translated"], length_source)
else:
    length = None if source.name == "CountCaller.llbc" else length_id(functions)
if source.name == "StringProbe.llbc":
    for entry, slot in (("finish_conversion", 3), ("conversion::render_string", 1)):
        target = path("feelite::eval::" + entry)
        function, = (f for f in functions if f and f["item_meta"]["name"] == target)
        body = function["body"]["Structured"]
        (seq, i, dest_, src), = metadata(body)
        base = src["kind"]["Projection"][0]
        if base["kind"] != {"Local": slot}:
            raise ValueError("Expected conversion argument slice")
        replace_length(body["locals"]["locals"], seq, i, base, dest_, src, length, ids)
elif source.name == "WidthProbe.llbc":
    width(functions, length, ids)
elif source.name in ("ScalarCaller.llbc", "AggregateCaller.llbc", "CountCaller.llbc"):
    builtin_caller(crate, functions, length, ids, source.name == "AggregateCaller.llbc", source.name == "CountCaller.llbc")
elif source.name == "CountList.llbc":
    function, = (f for f in functions if f and
                 f["item_meta"]["name"] == path("feelite::eval::builtin_list::evaluate"))
    body = function["body"]["Structured"]
    lengths = list(metadata(body))
    if len(lengths) != 1:
        raise ValueError("Expected the singleton count pattern")
    patterns(body, lengths, length, ids)
    restore_variant(crate, functions, body, "List", "count")
elif source.name == "ScalarProbe.llbc":
    scalar(crate, functions, length, ids)
else:
    for name in ("expanded_sum", "separated_sum_cannot_fit"):
        prepare(functions, name, length, ids)
dest.write_text(json.dumps(crate))
