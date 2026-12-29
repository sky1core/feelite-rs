# SPDX-License-Identifier: Apache-2.0
from copy import deepcopy
from pathlib import Path
import json
import sys


def require(test, what):
    if not test:
        raise ValueError(f"Unexpected {what}")


def name(item):
    parts = item["item_meta"]["name"]
    return "::".join(p["Ident"][0] for p in parts if "Ident" in p)


def nodes(t):
    if isinstance(t, list):
        for v in t:
            yield from nodes(v)
    if isinstance(t, dict):
        yield t
        for v in t.values():
            yield from nodes(v)


def calls(fn):
    for stmt in nodes(fn["body"]["Structured"]["body"]):
        op = stmt.get("Call")
        if isinstance(op, dict) and "call" in op:
            yield op["call"]


def method_ids(crate, call):
    for ref in nodes(call["func"]):
        if "TraitImpl" in ref:
            impl = crate["trait_impls"][ref["TraitImpl"]["id"]]
            for m in impl["methods"]:
                yield m["skip_binder"]["id"]


def abstract_host_error(crate, *, linear=False):
    types = crate["type_decls"]
    runtime, = (t["def_id"] for t in types if t and name(t) == "feelite::outcome::RuntimeFailure")
    variants = types[runtime]["kind"]["Enum"]
    host, = (v for v in variants if v["name"] == "HostError")
    error, = host["fields"]
    box = error["ty"]["Untagged"]["Adt"]
    inner, = box["generics"]["types"]
    require(name(types[box["id"]]) == "alloc::boxed::Box" and "DynTrait" in inner["Untagged"],
            "dynamic host error payload")
    payload = deepcopy(types[runtime])
    payload.update(def_id=len(types), kind="Opaque", layout=[], monomorphic_layouts=[])
    payload["item_meta"]["name"][-1] = {"Ident": ["HostErrorPayload", 0]}
    types.append(payload)
    if linear:
        def from_runtime(f):
            return (f and name(f) == "feelite::eval::failure::from"
                    and f["signature"]["inputs"][0]["Untagged"].get("Adt", {}).get("id") == runtime)
        conversion, = filter(from_runtime, crate["fun_decls"])
        error["ty"] = deepcopy(conversion["signature"]["inputs"][0])
    else:
        conversion, = (f for f in crate["fun_decls"] if f and name(f) == "feelite::outcome::from")
        error["ty"] = deepcopy(conversion["signature"]["output"])
    require(error["ty"]["Untagged"]["Adt"]["id"] == runtime, "runtime conversion result")
    error["ty"]["Untagged"]["Adt"]["id"] = payload["def_id"]
    order = crate["ordered_decls"]
    order.insert(order.index({"Type": {"NonRec": runtime}}), {"Type": {"NonRec": payload["def_id"]}})
    return payload


def prepare(crate):
    functions = [f for f in crate["fun_decls"] if f]
    types = crate["type_decls"]

    def function(path):
        f, = (f for f in functions if name(f) == "feelite::" + path
              and "Ident" in f["item_meta"]["name"][-1])
        return f

    def decl(path):
        ty, = (t for t in types if t and name(t) == "feelite::" + path)
        return ty["def_id"]

    def conversion(path, source, target):
        f, = (f for f in functions if name(f) == "feelite::" + path + "::from"
              and len(f["signature"]["inputs"]) == 1
              and f["signature"]["inputs"][0]["Untagged"]["Adt"]["id"] == source)
        require(f["signature"]["output"]["Untagged"]["Adt"]["id"] == target, "conversion target")
        return f["def_id"]

    def target(call):
        return name(crate["fun_decls"][call["func"]["Regular"]["kind"]["Fun"]])

    diagnostic = decl("diagnostic::Diagnostic")
    failure = decl("eval::failure::EvaluationFailure")
    runtime = decl("outcome::RuntimeFailure")
    binding = decl("environment::BindingError")
    into_runtime = conversion("outcome", diagnostic, runtime)
    from_runtime = conversion("eval::failure", runtime, failure)
    from_diagnostic = conversion("eval::failure", diagnostic, failure)

    issue = function("eval::state::spend_data")
    def check_instances(fn, path, source, dest, impl):
        seen = False
        for call in calls(fn):
            regular = call["func"].get("Regular")
            if not regular or "Fun" not in regular["kind"] or target(call) != path:
                continue
            args = regular["generics"]["types"]
            if [ty["Untagged"]["Adt"]["id"] for ty in args[-2:]] == [source, dest]:
                require(list(method_ids(crate, call)) == [impl], path + " conversion instance")
                seen = True
        require(seen, path + " conversion call")

    binary = function("eval::operate_binary")
    residual = "core::result::from_residual"
    check_instances(issue, residual, diagnostic, runtime, into_runtime)
    check_instances(binary, residual, runtime, failure, from_runtime)
    check_instances(binary, "core::convert::into", diagnostic, failure, from_diagnostic)

    payload = abstract_host_error(crate)

    selected = {"Type": {failure, runtime, diagnostic, binding},
                "Fun": {from_diagnostic, from_runtime, into_runtime}}
    order = [item for item in crate["ordered_decls"]
             for kind in item if kind in selected and item[kind].get("NonRec") in selected[kind]]
    require(len(order) == 7, "failure declaration order")
    order.insert(order.index({"Type": {"NonRec": runtime}}), {"Type": {"NonRec": payload["def_id"]}})
    crate["ordered_decls"] = order


if __name__ == "__main__":
    source, output = map(Path, sys.argv[1:])
    data = json.loads(source.read_bytes())
    crate = data["translated"]
    roots = {name(f) for f in crate["fun_decls"] if f and f["item_meta"]["started_from"]}
    if roots == {"feelite::eval::operate_binary"}:
        prepare(crate)
    elif "feelite::eval::account_data" in roots or roots == {"feelite::eval::evaluate_host_aware"}:
        abstract_host_error(crate)
    elif "feelite::eval::source_eval::evaluate" in roots:
        abstract_host_error(crate, linear=True)
    else:
        raise ValueError("Unexpected failure extraction roots")
    output.write_text(json.dumps(data))
