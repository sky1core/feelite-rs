# SPDX-License-Identifier: Apache-2.0
"""Bound direct root calls on each path of the structured Charon output."""
from collections import Counter
import hashlib
import json
from pathlib import Path
import sys


def counts(node, watched, caller):
    total = Counter()
    if isinstance(node, list):
        children = node
    elif isinstance(node, dict):
        if node.keys() == {"Switch"}:
            for branch in node["Switch"]["branches"]:
                total |= counts(branch, watched, caller)
            return total
        if node.keys() == {"Call"}:
            call = node["Call"]
            target = call["call"]["func"].get("Regular", {}).get("kind", {}).get("Fun")
            if target is None and caller:
                raise ValueError(f"Unresolved call in {caller}")
            if target in watched:
                total[watched[target]] += 1
            return total + counts(call["on_unwind"], watched, caller)
        children = node.values()
    else:
        return total
    for child in children:
        if isinstance(child, (dict, list)):
            total += counts(child, watched, caller)
    if total and isinstance(node, dict) and "Loop" in node:
        raise ValueError(f"Root call in a loop: {total}")
    return total


def check(crate):
    prefix = "feelite_decnum::fixed_sqrt::"
    decimal = prefix + "decimal_sqrt"
    sample = prefix + "sample_ratio::sample_ratio"
    if crate["crate_name"] == "feelite_decnum":
        division, = (f for f in crate["fun_decls"] if f and
                     f["item_meta"]["name"] == [{"Ident": [part, 0]} for part in
                                               (prefix + "sample_ratio::divide_ratio").split("::")])
        text = division["item_meta"]["source_text"]
        if hashlib.sha256(text.encode()).hexdigest() != "1d2428ce2bb01cad0fe95371047e27cde6a5c2653cc9ad1f0896f39bf1f92115":
            raise ValueError("Unexpected sample ratio division source")
        calls = {
            decimal: [sample],
            sample: [prefix + "sample_ratio::ratio_scaling",
                     prefix + "sample_ratio::prepare_radicand", prefix + "restoring_root_into"],
        }
    elif crate["crate_name"] == "feelite":
        calls = {
            "feelite::eval::builtin_transcendental::sqrt": [decimal],
            "feelite::eval::builtin_aggregate::stddev": [sample],
        }
    else:
        raise ValueError("Unexpected crate for root calls")
    functions = [f for f in crate["fun_decls"] if f]
    watched = {}
    for name in set(calls).union(*calls.values()):
        path = [{"Ident": [part, 0]} for part in name.split("::")]
        fn, = (f for f in functions if f["item_meta"]["name"] == path)
        watched[fn["def_id"]] = name
        if name in calls and "Structured" not in fn["body"]:
            raise ValueError(f"No body for {name}")
    for fn in functions:
        if "Structured" not in fn["body"]:
            continue
        name = watched.get(fn["def_id"])
        actual = counts(fn["body"]["Structured"]["body"], watched, name if name in calls else None)
        if actual != Counter(calls.get(name, [])):
            raise ValueError(f"Unexpected root calls in function {fn['def_id']}: {actual}")


if __name__ == "__main__":
    check(json.loads(Path(sys.argv[1]).read_bytes())["translated"])
