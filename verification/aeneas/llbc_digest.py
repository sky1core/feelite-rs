# SPDX-License-Identifier: Apache-2.0
import hashlib
import json


def compact(node, *, compact_tuples=False):
    if isinstance(node, dict):
        result = {k: compact(v, compact_tuples=compact_tuples)
                  for k, v in node.items() if k not in ("span", "comments", "comments_before")}
        if {"def_id", "item_meta", "kind", "layout"} <= node.keys():
            for entry in result["layout"]:
                if set(entry) != {"key", "value"} or not isinstance(entry["key"], str):
                    raise ValueError("Unexpected target-keyed type layout")
                del entry["key"]
        return result
    if isinstance(node, list) or (compact_tuples and isinstance(node, tuple)):
        return [compact(v, compact_tuples=compact_tuples) for v in node]
    return node


def digest(parts, *, compact_tuples=False):
    payload = json.dumps(compact(parts, compact_tuples=compact_tuples),
                         sort_keys=True, separators=(",", ":"))
    return hashlib.sha256(payload.encode()).hexdigest()
