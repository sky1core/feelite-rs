# SPDX-License-Identifier: Apache-2.0
"""Restrict compare to the first pair and the empty pending stack."""
import json
from pathlib import Path
import sys

from syntax_llbc import (
    call, clone, declared, fresh_ids, name, nodes, reject, require, sequence, statements, variants,
)


def branches(step, path, expected):
    switch = step["kind"]["Switch"]
    decision = switch["data"]
    _, ty, labels = variants(c, decision, path)
    arms = switch["branches"]
    require(len(arms) == len(expected) + 1 and decision["fallback"] == len(expected)
            and len(decision["branches"]) == len(expected), path + " alternatives")
    for index, (label, arm) in enumerate(decision["branches"]):
        adt, tag = label["Untagged"]["kind"]["Discriminant"]
        require(adt == ty and arm == index and labels[tag] == expected[index], path + " tag")
    return [sequence(arm) for arm in arms]


def cut_children(loop):
    value = "feelite::value::Value"
    cases = ("List", "Context")
    arms = branches(loop[-1], value, cases)
    for case, arm in zip(cases, arms):
        test, = arm
        paired, _ = branches(test, value, [case])
        reject(paired)


def cut_pending(body):
    index = next(i for i, s in enumerate(body) if "Switch" in s["kind"])
    deref, last = (s for s in body[:index] if "Call" in s["kind"])
    call(c, deref, "alloc::vec::deref_mut")
    step, _, _ = call(c, last, "core::slice::last_mut")
    switch = body[index]
    some, none = branches(switch, "core::option::Option", ["Some"])
    require(switch["kind"]["Switch"]["data"]["scrutinee"] == {"Discriminant": step["dest"]}
            and not some and none[-1]["kind"] == {"Break": 0}, "empty stack exit")
    rest = body[index + 1:]
    reject(rest)
    body[index + 1:] = rest


def iteration(seq, exit_path):
    result = []
    for i, step in enumerate(seq):
        kind = step["kind"]
        if "Loop" in kind:
            inner = sequence(kind["Loop"])
            cut_pending(inner)
            require(seq[-1]["kind"] == {"Break": 0}, "inner exit through outer break")
            return result + iteration(inner, iteration(seq[i + 1:], exit_path))
        if "Switch" in kind:
            for arm in kind["Switch"]["branches"]:
                arm["statements"] = iteration(sequence(arm), exit_path)
        if "Break" in kind or "Continue" in kind:
            require(i + 1 == len(seq), "terminal loop edge")
            if kind == {"Break": 0}:
                return result + clone(exit_path, ids)
            require(kind == {"Continue": 0}, "first pair only")
            stop = [step]
            reject(stop)
            return result + stop
        result.append(step)
    return result


def omit_adapters():
    path = "feelite::" + base + "Pending"
    for category, table, names in (
        ("Fun", "fun_decls", ["::List", "::Matched", "::call_once", "::call_once"]),
        ("TraitImpl", "trait_impls", ["", ""]),
    ):
        adapters = [f for f in c[table] if f and name(f) in {path + n for n in names}]
        require(sorted(map(name, adapters)) == sorted(path + n for n in names), "pending adapters")
        for adapter in adapters:
            index = adapter["def_id"]
            require(c[table][index] is adapter, "adapter index")
            c["ordered_decls"].remove({category: {"NonRec": index}})
            c[table][index] = None


source, dest = map(Path, sys.argv[1:])
raw = json.loads(source.read_bytes())
c = raw["translated"]
base = "eval::builtin_collection_equal::"
body = statements(declared(c, "fun_decls", base + "compare"))
outer, = (i for i, s in enumerate(body) if "Loop" in s["kind"])
loop = sequence(body[outer]["kind"]["Loop"])
tail = body[outer + 1:]
require(tail[-1]["kind"] == "Return", "compare return")
cut_children(loop)
arms = loop[-1]["kind"]["Switch"]["branches"]
for arm in arms[:2]:
    arm = sequence(arm)[0]["kind"]["Switch"]["branches"][1]
    require(sequence(arm)[-1]["kind"] == {"Continue": 0}, "pair back edge")
require(sequence(arms[-1])[-1]["kind"] == {"Continue": 0}, "scalar back edge")
ids = fresh_ids(c)
body[outer:] = iteration(loop, tail)
require(all(not {"Loop", "Break", "Continue"}.intersection(n) for n in nodes(body)), "loop edges")
omit_adapters()
dest.write_text(json.dumps(raw, separators=(",", ":")))
