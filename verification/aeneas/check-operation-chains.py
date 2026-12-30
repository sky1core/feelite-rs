# SPDX-License-Identifier: Apache-2.0
from collections import Counter
from hashlib import sha256
from pathlib import Path
import re
from shlex import split
import sys


COLUMNS = ["Operation", "Dispatch", "Boundary", "Kernel"]
OPERATIONS = {
    "order": "`<`, `<=`, `>`, `>=` on numbers",
    "equality": "`=`, `!=` on numbers",
    "arithmetic": "`+`, `-`, `*`",
    "division": "`/`, `div`, `divround`",
    "modulo": "`modulo`",
    "rounding": "`decimal`, `floor`, `ceiling`, the four `round` functions",
    "parity": "`odd`, `even`",
    "sign": "Unary `-`, `abs`",
    "power": "`**`",
    "sqrt": "`sqrt`",
    "explog": "`exp`, `log`",
    "sum": "`sum`",
    "product": "`product`",
    "mean": "`mean`, even-length `median`",
    "stddev": "`stddev`",
    "extrema": "`min`, `max`, `mode`, odd-length `median`",
    "indices": "Integer arguments of built-ins, list indexes and iteration endpoints",
    "literals": "Numbers from integers and parsed literals",
    "range": "Public range check of a returned number",
    "text": "Decimal text of a number",
}


def rows(lines, source, columns=COLUMNS):
    if not lines or lines[0] != columns or len(lines) < 2:
        raise ValueError(f"Missing {columns[0]} table in {source}")
    indexed = {}
    for fields in lines[1:]:
        if len(fields) != len(columns) or not all(fields) or fields[0] in indexed:
            raise ValueError(f"Malformed or duplicate row in {source}: {fields}")
        indexed[fields[0]] = fields[1:]
    return indexed


def table(mapping, source, columns=COLUMNS):
    return rows([s.split("\t") for s in mapping.splitlines()], source, columns)


def evidence(mapping):
    return table(mapping, "operation-chains.tsv")


def cited(mapping):
    """The theorems that the evidence cells of operation-chains.tsv name."""
    return {name for cells in evidence(mapping).values() for cell in cells
            for name in cell.partition(" => ")[2].split()}


def register(cells, group, target):
    name, *uses = target.split("@")
    for use in uses:
        key, _, stage = use.partition(".")
        if not name or key not in OPERATIONS or stage not in COLUMNS[1:]:
            raise ValueError(f"Invalid operation target: {target}")
        cells.setdefault((OPERATIONS[key], stage), set()).add(f"{group}:{name}")


def exports(script, runner):
    targets = {}
    if (runner.count('"leanexport"') != 1 or runner.count('"nanoda_bin"') != 1 or
            script.count('python3 -B "$here/lean-checks.py" kernel ') != 1):
        raise ValueError("Missing export or independent kernel check")
    for line in script.replace("\\\n", "").splitlines():
        command = line.split()
        if not command or command[0] not in ("bundle", "check_composition", "check_composition_from"):
            continue
        if command[0] == "check_composition_from":
            command = split(line)
            if len(command) > 1 and command[1].startswith("$"):
                continue
        if len(command) < 4:
            raise ValueError(f"Incomplete export: {line}")
        if command[0] == "check_composition":
            names = command[3:]
        elif command[0] == "check_composition_from":
            names = command[4:]
        else:
            names = command[len(command) - command[::-1].index("--"):]
        for target in names:
            register(targets, command[1], target)
    return targets


def check_composition_inputs(script, files):
    """Require a hash line for both inputs of every composition registration and no other obligation file."""
    lines = script.replace("\\\n", "").splitlines()
    pinned = {name for line in lines if line.startswith("printf '%s  %s\\n' ") and "| sha -c - ||" in line
              for name in re.findall(r"\b[0-9a-f]{64}\s+(\S+)", line)}
    registered = set()
    for line in lines:
        if line.split()[:1] in (["check_composition"], ["check_composition_from"]):
            _, module, report, *_ = split(line)
            if not module.startswith("$"):
                registered.add(report)
    obligations = {f"composition/{report}.json" for report in registered}
    unpinned = (obligations | {f"Axioms{report}.txt" for report in registered}) - pinned
    if unpinned:
        raise ValueError(f"Composition inputs without a hash line in check-lean.sh: {sorted(unpinned)}")
    if files != obligations:
        raise ValueError(f"Obligation files differ from the composition registrations: "
                         f"missing {sorted(obligations - files)}, extra {sorted(files - obligations)}")


def checked(ledger):
    cells = {}
    for line in ledger:
        group, target, kind = line.split("\t")
        if "@" in target and kind == "theorem":
            register(cells, group, target)
    return cells


def compare(expected, observed, source):
    for operation, stage in expected.keys() | observed.keys():
        key = operation, stage
        required = expected.get(key, set())
        found = observed.get(key, set())
        if required != found:
            raise ValueError(f"{operation} / {stage}: {source} differs, "
                             f"missing {sorted(required - found)}, extra {sorted(found - required)}")


def check(status, mapping, script, runner, actual=None):
    fixed = sha256(mapping.encode()).hexdigest() + " operation-chains.tsv"
    if [s.strip().removesuffix(" \\") for s in script.splitlines() if " operation-chains.tsv " in s] != [fixed]:
        raise ValueError("Operation evidence differs from the fixed input of check-lean.sh")
    stages = table(status, "operation-chain-status.tsv")
    entries = evidence(mapping)
    if stages.keys() != entries.keys():
        raise ValueError(f"Operation rows differ: {sorted(stages.keys() ^ entries.keys())}")
    required = {}
    counts = Counter()
    for operation, cells in stages.items():
        for stage, cell, entry in zip(COLUMNS[1:], cells, entries[operation], strict=True):
            label = f"{operation} / {stage}"
            status, _, detail = cell.partition(": ")
            if status == "checked":
                subject, _, names = entry.partition(" => ")
                if not detail or subject != detail or not names.split():
                    raise ValueError(f"{label}: expected evidence for {detail}")
                roots = set(names.split())
                if len(roots) != len(names.split()):
                    raise ValueError(f"{label}: duplicate theorem")
                required[operation, stage] = roots
            elif status not in ("none", "partial", "—") or status != entry or (status == "—" and cell != status):
                raise ValueError(f"{label}: status {cell!r} disagrees with {entry!r}")
            counts[status] += 1
    compare(required, exports(script, runner), "export registration")
    if actual is not None:
        compare(required, checked(actual), "checked declarations")
    remaining = counts["none"] + counts["partial"]
    print(f"Operation chains: {remaining} unchecked ({counts['none']} none, {counts['partial']} partial), "
          f"{counts['checked']} checked, {counts['—']} not applicable")


if __name__ == "__main__":
    here = Path(__file__).resolve().parent
    if len(sys.argv) > 2:
        raise SystemExit("Expected at most one file of checked Lean exports")
    try:
        actual = Path(sys.argv[1]).read_text().splitlines() if len(sys.argv) == 2 else None
        check_composition_inputs((here / "check-lean.sh").read_text(),
                                 {f"composition/{path.name}" for path in (here / "composition").iterdir()})
        check((here / "operation-chain-status.tsv").read_text(),
              (here / "operation-chains.tsv").read_text(),
              (here / "check-lean.sh").read_text(), (here / "lean-checks.py").read_text(), actual)
    except ValueError as error:
        raise SystemExit(str(error)) from error
