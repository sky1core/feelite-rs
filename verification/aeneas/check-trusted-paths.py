# SPDX-License-Identifier: Apache-2.0
"""Binds the extracted declarations outside the product crates that cited statements reach to the trusted table.

modules BUNDLES OUT REPORTS  write a StatementConstants report module for each bundle with cited
                             theorems, print the modules to compile and list their logs in REPORTS
check REPORTS                check the listed reports against trusted-library-paths.tsv
records COMPARED OUTPUTS     check that only the committed Lean files listed in COMPARED, which the
                             regeneration reproduced, contain extractor records, and that each equals
                             a record in the Aeneas outputs listed in OUTPUTS followed by the declaration
                             that follows it there, up to names
derived OUT                  check the extractor records of the Lean files under OUT against the
                             committed files in the same way
"""
from collections import defaultdict
from pathlib import Path
from proof_sources import extracted_files
import re
import runpy
import sys

from aeneas_declarations import DOCUMENTED, EXTRACTOR, records as extractor_records, skeleton

HERE = Path(__file__).resolve().parent
TABLE = HERE / "trusted-library-paths.tsv"
TRUSTED = HERE / "trusted-library-contracts.tsv"
OPEN = HERE / "open-library-premises.tsv"
CHAINS = runpy.run_path(str(HERE / "check-operation-chains.py"))
PRODUCT_CRATES = ("feelite", "feelite_decnum")
KINDS = {"row": 3, "argument": 2, "type": 2, "open": 2}


def product(path):
    return any(crate in PRODUCT_CRATES for crate in re.findall(r"(\w+)::", path))


def modules(bundles, output, reports):
    output = Path(output)
    keys = output / "module-keys.tsv"
    compiled = {line.split("\t")[0] for line in keys.read_text().splitlines()} if keys.is_file() else set()
    listed = [] if "StatementConstants" in compiled else [f"{HERE}\tStatementConstants"]
    written = set()
    with open(reports, "a") as logs:
        for line in Path(bundles).read_text().splitlines():
            stem, _, _, _, _, imports, targets = line.split("\t")
            cited = [target.partition("@")[0] for target in targets.split() if "@" in target]
            if not cited:
                continue
            module = "StatementReports/" + re.sub(r"\W", "_", stem)
            if module in written or module.replace("/", ".") in compiled:
                raise ValueError(f"Report module registered twice: {module}")
            written.add(module)
            source = output / f"{module}.lean"
            source.parent.mkdir(exist_ok=True)
            source.write_text("import StatementConstants\n"
                              + "".join(f"import {name.replace('/', '.')}\n" for name in imports.split())
                              + f'\n#eval StatementConstants.report "{stem}" ['
                              + ", ".join(f'"{name}"' for name in cited) + "]\n")
            listed.append(f"{output}\t{module}")
            logs.write(f"{output / module}.log\n")
    sys.stdout.write("".join(line + "\n" for line in listed))


def table():
    lines = {}
    for number, line in enumerate(TABLE.read_text().splitlines(), 1):
        fields = line.split("\t")
        if KINDS.get(fields[0]) != len(fields) or not all(fields) or fields[1] in lines:
            raise ValueError(f"{TABLE.name}:{number}: malformed or duplicate line")
        lines[fields[1]] = (number, fields[0], fields[2] if len(fields) == 3 else None)
    return lines


class Reach:
    """The declarations at which the reach from one cited statement stops."""

    def __init__(self, label):
        self.label = label
        self.records = defaultdict(set)
        self.kinds, self.contexts, self.users = {}, {}, {}

    def add(self, constant, source, path, kind, contexts, users):
        self.records[constant].add((source, path))
        self.kinds[constant], self.contexts[constant], self.users[constant] = kind, contexts.split(), users

    def where(self, constant):
        return f"{self.label} reaches {constant} through {self.users[constant]}"


def reaches(reports):
    found = {}
    for log in Path(reports).read_text().splitlines():
        for line in Path(log).read_text().splitlines():
            fields = line.split("\t")
            if fields[0] == "theorem" and len(fields) == 3:
                label = f"{fields[1]}:{fields[2]}"
                if label in found:
                    raise ValueError(f"Theorem reported twice: {label}")
                found[label] = Reach(label)
            elif fields[0] == "constant" and len(fields) == 10 and f"{fields[1]}:{fields[2]}" in found:
                found[f"{fields[1]}:{fields[2]}"].add(fields[3], *fields[5:])
            else:
                raise ValueError(f"Unexpected report line in {log}: {line[:200]}")
    return found


def check(reports):
    lines = table()
    rows = CHAINS["table"](TRUSTED.read_text(), TRUSTED.name, ["Function", "Trusted behavior"])
    failures = [f"{TABLE.name}:{number}: no trusted row {text!r}"
                for number, kind, text in lines.values() if kind == "row" and text not in rows]
    listed = {path.strip("`") for path in CHAINS["table"](OPEN.read_text(), OPEN.name,
                                                          ["Rust path", "Documented behavior"])}
    open_paths = {path for path, (_, kind, _) in lines.items() if kind == "open"}
    failures += [f"{TABLE.name}: open line that the open premises table does not list: {path}"
                 for path in sorted(open_paths - listed)]
    failures += [f"{OPEN.name}: open premise without an open line: {path}" for path in sorted(listed - open_paths)]
    found = reaches(reports)
    cited = CHAINS["cited"]((HERE / "operation-chains.tsv").read_text())
    if found.keys() != cited:
        failures.append(f"Reports differ from the cited theorems: missing {sorted(cited - found.keys())}, "
                        f"extra {sorted(found.keys() - cited)}")
    used, bound, opened, products = set(), defaultdict(set), defaultdict(set), set()
    for reach in found.values():
        kinds = {}
        for constant, records in sorted(reach.records.items()):
            if len(records) != 1:
                failures.append(f"{reach.where(constant)}: several extractor records {sorted(records)}")
                continue
            (source, path), = records
            if source == "none":
                failures.append(f"{reach.where(constant)}: declaration without a body and without an extractor record")
            elif product(path):
                products.add(constant)
            elif source == "doc":
                failures.append(f"{reach.where(constant)}: declaration outside the product crates without its "
                                f"extractor attribute: {path}")
            elif path not in lines:
                failures.append(f"{reach.where(constant)}: path outside the product crates without a table line: "
                                f"{path}")
            else:
                used.add(path)
                kinds[constant] = lines[path][1]
                if kinds[constant] == "row":
                    bound[lines[path][2]].add(constant)
                    fields = sorted(head for head in reach.contexts[constant] if head.startswith("field:"))
                    if fields:
                        failures.append(f"{reach.where(constant)}: row line for a constant whose fields the statement "
                                        f"projects, which the row does not bind: {fields}")
                elif kinds[constant] == "open":
                    opened[path].add(constant)
                elif kinds[constant] == "type" and reach.kinds[constant] != "type":
                    failures.append(f"{reach.where(constant)}: type line for a declaration that is not a type: {path}")

        def passed(constant, trail=()):
            """Every occurrence of the constant is an argument of a call bound to a row, directly or through
            other declarations of argument lines."""
            return constant not in trail and all(
                kinds.get(head) == "row" or kinds.get(head) == "argument" and passed(head, trail + (constant,))
                for head in reach.contexts[constant])

        for constant, kind in kinds.items():
            if kind == "argument" and not passed(constant):
                failures.append(f"{reach.where(constant)}: argument line for a declaration that occurs outside "
                                f"the arguments of bound calls: {sorted(reach.contexts[constant])}")
    failures += [f"{TABLE.name}:{number}: unused {kind} line {path}"
                 for path, (number, kind, _) in lines.items() if path not in used]
    if failures:
        raise ValueError("\n".join(failures))
    counts = defaultdict(int)
    for _, kind, _ in lines.values():
        counts[kind] += 1
    print(f"Trusted library paths: {len(cited)} cited theorems, {sum(map(len, bound.values()))} constants bound "
          f"to {len(bound)} trusted rows by {counts['row']} row lines, {counts['argument']} argument, "
          f"{counts['type']} type and {counts['open']} open lines, {len(products)} product declarations")
    for path, constants in sorted(opened.items()):
        print(f"Open library premise: {path} ({' '.join(sorted(constants))})")


def committed_sources():
    return sorted([*HERE.rglob("*.lean"), *HERE.rglob("*.lean.in")])


def extracted(texts):
    """The skeletons of the declarations that follow each extractor record in the texts."""
    found = defaultdict(set)
    for text in texts:
        for record, declaration in extractor_records(text):
            found[record].add(skeleton(declaration))
    return found


def compare_records(name, text, reference, origin):
    """The failures of one Lean file whose extractor records must each be a record of the reference texts, followed
    by a declaration that differs from a declaration after the same record there in names only."""
    found = extractor_records(text)
    failures = []
    if len(EXTRACTOR.findall(text)) != sum(len(EXTRACTOR.findall(record)) for record, _ in found):
        failures.append(f"{name}: extractor attribute without the documentation comment of its record")
    if len(DOCUMENTED.findall(text)) != len(found):
        failures.append(f"{name}: documentation comment that opens with a Rust path outside an extractor record")
    for record, declaration in found:
        if record not in reference:
            failures.append(f"{name}: extractor record that no {origin} contains:\n{record}")
        elif skeleton(declaration) not in reference[record]:
            failures.append(f"{name}: extractor record before a declaration that differs from the declaration after "
                            f"it in the {origin} in more than names:\n{record}\n{declaration[:300]}")
    return failures


def records(compared, outputs):
    compared_paths = [Path(line).resolve() for line in Path(compared).read_text().splitlines()]
    reproduced = frozenset(compared_paths)
    expected = extracted_files(HERE)
    if len(compared_paths) != len(reproduced) or reproduced != expected:
        raise ValueError(f"Regenerated paths differ from the extracted inventory: "
                         f"missing {sorted(map(str, expected - reproduced))}, "
                         f"extra {sorted(map(str, reproduced - expected))}")
    raw = extracted(Path(line).read_text() for line in Path(outputs).read_text().splitlines())
    failures = []
    for source in committed_sources():
        text = source.read_text()
        name = source.relative_to(HERE)
        if (EXTRACTOR.search(text) or DOCUMENTED.search(text)) and source.resolve() not in reproduced:
            failures.append(f"{name}: extractor records in a file that the regeneration does not reproduce")
        failures += compare_records(name, text, raw, "Aeneas output")
    if failures:
        raise ValueError("\n".join(failures))
    print(f"Extractor records: {len(reproduced)} reproduced files, {len(raw)} records in the Aeneas outputs")


def derived(output):
    """The Lean files that the check writes take their declarations from the committed files: each extractor record
    in them must follow the committed declaration rules."""
    extracted_files(HERE)
    committed = extracted(source.read_text() for source in committed_sources())
    failures, files = [], 0
    for source in sorted(Path(output).rglob("*.lean")):
        files += 1
        failures += compare_records(source.relative_to(output), source.read_text(), committed, "committed file")
    if failures:
        raise ValueError("\n".join(failures))
    print(f"Extractor records: {files} written Lean files, {len(committed)} records in the committed files")


def main():
    command = sys.argv[1:]
    try:
        if len(command) == 4 and command[0] == "modules":
            modules(*command[1:])
        elif len(command) == 2 and command[0] == "check":
            check(command[1])
        elif len(command) == 3 and command[0] == "records":
            records(*command[1:])
        elif len(command) == 2 and command[0] == "derived":
            derived(command[1])
        else:
            sys.exit(__doc__)
    except ValueError as error:
        sys.exit(str(error))


if __name__ == "__main__":
    main()
