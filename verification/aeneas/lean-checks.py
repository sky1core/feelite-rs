#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
import argparse
import hashlib
import json
import os
import re
import shutil
import subprocess
import sys
import tempfile
import threading
import time
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
from pathlib import Path
from proof_sources import source_path

REJECTED = re.compile(rb"sorryAx|Lean.ofReduceBool|native_decide|warning:")
CHECKED = re.compile(r"^Checked [0-9]+ declarations with no errors$", re.M)
KEYS = "module-keys.tsv"
ARTIFACTS = (".olean", ".olean.server", ".olean.private", ".ir", ".ir.sig", ".log")
MODULE = re.compile(r"[A-Za-z_][A-Za-z0-9_]*(/[A-Za-z_][A-Za-z0-9_]*)*")
output = threading.Lock()


class Failure(Exception):
    pass


def say(text):
    with output:
        print(text, flush=True)


def file_digest(path):
    digest = hashlib.sha256()
    with open(path, "rb") as source:
        for block in iter(lambda: source.read(1 << 20), b""):
            digest.update(block)
    return digest.hexdigest()


def value_digest(value):
    return hashlib.sha256(json.dumps(value, sort_keys=True).encode()).hexdigest()


def identity_digest(identity):
    return value_digest([file_digest(identity), file_digest(__file__)])


class Store:
    def __init__(self, root):
        self.root = Path(root).resolve()
        if not self.root.is_dir():
            raise Failure(f"Store directory does not exist: {root}")

    def entry(self, kind, key):
        return self.root / kind / key[:2] / key

    def load(self, kind, key):
        entry = self.entry(kind, key)
        if not entry.is_dir():
            return None
        record = json.loads((entry / "record.json").read_text())
        for name, expected in record["files"].items():
            if file_digest(entry / name) != expected:
                raise Failure(f"Stored result differs from its record: {entry / name}")
        return entry, record

    def save(self, kind, key, files, record):
        entry = self.entry(kind, key)
        entry.parent.mkdir(parents=True, exist_ok=True)
        staged = Path(tempfile.mkdtemp(prefix=".new-", dir=entry.parent))
        record = dict(record, files={})
        for name, source in files.items():
            shutil.copyfile(source, staged / name)
            record["files"][name] = file_digest(staged / name)
        (staged / "record.json").write_text(json.dumps(record, sort_keys=True, indent=1))
        try:
            staged.rename(entry)
        except OSError:
            shutil.rmtree(staged)
            if not entry.is_dir():
                raise
        return entry


def link(source, destination):
    destination.unlink(missing_ok=True)
    destination.symlink_to(source)


def library_digest(directory):
    digest = hashlib.sha256()
    for parent, _, names in sorted(os.walk(directory)):
        for name in sorted(names):
            if name.endswith((".olean", ".olean.server", ".olean.private", ".ir")):
                state = os.stat(os.path.join(parent, name))
                relative = os.path.relpath(os.path.join(parent, name), directory)
                digest.update(f"{relative}\0{state.st_size}\0{state.st_mtime_ns}\n".encode())
    return digest.hexdigest()


def search_path(out):
    entries = [Path(part).resolve() for part in os.environ["LEAN_PATH"].split(":") if part]
    if out not in entries:
        raise Failure(f"LEAN_PATH does not contain the output directory: {out}")
    return entries


def recorded_keys(directory):
    keys = {}
    path = directory / KEYS
    if path.is_file():
        for line in path.read_text().splitlines():
            module, key = line.split("\t")[:2]
            keys[module] = key
    return keys


def resolve(module, out, entries, recorded, registered):
    relative = module.replace(".", "/") + ".olean"
    for entry in entries:
        if entry == out and module in registered:
            return "registered"
        if entry in recorded:
            if module in recorded[entry]:
                return recorded[entry][module]
            if (entry / relative).exists():
                raise Failure(f"{entry / relative} was not written by this tool")
        elif (entry / relative).exists():
            return None
    raise Failure(f"Import does not resolve: {module}")


def run_parallel(jobs, tasks, dependencies, action):
    waiting = {task: set(dependencies[task]) for task in tasks}
    dependents = {}
    for task, needed in waiting.items():
        for dependency in needed:
            dependents.setdefault(dependency, []).append(task)
    heights = {}

    def height(task):
        if task not in heights:
            heights[task] = 1 + max((height(item) for item in dependents.get(task, [])), default=0)
        return heights[task]

    ready = sorted((task for task in tasks if not waiting[task]), key=height, reverse=True)
    running = {}
    failure = None
    finished = 0
    with ThreadPoolExecutor(max_workers=jobs) as pool:
        while ready or running:
            while ready and failure is None:
                task = ready.pop(0)
                running[pool.submit(action, task)] = task
            if not running:
                break
            done, _ = wait(running, return_when=FIRST_COMPLETED)
            for future in done:
                task = running.pop(future)
                try:
                    future.result()
                except Failure as error:
                    failure = failure or error
                    continue
                finished += 1
                for dependent in dependents.get(task, []):
                    waiting[dependent].discard(task)
                    if not waiting[dependent]:
                        ready.append(dependent)
            ready.sort(key=height, reverse=True)
    if failure is not None:
        raise failure
    if finished != len(tasks):
        raise Failure("Module imports form a cycle")


def header_imports(sources):
    command = ["lean", "--deps-json", *map(str, sources)]
    result = subprocess.run(command, capture_output=True, text=True)
    if result.returncode != 0:
        raise Failure(f"Cannot read module imports:\n{result.stdout}{result.stderr}")
    headers = json.loads(result.stdout)["imports"]
    if len(headers) != len(sources):
        raise Failure("Lean reported imports for a different number of files")
    imports = []
    for source, header in zip(sources, headers):
        if header["errors"]:
            raise Failure(f"Cannot read imports of {source}: {header['errors']}")
        imports.append(sorted({item["module"] for item in header["result"]["imports"]}))
    return imports


def compile_modules(arguments):
    out = Path(arguments.out).resolve()
    store = Store(arguments.store)
    identity = identity_digest(arguments.identity)
    entries = search_path(out)
    recorded = {entry: recorded_keys(entry) for entry in entries if entry == out or (entry / KEYS).is_file()}
    allowed = {}
    for item in arguments.allow:
        module, _, path = item.partition("=")
        allowed[module] = Path(path).read_bytes().rstrip(b"\n")

    roots = {}
    for line in Path(arguments.list).read_text().splitlines():
        root, module = line.split("\t")
        if not MODULE.fullmatch(module):
            raise Failure(f"Invalid module name: {module}")
        name = module.replace("/", ".")
        if name in roots or name in recorded[out]:
            raise Failure(f"Module is registered twice: {module}")
        relative = Path(module + ".lean")
        roots[name] = source_path(root, relative).parents[len(relative.parts) - 1]
    names = list(roots)
    sources = [roots[name] / (name.replace(".", "/") + ".lean") for name in names]
    for source in sources:
        if not source.is_file():
            raise Failure(f"Missing module source: {source}")

    dependencies, external, source_digests = {}, {}, {}
    for start in range(0, len(names), 200):
        part = names[start:start + 200]
        for name, imports in zip(part, header_imports(sources[start:start + 200])):
            dependencies[name], external[name] = [], []
            for imported in imports:
                found = resolve(imported, out, entries, recorded, roots)
                if found == "registered":
                    dependencies[name].append(imported)
                elif found is not None:
                    external[name].append([imported, found])
    for name, source in zip(names, sources):
        source_digests[name] = file_digest(source)

    keys = {}

    def key_of(name, trail=()):
        if name in trail:
            raise Failure(f"Module imports form a cycle: {' -> '.join(trail + (name,))}")
        if name not in keys:
            imported = [[item, key_of(item, trail + (name,))] for item in dependencies[name]]
            keys[name] = value_digest(["module", identity, name, source_digests[name],
                                       sorted(imported + external[name])])
        return keys[name]

    sys.setrecursionlimit(max(sys.getrecursionlimit(), len(names) + 1000))
    for name in names:
        key_of(name)

    counts = {"reused": 0, "compiled": 0}
    rows = {}

    def build(name):
        relative = name.replace(".", "/")
        olean, log = out / (relative + ".olean"), out / (relative + ".log")
        olean.parent.mkdir(parents=True, exist_ok=True)
        stored = store.load("module", keys[name])
        started = time.monotonic()
        if stored is not None:
            for suffix in stored[1]["files"]:
                link(stored[0] / suffix, out / (relative + suffix))
        else:
            with open(log, "wb") as stream:
                status = subprocess.run(["lean", "-o", str(olean), relative + ".lean"], cwd=roots[name],
                                        stdout=stream, stderr=subprocess.STDOUT).returncode
            if status != 0:
                raise Failure(f"{log.read_bytes().decode(errors='replace')}\nCompilation failed: {relative}")
        lines = log.read_bytes().split(b"\n")
        rejected = b"\n".join(b"%d:%s" % (number, line) for number, line in enumerate(lines, 1)
                              if REJECTED.search(line))
        if rejected and rejected != allowed.get(relative):
            raise Failure(f"{rejected.decode(errors='replace')}\n"
                          f"Rejected axiom, warning, or unreadable module log: {relative}")
        if rejected:
            say(rejected.decode(errors="replace"))
        seconds = time.monotonic() - started
        if stored is None:
            written = {suffix: out / (relative + suffix) for suffix in ARTIFACTS
                       if (out / (relative + suffix)).is_file()}
            entry = store.save("module", keys[name], written,
                               {"module": name, "source": source_digests[name], "seconds": round(seconds, 1)})
            for suffix in written:
                link(entry / suffix, out / (relative + suffix))
            say(f"compiled {relative} {seconds:.1f}s")
        action = "reused" if stored is not None else "compiled"
        with output:
            counts[action] += 1
            rows[name] = f"{name}\t{keys[name]}\t{action}\t{seconds:.1f}\n"

    started = time.monotonic()
    try:
        run_parallel(arguments.jobs, names, dependencies, build)
    finally:
        with open(out / KEYS, "a") as record:
            record.writelines(rows[name] for name in names if name in rows)
    say(f"modules: {counts['reused']} reused, {counts['compiled']} compiled, "
        f"{time.monotonic() - started:.0f}s")


def exported_theorems(export, names):
    wanted = {tuple(name.split(".")) for name in names}
    table = {0: ()}
    found = set()
    digest = hashlib.sha256()
    with open(export, "rb") as records:
        for line in records:
            digest.update(line)
            if line.startswith(b'{"in":'):
                record = json.loads(line)
                if "str" in record:
                    part = record["str"]
                    component = part["str"]
                else:
                    part = record["num"]
                    component = part["i"]
                table[record["in"]] = table[part["pre"]] + (component,)
            elif line.startswith(b'{"thm":'):
                name = table[json.loads(line)["thm"]["name"]]
                if name in wanted:
                    found.add(".".join(name))
    return sorted(found), digest.hexdigest()


def read_bundles(path, here, identity, lean_commit, module_key):
    bundles = {}
    for line in Path(path).read_text().splitlines():
        stem, checker, mode, axioms, inputs, modules, targets = line.split("\t")
        inputs, modules, targets = inputs.split(), modules.split(), targets.split()
        if stem in bundles or not modules or not targets:
            raise Failure(f"Invalid bundle registration: {stem}")
        names = [target.partition("@")[0] for target in targets]
        bundles[stem] = {
            "checker": checker, "mode": mode, "axioms": axioms, "inputs": inputs, "modules": modules,
            "targets": targets, "names": names,
            "export_key": value_digest(["export", identity, lean_commit,
                                        [[module, module_key(module)] for module in modules], names]),
            "statement_inputs": [checker, file_digest(here / checker), mode,
                                 [Path(axioms).name, file_digest(axioms)] if axioms else [],
                                 [[name, file_digest(here / name)] for name in inputs], lean_commit]}
    return bundles


def statement_key(identity, export_digest, bundle):
    return value_digest(["statement", identity, export_digest, *bundle["statement_inputs"]])


def check_bundles(arguments):
    out = Path(arguments.out).resolve()
    here = Path(arguments.here).resolve()
    store = Store(arguments.store)
    identity = identity_digest(arguments.identity)
    entries = search_path(out)
    recorded = [recorded_keys(entry) for entry in entries if (entry / KEYS).is_file()]

    def module_key(module):
        for keys in recorded:
            if module in keys:
                return keys[module]
        raise Failure(f"Exported module was not compiled by this tool: {module}")

    bundles = read_bundles(arguments.list, here, identity, arguments.lean_commit, module_key)

    counts = {"reused": 0, "exported": 0, "matched": 0, "checked": 0}

    def run(command, log, stem, stdout=None):
        with open(log, "wb") as stream:
            status = subprocess.run(command, stdout=stdout or stream, stderr=stream).returncode
        if status != 0:
            raise Failure(f"{Path(log).read_bytes().decode(errors='replace')}\n"
                          f"Bundle failed at {command[0]}: {stem}")

    def check(stem):
        bundle = bundles[stem]
        export, config, log = out / f"{stem}.ndjson", out / f"{stem}.nanoda.json", out / f"{stem}.nanoda.log"
        started = time.monotonic()

        def produce():
            with open(export, "wb") as stream:
                run(["leanexport", *bundle["modules"], "--", *bundle["names"]], out / f"{stem}.export.log", stem,
                    stream)
            theorems, digest = exported_theorems(export, bundle["names"])
            return {"theorems": theorems, "digest": digest}

        def replay_key(config_digest):
            return value_digest(["replay", identity, exported["digest"], config_digest])

        recorded_export = store.load("export", bundle["export_key"])
        produced = recorded_export is None
        exported = produce() if produced else {field: recorded_export[1][field] for field in ("theorems", "digest")}
        key = statement_key(identity, exported["digest"], bundle)
        statement = store.load("statement", key)
        replay = None if statement is None else store.load("replay", replay_key(statement[1]["config"]))
        action = "exported" if produced else "reused"
        if replay is None:
            if not produced:
                if produce()["digest"] != exported["digest"]:
                    raise Failure(f"Export differs from its record: {stem}")
                produced = True
            command = ["python3", "-B", str(here / bundle["checker"])]
            command += [bundle["mode"]] if bundle["mode"] else []
            command += [str(export), arguments.lean_commit]
            command += [bundle["axioms"]] if bundle["axioms"] else []
            command += [str(here / name) for name in bundle["inputs"]]
            run(command + [str(config)], out / f"{stem}.statement.log", stem)
            settings = json.loads(config.read_text())
            if settings.pop("export_file_path") != str(export):
                raise Failure(f"Kernel configuration reads another export: {stem}")
            config_digest = value_digest(settings)
            if statement is None:
                store.save("statement", key, {}, {"config": config_digest})
            elif statement[1]["config"] != config_digest:
                raise Failure(f"Statement check differs from its record: {stem}")
            replay = store.load("replay", replay_key(config_digest))
            action = "matched"
            if replay is None:
                run(["nanoda_bin", str(config)], log, stem)
                action = "checked"
        if action != "checked":
            link(replay[0] / "nanoda.log", log)
        text = log.read_text(errors="replace")
        confirmation = CHECKED.search(text)
        if confirmation is None:
            raise Failure(f"{text}\nIndependent kernel check did not report success: {stem}")
        if action == "checked":
            link(store.save("replay", replay_key(config_digest), {"nanoda.log": log}, {}) / "nanoda.log", log)
        if recorded_export is None:
            store.save("export", bundle["export_key"], {}, exported)
        if produced:
            export.unlink()
        bundle["theorems"] = exported["theorems"]
        with output:
            counts[action] += 1
        say(f"{action} {stem}: {confirmation.group(0)} {time.monotonic() - started:.1f}s")

    started = time.monotonic()
    run_parallel(arguments.jobs, list(bundles), {stem: [] for stem in bundles}, check)
    with open(arguments.ledger, "a") as ledger:
        for stem, bundle in bundles.items():
            for target, name in zip(bundle["targets"], bundle["names"]):
                kind = "theorem" if name in bundle["theorems"] else "other"
                ledger.write(f"{stem}\t{target}\t{kind}\n")
    say("bundles: " + ", ".join(f"{count} {action}" for action, count in counts.items()) +
        f", {time.monotonic() - started:.0f}s")


def main():
    parser = argparse.ArgumentParser()
    commands = parser.add_subparsers(dest="command", required=True)
    commands.add_parser("libraries").add_argument("path")
    for name in ("compile", "kernel"):
        command = commands.add_parser(name)
        for option in ("store", "out", "identity", "list"):
            command.add_argument(f"--{option}", required=True)
        command.add_argument("--jobs", required=True, type=int)
        if name == "compile":
            command.add_argument("--allow", action="append", default=[])
        else:
            for option in ("here", "lean-commit", "ledger"):
                command.add_argument(f"--{option}", required=True)
    arguments = parser.parse_args()
    if arguments.command == "libraries":
        for directory in arguments.path.split(":"):
            print(library_digest(directory), directory)
        return
    if arguments.jobs < 1:
        parser.error("--jobs must be positive")
    try:
        (compile_modules if arguments.command == "compile" else check_bundles)(arguments)
    except Failure as error:
        print(error, file=sys.stderr)
        sys.exit(1)


if __name__ == "__main__":
    main()
