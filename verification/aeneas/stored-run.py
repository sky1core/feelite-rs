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
import traceback
from pathlib import Path

# The exit status of this tool for its own failures; no wrapped command uses it.
OWN_FAILURE = 125


class Failure(Exception):
    pass


class Arguments(argparse.ArgumentParser):
    def error(self, message):
        print(f"stored-run.py: {message}", file=sys.stderr)
        sys.exit(OWN_FAILURE)


def file_digest(path):
    digest = hashlib.sha256()
    with open(path, "rb") as handle:
        for block in iter(lambda: handle.read(1 << 20), b""):
            digest.update(block)
    return digest.hexdigest()


def input_digest(path):
    if path.is_file():
        return file_digest(path)
    if not path.is_dir():
        raise Failure(f"Missing input: {path}")
    files = sorted(Path(directory) / name for directory, _, names in os.walk(path) for name in names)
    return [[str(file.relative_to(path)), file_digest(file)] for file in files]


def environment():
    variables = sorted((name, value) for name, value in os.environ.items()
                       if name.startswith(("CARGO", "RUST")) and name != "CARGO_TARGET_DIR")
    home = Path(os.environ.get("CARGO_HOME") or Path.home() / ".cargo")
    candidates = [directory / ".cargo" / name for directory in [Path.cwd(), *Path.cwd().parents]
                  for name in ("config", "config.toml")] + [home / "config", home / "config.toml"]
    settings = [(str(path.relative_to(Path.cwd()) if path.is_relative_to(Path.cwd()) else path), file_digest(path))
                for path in candidates if path.is_file()]
    return [variables, settings]


def unlisted(lists, inputs):
    root = Path.cwd().resolve()
    sources = {(root / path.replace("\\ ", " ")).resolve()
               for rule in re.findall(r"^[^#\n].*?:(?: (.+))?$", lists, re.M)
               for path in re.split(r"(?<!\\) ", rule) if path}
    if not sources:
        raise Failure("The command wrote no source file to the dependency list")
    inputs = [(root / item).resolve() for item in inputs]
    return sorted(str(source.relative_to(root)) for source in sources if source.is_relative_to(root)
                  and not any(item == source or item in source.parents for item in inputs))


def snapshot(directory):
    return {str(Path(parent, name).relative_to(directory)): (item.st_size, item.st_mtime_ns)
            for parent, _, names in os.walk(directory) for name in names
            for item in [os.stat(Path(parent, name))]}


def restore(entry, directory):
    record = json.loads((entry / "record.json").read_text())
    for name, digest in record["files"].items():
        if file_digest(entry / "files" / name) != digest:
            raise Failure(f"Stored result differs from its record: {entry / 'files' / name}")
    for name in record["files"]:
        target = directory / name
        target.parent.mkdir(parents=True, exist_ok=True)
        target.unlink(missing_ok=True)
        shutil.copyfile(entry / "files" / name, target)
    return record["status"]


def save(entry, directory, changed, status):
    entry.parent.mkdir(parents=True, exist_ok=True)
    staged = Path(tempfile.mkdtemp(prefix=".new-", dir=entry.parent))
    files = {}
    for name in changed:
        target = staged / "files" / name
        target.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(directory / name, target)
        files[name] = file_digest(target)
    (staged / "record.json").write_text(json.dumps({"status": status, "files": files}, sort_keys=True, indent=1))
    try:
        staged.rename(entry)
    except OSError:
        shutil.rmtree(staged)
        if not entry.is_dir():
            raise


def main():
    parser = Arguments(usage="stored-run.py STORE [--key TEXT]... [--input PATH]... [--status N]... [--reads] "
                             "--capture DIR --log FILE -- COMMAND...")
    if "--" not in sys.argv:
        parser.error("missing -- before the command")
    separator = sys.argv.index("--")
    parser.add_argument("store")
    parser.add_argument("--key", action="append", default=[])
    parser.add_argument("--input", action="append", default=[], type=Path)
    parser.add_argument("--status", action="append", default=[0], type=int)
    parser.add_argument("--reads", action="store_true")
    parser.add_argument("--capture", required=True, type=Path)
    parser.add_argument("--log", required=True, type=Path)
    options = parser.parse_args(sys.argv[1:separator])
    command = sys.argv[separator + 1:]
    if not command:
        parser.error("missing command")
    if not options.log.resolve().is_relative_to(options.capture.resolve()):
        parser.error("the log must be inside the captured directory")
    try:
        arguments = [argument.replace(str(options.capture), "<capture>") for argument in command[1:]]
        key = hashlib.sha256(json.dumps([
            file_digest(__file__), options.key, arguments, [input_digest(path) for path in options.input],
            environment(),
        ]).encode()).hexdigest()
        entry = Path(options.store) / "run" / key[:2] / key
        if entry.is_dir():
            return restore(entry, options.capture)
        before = snapshot(options.capture)
        with tempfile.TemporaryDirectory() as directory:
            lists = Path(directory) / "reads.d"
            if options.reads:
                command = [argument.replace("<reads>", str(lists)) for argument in command]
            with open(options.log, "wb") as log:
                status = subprocess.call(command, stdout=log, stderr=subprocess.STDOUT)
            if status in options.status and options.reads:
                if not lists.is_file():
                    raise Failure(f"The command wrote no dependency list: {command[0]}")
                if outside := unlisted(lists.read_text(), options.input):
                    raise Failure(f"The command read files that are not among its inputs: {' '.join(outside)}")
        if status in options.status:
            after = snapshot(options.capture)
            save(entry, options.capture, sorted(name for name in after if before.get(name) != after[name]), status)
        return status if status >= 0 else 128 - status
    except Failure as failure:
        print(failure, file=sys.stderr)
    except Exception:
        traceback.print_exc()
    return OWN_FAILURE


if __name__ == "__main__":
    sys.exit(main())
