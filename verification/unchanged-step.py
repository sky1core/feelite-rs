# SPDX-License-Identifier: Apache-2.0
import hashlib
import json
import os
import re
import subprocess
import sys
import tempfile
import time
from pathlib import Path

USAGE = "usage: unchanged-step.py STORE NAME [--reads] INPUT... -- COMMAND..."


def files(path):
    if path.is_file():
        return [path]
    if not path.is_dir():
        sys.exit(f"Missing step input: {path}")
    return sorted(Path(directory) / name for directory, _, names in os.walk(path) for name in names)


def environment():
    variables = sorted((name, value) for name, value in os.environ.items()
                       if name.startswith(("CARGO", "RUST", "CLIPPY", "KANI", "VERUS"))
                       and name not in ("CARGO_TARGET_DIR", "KANI_JOBS"))
    versions = [subprocess.run(command, check=True, capture_output=True, text=True).stdout
                for command in (["rustc", "-Vv"], ["cargo", "-V"])]
    home = Path(os.environ.get("CARGO_HOME") or Path.home() / ".cargo")
    above = [Path.cwd(), *Path.cwd().parents]
    candidates = [directory / ".cargo" / name for directory in above for name in ("config", "config.toml")]
    candidates += [home / "config", home / "config.toml"]
    candidates += [directory / name for directory in above for name in ("clippy.toml", ".clippy.toml")]
    settings = [(str(path.relative_to(Path.cwd()) if path.is_relative_to(Path.cwd()) else path),
                 hashlib.sha256(path.read_bytes()).hexdigest()) for path in candidates if path.is_file()]
    return [variables, versions, settings]


def outside(lists, inputs):
    root = Path.cwd().resolve()
    sources = {(root / path.replace("\\ ", " ")).resolve()
               for rule in re.findall(r"^[^#\n].*?:(?: (.+))?$", lists, re.M)
               for path in re.split(r"(?<!\\) ", rule) if path}
    if not sources:
        sys.exit("The command listed no source file in FEEL_STEP_READS")
    inputs = [(root / item).resolve() for item in inputs]
    return sorted(str(source.relative_to(root)) for source in sources if source.is_relative_to(root)
                  and not any(item == source or item in source.parents for item in inputs))


def main():
    arguments = sys.argv[1:]
    if "--" not in arguments or arguments.index("--") < 3 or arguments[-1] == "--":
        sys.exit(USAGE)
    separator = arguments.index("--")
    store, name, inputs, command = arguments[0], arguments[1], arguments[2:separator], arguments[separator + 1:]
    reads = inputs[:1] == ["--reads"]
    inputs = inputs[reads:]
    if not store:
        sys.exit(subprocess.call(command))
    digest = hashlib.sha256(json.dumps([name, command, environment()]).encode())
    digest.update(hashlib.sha256(Path(__file__).read_bytes()).digest())
    for path in sorted(file for item in inputs for file in files(Path(item))):
        digest.update(f"{path}\0".encode() + hashlib.sha256(path.read_bytes()).digest())
    record = Path(store) / "step" / f"{digest.hexdigest()}.json"
    if record.is_file():
        print(f"REUSED {name} inputs unchanged since {json.loads(record.read_text())['passed']}", flush=True)
        return
    with tempfile.TemporaryDirectory() as directory:
        lists = Path(directory) / "reads"
        lists.touch()
        status = subprocess.call(command, env={**os.environ, "FEEL_STEP_READS": str(lists)} if reads else None)
        if status != 0:
            sys.exit(status if status > 0 else 128 - status)
        if reads and (unlisted := outside(lists.read_text(), inputs)):
            sys.exit(f"{name} read files that are not among its inputs: {' '.join(unlisted)}")
    record.parent.mkdir(parents=True, exist_ok=True)
    staged = record.with_suffix(f".{os.getpid()}")
    staged.write_text(json.dumps({"name": name, "command": command, "inputs": inputs,
                                  "passed": time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime())}))
    staged.replace(record)


if __name__ == "__main__":
    main()
