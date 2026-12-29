# SPDX-License-Identifier: Apache-2.0
import hashlib
import os
from pathlib import Path
import re
import subprocess


def main():
    root = Path(__file__).resolve().parent.parent
    inventory = os.environ.get("FEEL_TRACKED_FILES")
    if inventory:
        raw = Path(inventory).read_bytes()
    else:
        git = subprocess.run(
            ["git", "ls-files", "--full-name", "-z"],
            cwd=root, capture_output=True, check=False,
        )
        if git.returncode or not git.stdout:
            raise SystemExit("Source manifest check requires a checkout or FEEL_TRACKED_FILES")
        raw = git.stdout
    paths = raw.split(b"\0")
    if paths.pop() != b"" or len(paths) != len(set(paths)):
        raise SystemExit("Expected a unique NUL-terminated source inventory")
    expected = {os.fsdecode(path) for path in paths} - {"SHA256SUMS"}
    if not expected:
        raise SystemExit("Empty source inventory")

    entries = {}
    for line in (root / "SHA256SUMS").read_text().splitlines():
        digest, separator, name = line.partition("  ")
        if not separator or not re.fullmatch(r"[0-9a-f]{64}", digest) or name in entries:
            raise SystemExit(f"Invalid or duplicate SHA256SUMS row: {line!r}")
        entries[name] = digest
    registry = root / "verification/aeneas/extracted-paths.txt"
    optional = {f"verification/aeneas/extracted/{name}"
                for name in registry.read_text().splitlines()}
    missing = expected - entries.keys()
    extra = entries.keys() - expected - optional
    if missing or extra:
        raise SystemExit(
            f"Source manifest mismatch: missing={sorted(missing)!r}, unexpected={sorted(extra)!r}"
        )
    for name, digest in entries.items():
        path = Path(name)
        if path.is_absolute() or ".." in path.parts:
            raise SystemExit(f"Invalid source path: {name!r}")
        if hashlib.sha256((root / path).read_bytes()).hexdigest() != digest:
            raise SystemExit(f"Source checksum mismatch: {name!r}")
    print(f"Source manifest: {len(expected)} tracked files and {len(entries.keys() - expected)} registered untracked extracted files")


if __name__ == "__main__":
    main()
