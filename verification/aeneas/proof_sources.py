# SPDX-License-Identifier: Apache-2.0
from functools import lru_cache
from pathlib import Path
import sys

REGISTRY = "extracted-paths.txt"
DIRECTORY = "extracted"


@lru_cache(maxsize=None)
def registered(root):
    registry = Path(root) / REGISTRY
    return frozenset(registry.read_text().splitlines()) if registry.is_file() else frozenset()


def source_path(root, relative):
    root, relative = Path(root), Path(relative)
    name = relative.as_posix()
    paths = registered(root)
    return (root / DIRECTORY if name in paths or any(path.startswith(name + "/") for path in paths) else root) / relative


def extracted_files(root):
    root = Path(root)
    want = frozenset((root / REGISTRY).read_text().splitlines())
    directory = root / DIRECTORY
    actual = {p.relative_to(directory).as_posix() for p in directory.rglob("*") if p.is_file()}
    if want != actual:
        raise ValueError(f"Extracted sources differ: missing {sorted(want - actual)}, "
                         f"extra {sorted(actual - want)}")
    return frozenset((directory / name).resolve() for name in want)


if __name__ == "__main__":
    if len(sys.argv) == 4 and sys.argv[1] == "path":
        print(source_path(sys.argv[2], sys.argv[3]))
    elif len(sys.argv) == 3 and sys.argv[1] == "check":
        extracted_files(sys.argv[2])
    else:
        sys.exit("usage: proof_sources.py path ROOT RELATIVE | check ROOT")
