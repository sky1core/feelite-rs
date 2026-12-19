# SPDX-License-Identifier: Apache-2.0
import hashlib
from pathlib import Path
import subprocess


def main():
    root = Path(__file__).resolve().parent.parent
    listing = subprocess.run(
        ["git", "ls-files", "--full-name", "-z"],
        cwd=root, capture_output=True, check=True,
    ).stdout.decode()
    names = sorted(set(listing.split("\0")) - {"", "SHA256SUMS"})
    (root / "SHA256SUMS").write_text("".join(
        f"{hashlib.sha256((root / name).read_bytes()).hexdigest()}  {name}\n" for name in names
    ))
    print(f"SHA256SUMS: {len(names)} tracked files")


if __name__ == "__main__":
    main()
