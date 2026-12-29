# SPDX-License-Identifier: Apache-2.0
import hashlib
from pathlib import Path
import re
import sys

HERE = Path(__file__).resolve().parent
PRODUCT = re.compile(r"[0-9a-f]{64}  (Cargo\.lock|Cargo\.toml|rust-toolchain\.toml|core/.*|decnum/.*)")
OTHER_TARGETS = re.compile(r"[0-9a-f]{64}  (core|decnum)/(tests|examples)/.*")
EXTRACTED_FROM = HERE / "extracted-models.source"
HAND_COMPARED = HERE / "hand-compared.sha256"


def manifest():
    return (HERE.parent.parent / "SHA256SUMS").read_text().splitlines()


def product_rows():
    rows = [row for row in manifest() if PRODUCT.fullmatch(row)]
    if not rows:
        sys.exit("SHA256SUMS lists no product source")
    return "".join(row + "\n" for row in rows)


def extraction_rows():
    return [row for row in product_rows().splitlines() if not OTHER_TARGETS.fullmatch(row)]


def extraction_inputs():
    names = [row[66:].split("/") for row in extraction_rows()]
    return sorted({"/".join(name[:2]) for name in names})


def digest():
    return hashlib.sha256("".join(row + "\n" for row in extraction_rows()).encode()).hexdigest() + "\n"


def check():
    if EXTRACTED_FROM.read_text() != digest():
        sys.exit(
            "The product files outside the test and example directories differ from those the extracted models "
            "were last compared with: "
            "run verification/aeneas/regenerate-and-compare.sh with --update"
        )
    changed = [row.split("  ", 1)[1] for row in HAND_COMPARED.read_text().splitlines()
               if row not in manifest()]
    if changed:
        sys.exit(
            f"Changed since a hand-written model was compared with it: {changed!r}; "
            "compare the model again, then replace the row in hand-compared.sha256"
        )
    print("Model sources: extraction record and hand-compared files match SHA256SUMS")


def main():
    command = sys.argv[1:]
    if command == ["rows"]:
        sys.stdout.write(product_rows())
    elif command == ["inputs"]:
        sys.stdout.write("".join(item + "\n" for item in extraction_inputs()))
    elif command == ["record"]:
        EXTRACTED_FROM.write_text(digest())
    elif command == ["check"]:
        check()
    else:
        sys.exit("usage: model-sources.py rows|inputs|record|check")


if __name__ == "__main__":
    main()
