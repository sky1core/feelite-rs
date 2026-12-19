#!/bin/sh
# SPDX-License-Identifier: Apache-2.0
set -eu
root=$(CDPATH='' cd -- "$(dirname -- "$0")/.." && pwd)
. "$root/verification/tool-versions.env"
verus=${VERUS:-verus}
module=${1:-}
filter=${2:-}
crate=${3:-feelite_decnum}
case "$crate" in
    feelite_decnum) source="$root/decnum/src/lib.rs";;
    feelite) source="$root/core/src/lib.rs";;
    *) printf '%s\n' "Unsupported Verus crate: $crate" >&2; exit 2;;
esac
case "$verus" in
    /*) ;;
    *) verus=$(command -v "$verus");;
esac
out=${FEEL_GATE_OUT:-$(mktemp -d)}
if [ "$crate" = feelite ]; then out="$out/verus-core"; fi
mkdir -p -- "$out"
out=$(CDPATH='' cd -- "$out" && pwd)
if [ "$crate" = feelite ]; then
    if ! (cd "$root" && cargo build --locked --offline --manifest-path "$root/Cargo.toml" \
        --target-dir "$out/dependencies" -p feelite --lib --message-format=json-render-diagnostics) \
        >"$out/artifacts.jsonl" 2>"$out/dependencies.log"; then
        cat "$out/dependencies.log" >&2
        exit 1
    fi
    python3 - "$out/artifacts.jsonl" >"$out/dependencies.args" <<'PYTHON'
import json
from pathlib import Path
import sys

libraries = {"feelite_decnum", "unicode_ident", "unicode_normalization"}
with open(sys.argv[1]) as artifacts:
    paths = [(msg["target"]["name"], Path(path)) for msg in map(json.loads, artifacts)
             if msg["reason"] == "compiler-artifact" and msg["target"]["name"] in libraries
             for path in msg["filenames"] if path.endswith(".rlib")]
if sorted(name for name, _ in paths) != sorted(libraries):
    raise SystemExit("expected exactly one Cargo library for each Verus dependency")
for name, path in paths:
    print("--extern", f"{name}={path}", sep="\n")
for parent in sorted({path.parent for _, path in paths}):
    print("-L", f"dependency={parent}", sep="\n")
PYTHON
fi
run_verus() {
    if [ "$crate" = feelite ]; then
        while IFS= read -r arg; do
            set -- "$@" "$arg"
        done <"$out/dependencies.args"
    fi
    "$verus" --crate-name "$crate" --crate-type lib --edition=2024 --no-cheating "$@" "$source"
}
case "$module:$filter" in
    :) set -- ;;
    :*) printf '%s\n' 'A Verus function filter requires MODULE' >&2; exit 2;;
    *:) set -- --verify-module "$module";;
    *) set -- --verify-only-module "$module" --verify-function "$filter";;
esac
cd "$out"
run_verus --num-threads 2 --output-json --log vir-simple --emit=dep-info=deps.d "$@" \
    >verus.json 2>verus.log || {
    cat verus.log >&2
    exit 1
}
cat verus.log
run_verus -Zunpretty=expanded >expanded.rs 2>expanded.log || {
    cat expanded.log >&2
    exit 1
}
run_verus -Zunpretty=hir-tree >hir.txt 2>hir.log || {
    cat hir.log >&2
    exit 1
}
python3 "$root/verification/verus_check.py" "$out" "$VERUS_VERSION" "$module" "$crate"
