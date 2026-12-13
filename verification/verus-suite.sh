#!/bin/sh
# SPDX-License-Identifier: Apache-2.0
set -eu
root=$(CDPATH='' cd -- "$(dirname -- "$0")/.." && pwd)
. "$root/verification/tool-versions.env"
verus=${VERUS:-verus}
module=${1:-}
filter=${2:-}
case "$verus" in
    /*) ;;
    *) verus=$(command -v "$verus");;
esac
out=${FEEL_GATE_OUT:-$(mktemp -d)}
mkdir -p -- "$out"
out=$(CDPATH='' cd -- "$out" && pwd)
case "$module:$filter" in
    :) set -- ;;
    :*) printf '%s\n' 'A Verus function filter requires MODULE' >&2; exit 2;;
    *:) set -- --verify-module "$module";;
    *) set -- --verify-only-module "$module" --verify-function "$filter";;
esac
cd "$out"
"$verus" --crate-name feelite_decnum --crate-type lib --edition=2024 --no-cheating --num-threads 2 \
    --output-json --log vir-simple --emit=dep-info=deps.d "$@" "$root/decnum/src/lib.rs" \
    >verus.json 2>verus.log || {
    cat verus.log >&2
    exit 1
}
cat verus.log
"$verus" --crate-name feelite_decnum --crate-type lib --edition=2024 --no-cheating \
    -Zunpretty=expanded "$root/decnum/src/lib.rs" >expanded.rs 2>expanded.log || {
    cat expanded.log >&2
    exit 1
}
"$verus" --crate-name feelite_decnum --crate-type lib --edition=2024 --no-cheating \
    -Zunpretty=hir-tree "$root/decnum/src/lib.rs" >hir.txt 2>hir.log || {
    cat hir.log >&2
    exit 1
}
python3 "$root/verification/verus_check.py" "$out" "$VERUS_VERSION" "$module"
