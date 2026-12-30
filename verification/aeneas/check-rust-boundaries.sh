#!/usr/bin/env bash
set -euo pipefail

fail() { printf "%s\n" "$*" >&2; exit 1; }
[[ $# == 2 ]] || fail "usage: $0 PRODUCT_CHECKOUT OUTPUT_DIR"
here=$(CDPATH='' cd -- "$(dirname -- "$0")" && pwd) || fail 'Cannot resolve the script directory'
source=$(CDPATH='' cd -- "$1" && pwd) || fail 'Cannot find the product checkout'
mkdir -p "$2" || fail 'Cannot create output directory'
out=$(CDPATH='' cd -- "$2" && pwd) || fail 'Cannot resolve the output directory'
entries="$(ls -A "$out")" || fail 'Cannot list the output directory'
[[ -z "$entries" ]] || fail 'Expected an empty output directory'
sha() { if command -v sha256sum >/dev/null; then sha256sum "$@"; else shasum -a 256 "$@"; fi; }
sums="$out/product-sources.sha256"
python3 "$here/model-sources.py" rows >"$sums" || fail 'Cannot list the product sources of the manifest'
(cd "$source" && sha -c "$sums" >"$out/source-check.log") ||
    fail "Source checksum mismatch; see $out/source-check.log"
: "${RUSTC_BIN:?set pinned rustc, not a rustup shim}"
if [[ "$RUSTC_BIN" != /* ]]; then RUSTC_BIN="$PWD/$RUSTC_BIN"; fi
export PATH="$(dirname "$RUSTC_BIN"):$PATH"
unset RUSTUP_TOOLCHAIN
"$RUSTC_BIN" -vV >"$out/rust.version" || fail 'Cannot read Rust compiler version'
grep -Fx 'commit-hash: 739adecd444342128b4ef32cbbd8352856cb1651' "$out/rust.version" >/dev/null ||
    fail 'Rust compiler commit does not match'
product_probe() (
    name="$1" crate="$2" entry="$3" fixture="$4" fixture_env="$5" data_prefix="$6"
    source_file="$7" checker="$8"
    out="$out/$name"
    mkdir -p "$out" || fail 'Cannot create probe directory'
    work=$(mktemp -d) || fail 'Cannot create probe temporary directory'
    trap 'rm -rf -- "$work"' EXIT
    cd "$source" || fail 'Cannot enter original checkout'
    cp -a Cargo.toml Cargo.lock rust-toolchain.toml core decnum "$work" || fail 'Cannot copy pinned product files'
    cd "$work" || fail 'Cannot enter temporary product copy'
    sha -c "$sums" >"$out/source-copy-check.log" || fail "Probe source checksum mismatch: $name"
    cp "$source_file" "$out/reference.rs" || fail 'Cannot preserve the reference source'
    printf '\n#[cfg(test)]\ninclude!(env!("%s"));\n' "$fixture_env" >>"$source_file" || fail 'Cannot append the isolated test entry'
    bytes=$(wc -c <"$out/reference.rs" | tr -d ' ') || fail 'Cannot determine reference source size'
    cmp "$out/reference.rs" <(head -c "$bytes" "$source_file") || fail "Probe would change product source: $source_file"
    export "$fixture_env=$here/$fixture" "${data_prefix}_CASES=$out/cases.tsv" "${data_prefix}_RESULT=$out/result.tsv"
    export CARGO_TARGET_DIR="$out/target"
    python3 "$here/$checker" generate "$out/cases.tsv" || fail "Cannot generate boundary cases: $name"
    cargo test --quiet --locked --offline -p "$crate" --lib "$entry" >"$out/rust.log" 2>&1 || {
        cat "$out/rust.log" >&2; exit 1;
    }
    python3 "$here/$checker" check "$out/cases.tsv" "$out/result.tsv" || fail "Boundary comparison failed: $name"
)
scale() {
    product_probe scale feelite-decnum decimal_scale_boundary scale-boundary.rs FEEL_SCALE_PROBE \
        FEEL_SCALE decnum/src/lib.rs check-scale-boundary.py
}
comparison() {
    product_probe comparison feelite number_comparison_boundary number-comparison-boundary.rs \
        FEEL_CMP_PROBE FEEL_CMP core/src/number.rs check-number-comparison-boundary.py
}
abs_diff() (
out="$out/abs_diff"
mkdir -p "$out" || fail 'Cannot create abs_diff probe directory'
"$RUSTC_BIN" --edition=2024 "$here/abs-diff-boundary.rs" -o "$out/rust-abs-diff" || fail 'Cannot build abs_diff probe'
python3 - "$out" <<'PY' || fail 'abs_diff boundary comparison failed'
import hashlib
from pathlib import Path
import random
import subprocess
import sys

out = Path(sys.argv[1])
m, M = -(2**63), 2**63 - 1
edges = {m,m+1,m+2,M-2,M-1,M,-1,0,1,-77,77,-78,78}
for k in range(63):
    edges.update({2**k - 1, 2**k, 2**k + 1, -2**k - 1, -2**k, -2**k + 1})
pairs = {(a,b) for a in edges for b in edges}
rng = random.Random(0x4475)
pairs.update((rng.randint(m,M), rng.randint(m,M)) for _ in range(2048))
cases = sorted(pairs)
raw = "".join(f"{a}\t{b}\n" for a,b in cases).encode()
observed = subprocess.run([out/"rust-abs-diff"], input=raw, capture_output=True, check=True).stdout
expected = "".join(f"{a}\t{b}\t{abs(a-b)}\n" for a,b in cases).encode()
if observed != expected:
    raise SystemExit("abs_diff output differs from the independent expected result")
(out/"cases.tsv").write_bytes(raw)
(out/"result.tsv").write_bytes(observed)
print(f"abs_diff={len(cases)} mismatches=0")
print(f"fixture_sha256={hashlib.sha256(raw).hexdigest()}")
print(f"result_sha256={hashlib.sha256(observed).hexdigest()}")
PY
)
for probe in scale comparison abs_diff; do
    { grep -Fx 'commit-hash: 739adecd444342128b4ef32cbbd8352856cb1651' "$out/rust.version" || fail 'Rust compiler commit does not match';
      "$probe" || fail "Rust boundary probe failed: $probe"; } | tee "$out/$probe.log" ||
        fail "Cannot verify the Rust boundary probe: $probe"
    case "$probe" in
        scale) expected=ScaleBoundaryResult.txt ;;
        comparison) expected=NumberComparisonBoundaryResult.txt ;;
        abs_diff) expected=AbsDiffBoundaryResult.txt ;;
    esac
    diff -u "$here/$expected" "$out/$probe.log" || fail "Rust boundary snapshot mismatch: $probe"
done
