#!/bin/sh
# SPDX-License-Identifier: Apache-2.0
set -eu
root=$(CDPATH='' cd -- "$(dirname -- "$0")/.." && pwd)
. "$root/verification/tool-versions.env"
kani=${KANI:-kani}
case "$kani" in
    /*) ;;
    *) kani=$(command -v "$kani");;
esac
version=$("$kani" --version)
case "$version" in
    "Kani Rust Verifier $KANI_VERSION (standalone)"*)
        export RUSTUP_TOOLCHAIN=nightly-2026-08-21;;
    "cargo-kani $KANI_VERSION" | "kani $KANI_VERSION") ;;
    *) printf '%s\n' "Expected Kani $KANI_VERSION: $version" >&2; exit 2;;
esac
out=${FEEL_GATE_OUT:-$(mktemp -d)}
mkdir -p -- "$out"
cd "$out"
if ! RUSTFLAGS="${RUSTFLAGS:+$RUSTFLAGS }--edition=2024 --check-cfg=cfg(verus_keep_ghost) --check-cfg=cfg(test)" \
    "$kani" "$root/decnum/src/lib.rs" -Z stubbing --output-format terse -j 2 "$@" >kani.log 2>&1; then
    cat kani.log >&2
    exit 1
fi
cat kani.log
if [ "$#" -eq 0 ]; then
    python3 "$root/verification/kani-covers.py" decnum kani.log

    core_version=$(cargo kani --version)
    case "$core_version" in
        "Kani Rust Verifier $KANI_VERSION (cargo plugin)"* | "cargo-kani $KANI_VERSION") ;;
        *) printf '%s\n' "Expected Cargo Kani $KANI_VERSION: $core_version" >&2; exit 2;;
    esac
    out=$(pwd)
    if ! (cd "$root" && cargo kani -p feelite -Z stubbing \
        --harness fixed_numeric_text_kani --harness configured_limits_kani \
        --harness decimal_text_cap_kani --harness number_string_cap_kani \
        --harness number_comparison_kani --harness number_equality_kani \
        --target-dir "$out/kani-core-target" --output-format terse -j 2) >kani-core.log 2>&1; then
        cat kani-core.log >&2
        exit 1
    fi
    cat kani-core.log
    python3 "$root/verification/kani-covers.py" core kani-core.log
fi
