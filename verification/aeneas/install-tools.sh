#!/usr/bin/env bash
set -euo pipefail

[[ $# == 1 ]] || { echo "usage: $0 TOOLS_DIR" >&2; exit 1; }
here="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
. "$here/../tool-versions.env"
case "$(uname -s):$(uname -m)" in
    Linux:x86_64)
        platform=linux-x86_64 lean_platform=linux rust_target=x86_64-unknown-linux-gnu
        lean_sha=$LEAN_LINUX_X86_64_SHA256 aeneas_sha=$AENEAS_LINUX_X86_64_SHA256 ;;
    Linux:aarch64|Linux:arm64)
        platform=linux-aarch64 lean_platform=linux_aarch64 rust_target=aarch64-unknown-linux-gnu
        lean_sha=$LEAN_LINUX_AARCH64_SHA256 aeneas_sha=$AENEAS_LINUX_AARCH64_SHA256 ;;
    Darwin:arm64)
        platform=macos-aarch64 lean_platform=darwin_aarch64 rust_target=aarch64-apple-darwin
        lean_sha=$LEAN_MACOS_AARCH64_SHA256 aeneas_sha=$AENEAS_MACOS_AARCH64_SHA256 ;;
    *) echo "Unsupported platform: $(uname -s) $(uname -m); use Linux x86_64, Linux aarch64, or macOS arm64" >&2; exit 1 ;;
esac

mkdir -p "$1"
tools="$(cd "$1" && pwd)"
stage="$(mktemp -d "$tools/.install.XXXXXXXX")"
trap 'rm -rf -- "$stage"' EXIT
sha() { if command -v sha256sum >/dev/null; then sha256sum "$@"; else shasum -a 256 "$@"; fi; }

download() {
    local url="$1" archive="$2" expected="$3"
    curl --fail --location --proto '=https' --proto-redir '=https' --output "$stage/$archive" "$url"
    (cd "$stage" && printf '%s  %s\n' "$expected" "$archive" | sha -c -)
}

unpack() {
    local archive="$1" destination="$2"
    mkdir -p "$destination"
    if [[ "$archive" == *.tar.zst ]]; then
        zstd -dc "$stage/$archive" | tar -xf - -C "$destination"
    else
        tar -xzf "$stage/$archive" -C "$destination"
    fi
}

lean="$tools/lean-$LEAN_VERSION-$lean_platform"
if [[ ! -d "$lean" ]]; then
    archive="lean-$LEAN_VERSION-$lean_platform.tar.zst"
    download "https://github.com/leanprover/lean4/releases/download/v$LEAN_VERSION/$archive" "$archive" "$lean_sha"
    unpack "$archive" "$stage/lean"
    mv "$stage/lean/lean-$LEAN_VERSION-$lean_platform" "$lean"
    rm "$stage/$archive"
fi

aeneas="$tools/aeneas-$AENEAS_RELEASE-$platform"
if [[ ! -d "$aeneas" ]]; then
    archive="aeneas-$platform.tar.gz"
    download "https://github.com/AeneasVerif/aeneas/releases/download/$AENEAS_RELEASE/$archive" "$archive" "$aeneas_sha"
    unpack "$archive" "$stage/aeneas/release"
    mkdir "$stage/aeneas/checkout"
    git -C "$stage/aeneas/checkout" init -q --template=
    git -C "$stage/aeneas/checkout" remote add origin https://github.com/AeneasVerif/aeneas.git
    git -C "$stage/aeneas/checkout" fetch --depth 1 --no-tags origin "$AENEAS_COMMIT"
    git -C "$stage/aeneas/checkout" checkout --detach FETCH_HEAD
    mv "$stage/aeneas/release/backends/lean/.lake" "$stage/aeneas/checkout/backends/lean/.lake"
    rm "$stage/$archive"
fi

export RUSTUP_HOME="$tools/rustup"
toolchain="$RUST_NIGHTLY-$rust_target"
if [[ ! -d "$RUSTUP_HOME/toolchains/$toolchain" ]]; then
    rustup toolchain install "$toolchain" --profile minimal --component rustc-dev --component llvm-tools \
        --component rust-src --target "$rust_target"
fi
rustc="$(rustup which --toolchain "$toolchain" rustc)"
rustbin="$(dirname "$rustc")"
export PATH="$lean/bin:$rustbin:$PATH"

if [[ ! -d "$aeneas" ]]; then
    (
        cd "$stage/aeneas/checkout/backends/lean"
        unset LEAN_PATH
        lake exe cache get
        lake build --no-build Aeneas
    )
    mv "$stage/aeneas" "$aeneas"
fi

python3 - "$stage/env.sh" "$aeneas" "$lean" "$rustc" "$RUSTUP_HOME" <<'PYENV'
from pathlib import Path
from shlex import quote
import sys

out, aeneas, lean, rustc, rustup = map(Path, sys.argv[1:])
values = {
    "AENEAS_LEAN_BACKEND": aeneas / "checkout/backends/lean",
    "AENEAS_BIN": aeneas / "release/aeneas",
    "CHARON_BIN": aeneas / "release/charon",
    "RUSTC_BIN": rustc,
    "RUSTUP_HOME": rustup,
}
out.write_text("".join(f"export {name}={quote(str(value))}\n" for name, value in values.items())
               + f"export PATH={quote(str(lean / 'bin'))}:{quote(str(rustc.parent))}:\"$PATH\"\n")
PYENV
mv -f "$stage/env.sh" "$tools/env.sh"
printf 'Installed pinned tools. Source %s/env.sh\n' "$tools"
