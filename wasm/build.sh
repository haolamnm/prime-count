#!/bin/sh
set -eu

ROOT="$(CDPATH= cd -- "$(dirname -- "$0")/.." && pwd)"
OUT="$ROOT/wasm/bin"
mkdir -p "$OUT"

export PATH="$HOME/.blood/bin:/opt/homebrew/opt/llvm/bin:/opt/homebrew/bin:$PATH"
CLANG="${BLOOD_CC:-$(command -v clang-20 || command -v /opt/homebrew/opt/llvm/bin/clang || command -v clang)}"

(cd "$ROOT" && blood build . --target wasm32-unknown-unknown --emit cdylib --opt 3 -o "$OUT/blood-stock.wasm")
"$ROOT/scripts/build-wasm.sh" "$OUT/blood-slim.wasm"

"$CLANG" --target=wasm32-unknown-unknown -O3 -nostdlib \
  -Wl,--no-entry -Wl,--gc-sections -Wl,--export=solve -Wl,--strip-all \
  -Wl,--stack-first -Wl,-z,stack-size=61440 -Wl,--initial-memory=65536 -Wl,--max-memory=65536 \
  "$ROOT/wasm/c/solve.c" -o "$OUT/c-slim.wasm"

rustc --target wasm32-unknown-unknown --crate-type cdylib -C opt-level=3 -C lto=fat \
  -C link-arg=--no-entry -C link-arg=--gc-sections -C link-arg=--export=solve -C link-arg=--strip-all \
  -C link-arg=--stack-first -C link-arg=-z -C link-arg=stack-size=61440 \
  -C link-arg=--initial-memory=65536 -C link-arg=--max-memory=65536 \
  "$ROOT/wasm/rust/solve.rs" -o "$OUT/rust-slim.wasm"

ls -lh "$OUT"/*.wasm
