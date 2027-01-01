#!/bin/sh
set -eu

ROOT="$(CDPATH= cd -- "$(dirname -- "$0")/.." && pwd)"
OUT="${1:-$ROOT/solver.wasm}"
TMP="${OUT}.linked.wasm"

export PATH="$HOME/.blood/bin:/opt/homebrew/opt/llvm/bin:/opt/homebrew/bin:$PATH"
BLOOD_CC="${BLOOD_CC:-$(command -v clang-20 || command -v /opt/homebrew/opt/llvm/bin/clang || command -v clang)}"
export BLOOD_CC
export BLOOD_WASM_LD="$ROOT/scripts/wasm-ld-slim.sh"

cd "$ROOT"
blood build . --target wasm32-unknown-unknown --emit cdylib --opt 3 -o "$TMP"

python3 - "$TMP" "$OUT" << 'EOF'
import sys

def uleb(b, pos):
    val = shift = 0
    while True:
        byte = b[pos]; pos += 1
        val |= (byte & 0x7f) << shift
        if not (byte & 0x80):
            return val, pos
        shift += 7

def enc_uleb(v):
    out = bytearray()
    while True:
        b = v & 0x7f
        v >>= 7
        if v:
            out.append(b | 0x80)
        else:
            out.append(b)
            break
    return bytes(out)

src, dst = sys.argv[1], sys.argv[2]
data = open(src, "rb").read()
out = bytearray(data[:8])
i = 8
while i < len(data):
    sid = data[i]; i += 1
    size, i = uleb(data, i)
    sec = data[i:i + size]; i += size
    if sid == 4:
        continue
    if sid == 7:
        cnt, p = uleb(sec, 0)
        kept = []
        for _ in range(cnt):
            nlen, p = uleb(sec, p)
            nm = sec[p:p + nlen]; p += nlen
            kind = sec[p]; p += 1
            idx, p = uleb(sec, p)
            if nm == b"solve" or (nm.startswith(b"blood$") and b".solve$" in nm):
                kept.append((b"solve", kind, idx))
        new_sec = bytearray(enc_uleb(len(kept)))
        for nm, kind, idx in kept:
            new_sec.extend(enc_uleb(len(nm)))
            new_sec.extend(nm)
            new_sec.append(kind)
            new_sec.extend(enc_uleb(idx))
        out.append(sid)
        out.extend(enc_uleb(len(new_sec)))
        out.extend(new_sec)
        continue
    out.append(sid)
    out.extend(enc_uleb(len(sec)))
    out.extend(sec)

open(dst, "wb").write(out)
EOF

rm -f "$TMP"
chmod 644 "$OUT"
echo "Built $OUT ($(wc -c < "$OUT" | tr -d ' ') bytes)"
shasum -a 256 "$OUT" 2>/dev/null || sha256sum "$OUT"
