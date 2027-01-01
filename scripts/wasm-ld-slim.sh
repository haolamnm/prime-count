#!/bin/sh
set -eu

WASM_LD="${WASM_LD:-$(command -v wasm-ld-20 || command -v wasm-ld || true)}"
LLVM_NM="${LLVM_NM:-$(command -v llvm-nm-20 || command -v llvm-nm || command -v /opt/homebrew/opt/llvm/bin/llvm-nm || true)}"
LLVM_DIS="${LLVM_DIS:-$(command -v llvm-dis-20 || command -v llvm-dis || command -v /opt/homebrew/opt/llvm/bin/llvm-dis || true)}"
LLVM_AS="${LLVM_AS:-$(command -v llvm-as-20 || command -v llvm-as || command -v /opt/homebrew/opt/llvm/bin/llvm-as || true)}"
STACK_SIZE="${WASM_STACK_SIZE:-61440}"
MEM_SIZE="${WASM_MEM_SIZE:-65536}"

if [ -z "$WASM_LD" ] || [ -z "$LLVM_NM" ]; then
  echo "error: wasm-ld and llvm-nm are required" >&2
  exit 1
fi

out=""
rsp=""
prev=""
for a in "$@"; do
  if [ "$prev" = "-o" ]; then
    out="$a"
    prev=""
    continue
  fi
  case "$a" in
    -o) prev="-o" ;;
    @*) rsp="${a#@}" ;;
  esac
done

solve_obj=""
for obj in $(cat "$rsp"); do
  if "$LLVM_NM" "$obj" 2>/dev/null | grep -q " T solve$"; then
    solve_obj="$obj"
    break
  fi
done

if [ -z "$solve_obj" ]; then
  echo "error: could not find object defining solve" >&2
  exit 1
fi

link_obj="$solve_obj"
tmp_bc=""
if [ -n "$LLVM_DIS" ] && [ -n "$LLVM_AS" ] && "$LLVM_NM" "$solve_obj" 2>/dev/null | grep -q " U __blood_export_enter$"; then
  tmp_bc="${out}.slim.bc"
  "$LLVM_DIS" "$solve_obj" -o - | python3 -c '
import re, sys
ir = sys.stdin.read()
m = re.search(r"define\s+[^\n]*@(\"blood\$[^\"]*\.solve\$[^\"]*\")\s*\(", ir)
if not m:
    sys.exit("error: pure blood solve body not found")
sym = m.group(1)
# Remove the arena export wrapper @solve and expose the pure Blood solve body directly as @solve.
ir = re.sub(r"\ndefine\s+[^\n]*@solve\([^)]*\)[^{]*\{.*?\n\}\n", "\n", ir, count=1, flags=re.S)
ir = re.sub(r"define\s+[^\n]*@" + re.escape(sym), "define noundef i64 @solve", ir, count=1)
ir = re.sub(r"\n(?:declare|@__blood_|@llvm\.used)[^\n]*", "", ir)
ir = re.sub(r"\n\^\d+\s*=[^\n]*", "", ir)
ir = re.sub(r"\nflags:[^\n]*", "", ir)
ir = re.sub(r"\nblockcount:[^\n]*", "", ir)
ir = re.sub(r"\s*!guid\s*!\d+", "", ir)
sys.stdout.write(ir)
' | "$LLVM_AS" -o "$tmp_bc"
  link_obj="$tmp_bc"
fi

rc=0
"$WASM_LD" \
  "$link_obj" \
  -o "$out" \
  --no-entry \
  --gc-sections \
  --export=solve \
  --strip-all \
  --lto-O3 \
  -O3 \
  --stack-first \
  -z "stack-size=$STACK_SIZE" \
  --initial-memory="$MEM_SIZE" \
  --max-memory="$MEM_SIZE" || rc=$?

if [ -n "$tmp_bc" ]; then
  rm -f "$tmp_bc"
fi
exit $rc
