# Methodology

Benchmarks in this repository follow the fairness contract in [`anomalyco/blood-benchmarks`](https://github.com/anomalyco/blood-benchmarks/blob/main/METHODOLOGY.md).

## WebAssembly suite

- All three compiled 1-page solvers ([lib.blood](../lib.blood), [wasm/c/solve.c](../wasm/c/solve.c), [wasm/rust/solve.rs](../wasm/rust/solve.rs)) implement the same Pure-Prime-`S_2` Fused LMO algorithm with 1 page (64 KiB) of linear memory and zero host imports.
- A stock Blood build (`blood build . --target wasm32-unknown-unknown --emit cdylib --opt 3`, 17 pages / 1,088 KiB) is timed alongside the slim 1-page builds to isolate linear-memory instantiation cost.
- [scripts/bench-wasm.go](../scripts/bench-wasm.go) verifies every module on all `2,001` integers `0..=2000` plus boundary inputs (`2309, 2310, 2311, 10^4, 30029..30031, 10^5, 510510, 10^6, 5*10^6, 9999990, 9999991, 9999999, 10^7`), then runs 100 compiler trials and 30 interpreter trials of 16 check calls + 5 timed pairs calling `solve(10_000_000)` in fresh `wazero v1.9.0` instances.

## Native big-`N` suite

- All three generations (`native/v1`, `native/v2`, `native/v3`) are single-threaded, zero-dependency, strict 1:1 ports across Blood (0 `unsafe`), C, and Rust (0 `unsafe`).
- Compiler flags match across languages: `BLOOD_CPU=native` (`--release` and `--release --lto=thin`), `clang -O3 -flto=thin -mcpu=native`, and `rustc -C opt-level=3 -C lto=thin -C target-cpu=native` (tested both with default overflow behavior and with `-C overflow-checks=yes`).
- Every implementation prints `n=<n> pi=<count>`. [scripts/bench-native.py](../scripts/bench-native.py) checks exact parity against both peer binaries and the ground-truth table below across 14 edge inputs (`0` through `123,456,789`) and every timed workload before collecting timings.
- Compiled binaries run in ABBA interleaved order (10 rounds up to `10^11`, 8 rounds at `10^12`, 6 rounds at `10^13`, 4 rounds at `10^14`, 3 rounds at `10^15`). Peak RSS is captured separately via `/usr/bin/time -l`.

## Verified ground-truth values

| `n` | `pi(n)` |
| ---: | ---: |
| `0`, `1`, `2` | `0`, `0`, `1` |
| `10`, `100`, `10^3` | `4`, `25`, `168` |
| `10^4`, `10^5`, `10^6` | `1,229`, `9,592`, `78,498` |
| `9,999,990`, `9,999,991`, `10^7` | `664,578`, `664,579`, `664,579` |
| `10^8`, `123,456,789` | `5,761,455`, `7,027,260` |
| `10^9` | `50,847,534` |
| `10^10` | `455,052,511` |
| `10^11` | `4,118,054,813` |
| `10^12` | `37,607,912,018` |
| `10^13` | `346,065,536,839` |
| `10^14` | `3,204,941,750,802` |
| `10^15` | `29,844,570,422,669` |

## Known confounders

- Unlike `fibonacci` (which hashes big-integer outputs with SHA-256), `prime-count` outputs a single 64-bit integer, so there is no stdlib crypto confounder between Blood, C, and Rust.
- Native and local Wasm runs were captured on an interactive `Apple M5` macOS workstation without CPU pinning or frequency locking. Differences under 5% fall within host noise.
- The live `#1` (`0.152004 ms`) and `#2` (`11.014177 ms`) Made with Blood scores come from Made with Blood's shared Linux x64 runner, which is different hardware from the local `Apple M5` arm64 host.
