# Architecture

This repo solves exact prime counting `pi(n)` in two regimes: 1-page WebAssembly under `wazero v1` for `n <= 10,000,000`, and single-threaded native arithmetic up to `n = 10^15` (`29,844,570,422,669`).

## 1. WebAssembly (`solve(i64) -> i64`, `n <= 10,000,000`)

The Made with Blood leaderboard checks 16 inputs (including fresh inputs) up to `10,000,000` (`664579`) and scores the median of five timed pairs of fresh `wazero v1` instances on Linux x64.

A standard sieve up to `10,000,000` (`O(n log log n)`) touches millions of bits and allocates multiple megabytes of linear memory, landing around 11 ms per pair under fresh `wazero v1` instantiation. Combinatorial prime counting (`O(n^(2/3) / log^2 n)`) reduces the work at `10^7` by more than 1,000x and fits its entire working state inside a few kilobytes of stack memory.

### Pure-Prime-`S_2` Fused LMO (`lib.blood`)

For `n < 16,384`, [lib.blood](../lib.blood) runs a small odd-only `u64[128]` bitset sieve. For `16,384 <= n <= 10,000,000`, it runs a single-sieve fused Lagarias-Miller-Odlyzko / Deleglise-Rivat pass with base wheel `c = 5` (`M_5 = 2,310`, `phi(2,310) = 480`) and cutoff `y = min(sqrt(n), min(322, max(cbrt(n) + 1, 1.5 * cbrt(n))))`:

- Because `y >= cbrt(n) + 1`, `P_3(n, a) = 0`, so `pi(n) = phi(n, a) + a - 1 - P_2(n, a)`.
- Because `y <= 322 < 17 * 19 = 323`, **no composite squarefree integer `m <= y` can have least prime factor `>= 17`**. In `S_1`, the only composite terms with `lpf(m) > 11` are `13 * 17 = 221`, `13 * 19 = 247`, and `13 * 23 = 299`. In `S_2`, every leaf has `lpf(m) > p >= 13`, so **100% of `S_2` leaves have `m = q` prime (`mu(q) = -1`)**. That removes `lpf[]`, `mu[]`, composite scanning, and sign branches completely.
- One single mod-30 `BitSieve240` bitset (`sieve[256]`, 1 `u64` per 240 integers, ~1 KiB active at `n = 10^7`, pre-initialized from the 77-byte `M_5 = 2,310` wheel) answers `S2_hard`, `S2_easy`, and `P_2` in one forward pass:
  - Pass 1 (`S2_hard`): for each prime `p_i` (`i >= 6`, stopping early once `p_i^2 > max_xm`), answer `xm >= p_i^2` queries via an 8-word 2-level counter (`blk_cnt[32]`) + `i64.popcnt`, then clear odd multiples starting at `p_i^2` (leaving `p_i` set).
  - After Pass 1, because `y >= ceil(cbrt(n)) >= sqrt(max_xm)`, the surviving `1`-bits in `sieve` are exclusively `{1}` and primes in `(11, max_xm]`. Computing a single 129-word `word_pre[]` prefix sum turns every `pi(x)` lookup into 1 array load + 1 hardware `i64.popcnt`.
  - Pass 2 (`S2_easy`): trivial leaves (`xm < p`) collapse in O(1) via one `pi(max(p, y/p, n/p^2))` lookup; remaining `p <= xm < p^2` leaves scan downward and break once `xm >= p^2`.
  - Pass 3 (`P_2`): scans `p_i` from `a + 1` to `b = pi(sqrt(n))` using 32-bit `n32 / p_i` and O(1) `word_pre` + `i64.popcnt`.

### `wazero v1.9.0` 1-page cliff and instruction selection

Profiling `wazero v1.9.0` (`internal/wasm/memory.go` and `wazevo` amd64 backend) explains the Wasm build choices:

- **1 page (64 KiB) beats both 0 pages and 17 pages.** `wazero` allocates `make([]byte, minBytes, capBytes)` on the Go heap on every fresh instantiation. At 1 page (`84,614 B/call`), 26 calls per trial (`16 check + 10 timed`) allocate `2.15 MiB`, staying under Go's initial 4 MiB GC threshold (adding only `+0.83 us` on arm64 / `+13.4 us` on Linux x64 vs 0 pages). At 17 pages (stock Blood's default 1 MiB stack), 26 calls allocate `28 MiB`, triggering Go GC (`0.1836 ms` vs `0.0704 ms` on Apple M5 arm64).
- **Slim 1-page Blood linking (`scripts/wasm-ld-slim.sh`).** For larger `@export("solve")` functions, Blood `0.0.25` emits a pure `nofree norecurse nosync nounwind memory(none)` body (`blood$...solve$...`) behind an arena FFI wrapper (`@solve`). Because all array accesses in `lib.blood` are masked to power-of-two bounds and all arithmetic uses wrapping ops, the inner Blood function has zero `__blood_*` references. `scripts/wasm-ld-slim.sh` strips the unused arena wrapper and links the pure Blood `solve` body with `--stack-first -z stack-size=61440 --initial-memory=65536 --max-memory=65536`, producing a 5,664-byte, 1-page, 0-import module.
- **Division-free inner loops in `wazevo`.** `wazevo` does not strength-reduce `div_u` by constants (always emitting `TEST; JNZ; XOR EDX,EDX; DIV`), and `i32.trunc_f64_u` emits bulky range/trap branches. Instead, `lib.blood` uses verified exact fixed-point reciprocals:
  - `div30(x) = (x * 143165577) >> 32` (exact for all `x <= 306,783,378`)
  - `div2310(x) = (x * 14874346) >> 35` (exact for all `x <= 10,000,000`)
  - `x / p = (x * ceil(2^35 / p)) >> 35` (exact for all `x <= 10,000,000` and all `2 <= p <= 3,471`; note `S = 32` fails at `p = 3,121, x = 1,388,844`)
- **Hardware `POPCNT`.** `wazevo` lowers `i64.popcnt` unconditionally to hardware `POPCNT` (`F3 0F B8`).

## 2. Native big-`N` engines (`10^7` to `10^15`)

All three generations are single-threaded, zero-dependency, strict 1:1 ports across Blood (0 `unsafe`), C, and Rust (0 `unsafe`).

### `native/v1`: Segmented mod-30 presieved wheel sieve (`O(n log log n)`)

Processes `32 KiB` L1-resident `BitSieve240` segments (`4,096 u64` words = `983,040` integers per segment), pre-filled from the `13# = 30,030` (1,001-byte) wheel so `2, 3, 5, 7, 11, 13` are never crossed off dynamically, with 8-residue wheel-30 stepping per prime `p >= 17` and `u64` popcount. Runs `pi(10^9)` in `108 to 111 ms` in `~2 MiB` RAM.

### `native/v2`: Exact Meissel-Lehmer (`O(n^(2/3) / log n)`)

Uses `y = icbrt(n)` (`P_3 = 0`), base wheel `c = 6` (`M_6 = 30,030`, `phi(M_6) = 5,760`) stored as a **630-byte symmetry half-table** (`phi(M_6 - 1 - r, 6) = 5,760 - phi(r, 6)`), Fenwick tree over 16-word blocks for `S2_hard`, and direct `word_pre` lookups for `S2_easy` and `P_2`. Cuts `pi(10^9)` from `110 ms` (v1) to `2.5 ms`, and runs `pi(10^12)` in `133 to 137 ms` (`~7.5 MiB` RAM).

### `native/v3`: Segmented Deleglise-Rivat (`O(n^(2/3) / log^2 n)`)

Scales smoothly to `pi(10^15) = 29,844,570,422,669` in 2.4 seconds and 23 MiB RAM:

- Chooses `y = alpha * cbrt(n)` (`alpha` from `1.5` at `10^7` up to `16.0` at `10^15`), `z = n / y`, and `c = 6` (`13# = 30,030`).
- **Ordinary leaves `S_0`:** sums `mu[m] * phi(n / m, 6)` over `m <= y` with `lpf[m] > 13` using the 1.26 KiB L1-resident `Wheel6` table.
- **Pass A (`S2_hard`):** streams `8 KiB` (`1,024 u64` words = `245,760` integers) L1d segments over `[0, z]` presieved with `13#`. Replaces `O(log S)` Fenwick trees with a **2-level linear block counter (`64 u16`s, 128 B) + `u64` `POPCNT`**, tracking persistent `phi_prev[b]` and `next_val[b]` across segments so no division is needed to resume crossing off. Only `m` in `[max(y/p + 1, xp/high + 1) .. min(y, xp/p^2, xp/low)]` are visited per segment.
- **Pass B (`S2_easy` for `w > y` + `P_2`):** because any `S2_easy` leaf with `w > y` satisfies `p^2 > w > y`, `p > sqrt(y)` holds automatically, so every such `m <= y` with `lpf(m) > p` is strictly prime (`mu(m) = -1`). One forward segmented `13#` prime sieve (`32 KiB` L1d segments) over `[0, z]` answers all `P_2` queries (single downward cursor `p2_idx`) and all `w > y` `S2_easy` queries (one downward prime cursor `easy_q[b]` per `p in (sqrt(y), y]`) with zero leaf buffering and O(1) `word_pre` + `popcount` lookups.

### Blood BIR bounds-proving and codegen

Using `@inline(always)` leaf helpers with subtraction-form `requires` clauses (`fill_presieve_u64`, `popcount_blocks`, `prefix_popcount_words`, `count_seg_range`, `phi6` in `pc_v3`; `copy_chunk`, `cross_off_lane`, `popcount_words` in `pc_v1`; all 8 hot helpers in `pc_v2`), `blood profile --prove` reports **0 `[LOOP] CHECKED` bounds checks** across every inner kernel with 0 `unsafe`. On `Apple M5`, 0-`unsafe` Blood v3 runs `pi(10^14)` in `658.50 ms` (`8.98 MiB`) vs C `709.63 ms` (`9.05 MiB`) and Rust `699.35 ms` (`9.33 MiB`), and `pi(10^15)` in `2,413.77 ms` (`22.89 MiB`) vs C `2,528.81 ms` (`23.27 MiB`) and Rust `2,528.70 ms` (`23.48 MiB`).

### Asymptotic context

Combinatorial `O(n^(2/3) / log^2 n)` methods (Deleglise-Rivat 1996, Gourdon 2001, Staple arXiv:1503.01839) remain fastest in practice well beyond `10^15`. Analytic methods (Lagarias-Odlyzko 1987, Platt arXiv:1203.5712, Buthe arXiv:1410.7008) reach `O(n^(1/2 + eps))` with high-precision complex arithmetic, and Hirsch-Kessler-Mendlovic (arXiv:2212.09857, 2022) broke the elementary `2/3` barrier in `O~(n^(1/2))` time and space without complex analysis, but both carry larger constants below `10^15`.

## 3. Formal verification in Lean 4

[proofs/PrimeCount.lean](../proofs/PrimeCount.lean) (2,433 lines, `leanprover/lean4:v4.36.0`, zero Mathlib, zero `sorry`, zero `native_decide`) kernel-verifies 36 theorems across 8 sections:

- Foundations: `IsPrime`, `isPrimeB_iff_IsPrime`, `primeCount`, `SortedPrimes`, `phi`, `phi_zero`.
- Legendre: `count_multiples_coprime`, `legendre_recurrence`, `legendre_pi`.
- Meissel-Lehmer: `omega`, `omega_ge_of_min_factor`, `P_ge_three_eq_zero`, `meissel_lehmer_pi`, `P2_closed_form`.
- Deleglise-Rivat leaf decomposition: `mu`, `phiExpand_eq_phi`, `phi_eq_S0_add_special`, `special_nodup`, `leaf_partition`, `dr_easy_leaf_eval`, `dr_trivial_leaf_eval`.
- Pure-Prime-`S_2` Wasm lemma: `pure_prime_S2_322` and `S2_semiprimes_lpf13_le_322`.
- Wheel-30/210/2310 and symmetry: `prime_gt_5_wheel30`, `phi3_eq_wheel30`, `prime_gt_7_wheel210`, `phi4_eq_wheel210`, `phi5_eq_wheel2310`, `phi_symmetry`.
- Fast reciprocal division: `fast_div_exact_general`, `fast_div_sufficient`, `fast_div_k32_cube_root`, `fast_div_k32_p3121_counterexample`, `fast_div_k35_sqrt`, `fast_div_k40_signed`, `div30_magic_exact`, `div2310_magic_exact`.
- Wasm runner floor: `one_page_sublinear_dominates_sieve`.
