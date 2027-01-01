#!/usr/bin/env python3
import json
import os
import platform
import statistics
import subprocess
import sys
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent

GROUND_TRUTH = {
    0: 0,
    1: 0,
    2: 1,
    10: 4,
    100: 25,
    1_000: 168,
    10_000: 1_229,
    100_000: 9_592,
    1_000_000: 78_498,
    9_999_990: 664_578,
    9_999_991: 664_579,
    9_999_999: 664_579,
    10_000_000: 664_579,
    100_000_000: 5_761_455,
    123_456_789: 7_027_260,
    1_000_000_000: 50_847_534,
    10_000_000_000: 455_052_511,
    100_000_000_000: 4_118_054_813,
    1_000_000_000_000: 37_607_912_018,
    10_000_000_000_000: 346_065_536_839,
    100_000_000_000_000: 3_204_941_750_802,
    1_000_000_000_000_000: 29_844_570_422_669,
}


def run_once(cmd: list[str]) -> tuple[float, int, str]:
    t0 = time.perf_counter()
    if platform.system() == "Darwin":
        proc = subprocess.run(
            ["/usr/bin/time", "-l", *cmd],
            capture_output=True,
            text=True,
            check=True,
        )
        elapsed_ms = (time.perf_counter() - t0) * 1000.0
        rss_bytes = 0
        for line in proc.stderr.splitlines():
            if "maximum resident set size" in line:
                rss_bytes = int(line.strip().split()[0])
                break
        return elapsed_ms, rss_bytes, proc.stdout.strip()
    proc = subprocess.run(cmd, capture_output=True, text=True, check=True)
    elapsed_ms = (time.perf_counter() - t0) * 1000.0
    return elapsed_ms, 0, proc.stdout.strip()


def run_timing(cmd: list[str]) -> float:
    t0 = time.perf_counter()
    subprocess.run(cmd, stdout=subprocess.DEVNULL, check=True)
    return (time.perf_counter() - t0) * 1000.0


def main() -> int:
    engine = "v3"
    if len(sys.argv) >= 3 and sys.argv[1] == "--engine":
        engine = sys.argv[2]
    elif len(sys.argv) >= 2 and sys.argv[1] in ("v1", "v2", "v3"):
        engine = sys.argv[1]

    build_dir = ROOT / "native" / "bin"
    build_dir.mkdir(parents=True, exist_ok=True)
    env = os.environ.copy()
    env["PATH"] = f"{Path.home()}/.blood/bin:/opt/homebrew/opt/llvm/bin:/opt/homebrew/bin:{env.get('PATH', '')}"
    env["BLOOD_CPU"] = "native"

    clang = "/opt/homebrew/opt/llvm/bin/clang"
    blood_dir = ROOT / "native" / engine / "blood"
    blood_entry = f"pc_{engine}.main"
    c_src = ROOT / "native" / engine / "c" / "prime_count.c"
    rs_src = ROOT / "native" / engine / "rust" / "prime_count.rs"
    py_src = ROOT / "native" / engine / "python" / "prime_count.py"
    prefix = f"pc-{engine}"

    subprocess.run(["blood", "check"], cwd=blood_dir, env=env, check=True)
    subprocess.run(["blood", "lint"], cwd=blood_dir, env=env, check=True)
    subprocess.run(["blood", "test"], cwd=blood_dir, env=env, check=True)
    subprocess.run(
        ["blood", "build", "--release", blood_entry, "-o", str(build_dir / f"{prefix}-blood-rel")],
        cwd=blood_dir,
        env=env,
        check=True,
    )
    subprocess.run(
        ["blood", "build", "--release", "--lto=thin", blood_entry, "-o", str(build_dir / f"{prefix}-blood-thin")],
        cwd=blood_dir,
        env=env,
        check=True,
    )
    subprocess.run(
        [clang, "-O3", "-flto=thin", "-mcpu=native", "-lm", str(c_src), "-o", str(build_dir / f"{prefix}-c")],
        check=True,
    )
    subprocess.run(
        ["rustc", "-C", "opt-level=3", "-C", "lto=thin", "-C", "target-cpu=native", str(rs_src), "-o", str(build_dir / f"{prefix}-rust")],
        env=env,
        check=True,
    )
    subprocess.run(
        ["rustc", "-C", "opt-level=3", "-C", "lto=thin", "-C", "overflow-checks=yes", "-C", "target-cpu=native", str(rs_src), "-o", str(build_dir / f"{prefix}-rust-checked")],
        env=env,
        check=True,
    )

    impls = [
        ("blood (--release --lto=thin)", [str(build_dir / f"{prefix}-blood-thin")]),
        ("blood (--release)", [str(build_dir / f"{prefix}-blood-rel")]),
        ("c (clang -O3 -flto=thin)", [str(build_dir / f"{prefix}-c")]),
        ("rust (-O3 -C lto=thin)", [str(build_dir / f"{prefix}-rust")]),
        ("rust (-O3 -C overflow-checks=yes)", [str(build_dir / f"{prefix}-rust-checked")]),
    ]
    if py_src.exists():
        impls.append((f"python (CPython {platform.python_version()})", [sys.executable, str(py_src)]))

    if engine == "v1":
        workloads = [
            (10_000_000, 10, 5),
            (100_000_000, 10, 3),
            (1_000_000_000, 6, 0),
        ]
    elif engine == "v2":
        workloads = [
            (10_000_000, 10, 5),
            (1_000_000_000, 10, 5),
            (10_000_000_000, 10, 3),
            (100_000_000_000, 6, 2),
            (1_000_000_000_000, 6, 0),
        ]
    else:
        workloads = [
            (10_000_000, 10, 0),
            (1_000_000_000, 10, 0),
            (10_000_000_000, 10, 0),
            (100_000_000_000, 10, 0),
            (1_000_000_000_000, 8, 0),
            (10_000_000_000_000, 6, 0),
            (100_000_000_000_000, 4, 0),
            (1_000_000_000_000_000, 3, 0),
        ]

    edge_checks = [0, 1, 2, 10, 100, 1_000, 10_000, 100_000, 1_000_000, 9_999_990, 9_999_991, 9_999_999, 10_000_000, 123_456_789]
    for name, cmd in impls:
        if name.startswith("python"):
            checks = [x for x in edge_checks if x <= 10_000_000]
        else:
            checks = edge_checks
        for n in checks:
            _, _, out = run_once([*cmd, str(n)])
            want = f"n={n} pi={GROUND_TRUTH[n]}"
            if out != want:
                raise RuntimeError(f"EDGE PARITY FAIL ({name}, n={n}): got {out!r} want {want!r}")
    print(f"[{engine}] Edge parity OK across all implementations.")

    receipt = {
        "engine": engine,
        "host": {
            "platform": platform.platform(),
            "machine": platform.machine(),
            "cpu": subprocess.check_output(["sysctl", "-n", "machdep.cpu.brand_string"], text=True).strip()
            if platform.system() == "Darwin" else platform.processor(),
            "blood": subprocess.check_output(["blood", "--version"], env=env, text=True).strip(),
            "clang": subprocess.check_output([clang, "--version"], text=True).splitlines()[0],
            "rustc": subprocess.check_output(["rustc", "--version"], env=env, text=True).strip(),
            "python": platform.python_version(),
        },
        "binary_bytes": {
            name: os.path.getsize(cmd[0]) if len(cmd) == 1 else 0
            for name, cmd in impls
        },
        "workloads": {},
    }

    for n, rounds, py_rounds in workloads:
        active = impls if py_rounds > 0 else [x for x in impls if not x[0].startswith("python")]
        want = f"n={n} pi={GROUND_TRUTH[n]}"
        rss_map = {}
        for name, cmd in active:
            _, rss, out = run_once([*cmd, str(n)])
            rss_map[name] = rss
            if out != want:
                raise RuntimeError(f"PARITY MISMATCH at n={n} for {name}:\n  got:  {out}\n  want: {want}")
        print(f"\n=== [{engine}] n={n} ({rounds} ABBA rounds) | PARITY: {want} ===")

        samples = {name: [] for name, _ in active}
        compiled_active = [x for x in active if not x[0].startswith("python")]
        for r in range(rounds):
            order = compiled_active if r % 2 == 0 else list(reversed(compiled_active))
            for name, cmd in order:
                samples[name].append(run_timing([*cmd, str(n)]))
        if py_rounds > 0:
            py_name, py_cmd = [x for x in active if x[0].startswith("python")][0]
            for _ in range(py_rounds):
                samples[py_name].append(run_timing([*py_cmd, str(n)]))

        w_out = {"parity": want, "rounds": rounds, "results": {}}
        for name, _ in active:
            vals = sorted(samples[name])
            med = statistics.median(vals)
            p90 = vals[int(0.9 * (len(vals) - 1))]
            rss_mb = rss_map[name] / (1024 * 1024)
            w_out["results"][name] = {
                "median_ms": round(med, 3),
                "min_ms": round(vals[0], 3),
                "p90_ms": round(p90, 3),
                "peak_rss_mib": round(rss_mb, 2),
                "samples_ms": [round(x, 3) for x in samples[name]],
            }
            print(f"  {name:34s}  median={med:8.2f} ms  min={vals[0]:8.2f} ms  p90={p90:8.2f} ms  rss={rss_mb:6.2f} MiB")
        receipt["workloads"][str(n)] = w_out

    out_path = ROOT / "results" / f"native-{engine}-m5.json"
    out_path.parent.mkdir(parents=True, exist_ok=True)
    out_path.write_text(json.dumps(receipt, indent=2) + "\n")
    print(f"\nSaved receipt to {out_path}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
