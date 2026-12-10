"""RQ3: latency of the Lean-verified checker as a function of AST size.

Run:  cd python && uv run python ../eval/rq3_latency.py [--quick | --sizes 10,20 [--n-asts K]]

For each family in {scalar, cluster, chain} and N in {10, 50, 200, 1000, 5000} nodes, 30 seeded
ASTs are generated (`gen_ast.make`).  Per AST we measure
  (i)  checker-only time inside the binary (`dgptype-check --batch`: `check_ns`, `parse_ns`,
       median over CHECK_REPS repetitions of the same request in one process after a warm-up), and
  (ii) end-to-end `dgptype.check` wall time (JSON serialisation + subprocess spawn + parse +
       check + response), median over E2E_REPS calls.
Per (family, N) we report median and p99 across the 30 ASTs (linear-interpolation percentile;
with 30 samples p99 is within 0.3 of the maximum).  Outputs `results/rq3_latency.{json,tex}`.
"""

from __future__ import annotations

import json
import math
import os
import platform
import statistics
import subprocess
import sys
import threading
import time
from collections import Counter
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))

import dgptype  # noqa: E402
from gen_ast import FAMILIES, count_nodes, depth, make  # noqa: E402

SIZES = [10, 50, 200, 1000, 5000]
N_AST = 30
CHECK_REPS = 5
E2E_REPS = 3
REQ_TIMEOUT = 10.0  # seconds per request; a slower request is killed and recorded as TIMEOUT
RESULTS = HERE / "results"
VERDICTS = ("CERTIFIED", "UNKNOWN", "REFUTED", "INVALID_INPUT", "TIMEOUT")


def percentile(xs: list[float], q: float) -> float:
    ys = sorted(xs)
    pos = (len(ys) - 1) * q / 100.0
    lo = math.floor(pos)
    hi = math.ceil(pos)
    return ys[lo] + (ys[hi] - ys[lo]) * (pos - lo)


def loglog_slope(ns: list[float], ts: list[float]) -> float:
    xs = [math.log(n) for n in ns]
    ys = [math.log(t) for t in ts]
    mx, my = sum(xs) / len(xs), sum(ys) / len(ys)
    return sum((x - mx) * (y - my) for x, y in zip(xs, ys, strict=True)) / sum((x - mx) ** 2 for x in xs)


def sh(cmd: list[str], cwd: Path | None = None) -> str:
    try:
        return subprocess.run(cmd, capture_output=True, text=True, timeout=20, cwd=cwd).stdout.strip()
    except Exception:  # noqa: BLE001
        return ""


def machine_info() -> dict:
    cpu = ""
    if sys.platform == "darwin":
        cpu = sh(["sysctl", "-n", "machdep.cpu.brand_string"])
    elif Path("/proc/cpuinfo").exists():
        for line in Path("/proc/cpuinfo").read_text().splitlines():
            if line.startswith("model name"):
                cpu = line.split(":", 1)[1].strip()
                break
    lean = sh([os.path.expanduser("~/.elan/bin/lean"), "--version"], cwd=HERE.parent / "lean")
    return {
        "platform": platform.platform(),
        "machine": platform.machine(),
        "cpu": cpu or platform.processor(),
        "logical_cpus": os.cpu_count(),
        "python": sys.version.split()[0],
        "lean": lean,
        "binary": "lean/.lake/build/bin/dgptype-check",
    }


def run_batch(lines: list[str]) -> list[dict] | None:
    """Run `dgptype-check --batch` on `lines`; None if it exceeds REQ_TIMEOUT (process killed).
    (The binary flushes stdout only at exit, so a timeout is enforced per process, not per line.)"""
    try:
        proc = subprocess.run([str(dgptype.DEFAULT_BIN), "--batch"], input="\n".join(lines) + "\n",
                              text=True, capture_output=True, timeout=REQ_TIMEOUT, check=False)
    except subprocess.TimeoutExpired:
        return None
    out = [json.loads(ln) for ln in proc.stdout.splitlines() if ln.strip()]
    if proc.returncode != 0 or len(out) != len(lines) or any("error" in r for r in out):
        raise RuntimeError(f"batch failed ({proc.returncode}): {proc.stdout[-300:]} {proc.stderr[-300:]}")
    return out


def stats(xs: list[float]) -> dict:
    return {"median": statistics.median(xs), "p99": percentile(xs, 99), "min": min(xs), "max": max(xs)}


def measure_cell(family: str, n: int) -> dict:
    asts = [make(family, n, seed) for seed in range(N_AST)]
    nodes = {count_nodes(d) for d, _ in asts}
    assert nodes == {n}, nodes
    payloads, ser_ms = [], []
    for d, c in asts:
        t = time.perf_counter()
        payloads.append(json.dumps({"dgp": d.to_json(), "contract": c.to_json()}))
        ser_ms.append((time.perf_counter() - t) * 1e3)

    # (i) checker-only: warm-up request, then CHECK_REPS consecutive copies of every request.
    # A request slower than REQ_TIMEOUT is recorded as a timeout (censored at REQ_TIMEOUT).
    # Phase 1 (one fresh process: warm-up + 1 request, enforces the timeout); phase 2 (only if the
    # request took < REQ_TIMEOUT / (CHECK_REPS + 1)): warm-up + CHECK_REPS copies in one process.
    cap_us = REQ_TIMEOUT * 1e6
    warm = json.dumps({"dgp": (w := make("scalar", 10, 0))[0].to_json(), "contract": w[1].to_json()})
    chk_us, prs_us, verdicts = [], [], []
    for p in payloads:
        out = run_batch([warm, p])
        if out is None:
            verdicts.append("TIMEOUT")
            chk_us.append(cap_us)
            prs_us.append(None)
            continue
        first = out[1]
        if (first["check_ns"] + first["parse_ns"]) / 1e9 * (CHECK_REPS + 1) < REQ_TIMEOUT * 0.8:
            out = run_batch([warm] + [p] * CHECK_REPS)
            rs = out[1:] if out is not None else [first]
        else:
            rs = [first]
        assert len({r["verdict"] for r in rs}) == 1
        verdicts.append(rs[0]["verdict"])
        chk_us.append(statistics.median(r["check_ns"] for r in rs) / 1e3)
        prs_us.append(statistics.median(r["parse_ns"] for r in rs) / 1e3)

    # (ii) end-to-end Python API (timed-out ASTs are not re-run; censored at REQ_TIMEOUT)
    dgptype.check(*make("scalar", 10, 0))  # warm the page cache for the binary
    e2e_ms = []
    for i, (d, c) in enumerate(asts):
        if verdicts[i] == "TIMEOUT":
            e2e_ms.append(REQ_TIMEOUT * 1e3)
            continue
        ts = []
        for _ in range(E2E_REPS):
            t = time.perf_counter()
            v = dgptype.check(d, c)
            ts.append((time.perf_counter() - t) * 1e3)
        assert v.value == verdicts[i], (family, n, i, v.value, verdicts[i])
        e2e_ms.append(statistics.median(ts))

    dist = Counter(verdicts)
    return {
        "family": family,
        "nodes": n,
        "n_asts": N_AST,
        "max_depth": max(depth(d) for d, _ in asts),
        "json_bytes_median": statistics.median(len(p) for p in payloads),
        "serialize_ms_median": statistics.median(ser_ms),
        "check_us": stats(chk_us),
        "parse_us": stats([x for x in prs_us if x is not None] or [0.0]),
        "timeouts": dist.get("TIMEOUT", 0),
        "e2e_ms": stats(e2e_ms),
        "verdicts": {v: dist.get(v, 0) for v in VERDICTS},
        "per_ast": {"check_us": chk_us, "parse_us": prs_us, "e2e_ms": e2e_ms, "verdict": verdicts},
    }


def tex_table(cells: list[dict]) -> str:
    rows = [
        r"\begin{tabular}{@{}lrrrrrr@{}}",
        r"\toprule",
        r"Family & Nodes & \multicolumn{2}{c}{Check ($\mu$s)} & \multicolumn{2}{c}{End-to-end (ms)} & C/U/R/I/T \\",
        r"\cmidrule(lr){3-4}\cmidrule(lr){5-6}",
        r" &  & median & p99 & median & p99 &  \\",
        r"\midrule",
    ]
    prev = None
    for c in cells:
        if prev is not None and c["family"] != prev:
            rows.append(r"\midrule")
        name = rf"\texttt{{{c['family']}}}" if c["family"] != prev else ""
        prev = c["family"]
        v = c["verdicts"]
        rows.append(
            f"{name} & {c['nodes']:,} & {fmt_us(c['check_us']['median'])} & {fmt_us(c['check_us']['p99'])}"
            f" & {c['e2e_ms']['median']:.1f} & {c['e2e_ms']['p99']:.1f}"
            f" & {v['CERTIFIED']}/{v['UNKNOWN']}/{v['REFUTED']}/{v['INVALID_INPUT']}/{v['TIMEOUT']} \\\\".replace(",", r"\,")
        )
    rows += [r"\bottomrule", r"\end{tabular}"]
    return "\n".join(rows) + "\n"


def fmt_us(x: float) -> str:
    return f"{x:.1f}" if x < 100 else f"{x:.0f}"


def main(quick: bool = False, sizes: list[int] | None = None, n_asts: int | None = None) -> None:
    global SIZES, N_AST
    if quick:
        SIZES, N_AST = [10, 50, 200], 6
    if sizes:
        SIZES = sizes
    if n_asts:
        N_AST = n_asts
    custom = quick or bool(sizes) or bool(n_asts)
    t_start = time.time()
    cells = []
    for family in FAMILIES:
        for n in SIZES:
            t = time.time()
            cell = measure_cell(family, n)
            cells.append(cell)
            print(f"{family:8s} N={n:5d} check med {cell['check_us']['median']:10.1f}us "
                  f"p99 {cell['check_us']['p99']:10.1f}us | e2e med {cell['e2e_ms']['median']:7.1f}ms "
                  f"p99 {cell['e2e_ms']['p99']:7.1f}ms | {cell['verdicts']} ({time.time() - t:.1f}s)",
                  flush=True)

    fits, notes = {}, []
    for family in FAMILIES:
        fc = [c for c in cells if c["family"] == family]
        ns = [c["nodes"] for c in fc]
        med = [c["check_us"]["median"] for c in fc]
        e2e = [c["e2e_ms"]["median"] for c in fc]
        big = [(n, m) for n, m in zip(ns, med, strict=True) if n >= 200]
        fits[family] = {
            "check_loglog_slope_all": loglog_slope(ns, med),
            "check_loglog_slope_n_ge_200": loglog_slope(*zip(*big, strict=True)) if len(big) >= 2 else None,
            "e2e_loglog_slope_all": loglog_slope(ns, e2e),
        }
    notes.append(
        "check_us = time of the pure `DGPType.check` call inside `dgptype-check --batch` "
        f"(IO.monoNanosNow around IO.lazyPure; median of {CHECK_REPS} repetitions per AST in one "
        "warm process, request parsing excluded and reported separately as parse_us). "
        "e2e_ms = `dgptype.check` wall time: JSON serialisation + process spawn + Lean JSON parse + "
        f"check + response (median of {E2E_REPS} calls per AST). p99 uses linear interpolation over "
        f"{N_AST} ASTs, i.e. it is within 0.3 of the sample maximum. A request exceeding {REQ_TIMEOUT:.0f} s "
        "is killed and recorded as TIMEOUT (verdict-count column T); its check_us and e2e_ms are censored "
        f"at {REQ_TIMEOUT:.0f} s, so medians/p99/slopes are lower bounds in cells with timeouts.")
    for family, f in fits.items():
        s, s2 = f["check_loglog_slope_all"], f["check_loglog_slope_n_ge_200"]
        tag = "superlinear" if (s2 or s) > 1.15 else "approximately linear"
        extra = (f"{s2:.2f} for N>=200" if s2 is not None else "n/a")
        notes.append(f"{family}: checker-only scaling is {tag} (fitted log-log slope of median check_us vs "
                     f"nodes: {s:.2f} over all N, {extra}).")
    notes.append(
        "Remaining superlinear terms (from DGPType/Checker.lean): draw-ID disjointness (`listsDisjoint`) "
        "and `checkBoundedExpr` at a Mul/Add node traverse the left child, so left-deep chains cost "
        "O(depth x size); `declsConsistent` is quadratic in the number of draws. "
        "End-to-end time is dominated by process spawn (~constant) for small N and by JSON "
        "(de)serialisation for large N.")

    RESULTS.mkdir(exist_ok=True)
    result = {
        "experiment": "rq3_latency",
        "machine": machine_info(),
        "config": {"sizes": SIZES, "n_asts_per_cell": N_AST, "check_reps": CHECK_REPS,
                   "e2e_reps": E2E_REPS, "families": list(FAMILIES), "custom_run": custom,
                   "total_seconds": round(time.time() - t_start, 1)},
        "fits": fits,
        "notes": notes,
        "cells": cells,
    }
    suffix = "_smoke" if custom else ""
    (RESULTS / f"rq3_latency{suffix}.json").write_text(json.dumps(result, indent=1))
    (RESULTS / f"rq3_latency{suffix}.tex").write_text(tex_table(cells))
    print("\n".join(notes))
    print(f"wrote {RESULTS}/rq3_latency{suffix}.json and .tex in {time.time() - t_start:.0f}s")


if __name__ == "__main__":
    quick = "--quick" in sys.argv
    argv = sys.argv[1:]
    sizes = [int(x) for x in argv[argv.index("--sizes") + 1].split(",")] if "--sizes" in argv else None
    n_asts = int(argv[argv.index("--n-asts") + 1]) if "--n-asts" in argv else None
    # Deeply nested ASTs (depth ~ 5000) need a large Python stack for to_json / json.dumps.
    sys.setrecursionlimit(1_000_000)
    threading.stack_size(1024 * 1024 * 1024)
    err: list[BaseException] = []

    def target() -> None:
        try:
            main(quick, sizes, n_asts)
        except BaseException as e:  # noqa: BLE001
            err.append(e)

    th = threading.Thread(target=target)
    th.start()
    th.join()
    if err:
        raise err[0]
