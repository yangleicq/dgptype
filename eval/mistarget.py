"""Motivating example: a coverage study whose DGP targets the wrong slope.

Listing 2's clustered regression is checked with and without an extra error term c * w^3, where w is
also a component of the regressor x. With c > 0 the population OLS slope is 3/2 + 3c/sqrt(2), not
the declared 3/2, so the checker no longer certifies the ols_slope contract. The simulation shows
what an unchecked study would report: CR1 cluster-robust 95% intervals (t_{G-1} critical values)
cover the declared 3/2 far less often than 95%, while they cover the true slope at the usual rate.

Run from python/:  uv run python ../eval/mistarget.py
Output: eval/results/mistarget.json
"""
from __future__ import annotations

import json
import pathlib
from fractions import Fraction as F

import numpy as np
from scipy import stats

from dgptype import (
    Add,
    ClusterIndep,
    ClusterLinear,
    Conj,
    DesignInLp,
    Draw,
    Exp,
    Mul,
    NamedTarget,
    Normal,
    Scale,
    SqrtScale,
    StudentT,
    Tanh,
    check,
    sample,
)

RESULTS = pathlib.Path(__file__).resolve().parent / "results" / "mistarget.json"
REPS = 2000
SEED = 1


def dgp(c: F) -> ClusterLinear:
    a, w = Draw("a", Normal(0, 1)), Draw("w", Normal(0, 1))
    x = Add(SqrtScale(F(1, 2), a), SqrtScale(F(1, 2), w))
    eps = SqrtScale(F(3, 5), Draw("e", StudentT(5)))
    u = Add(Scale(F(1, 2), Draw("u", Normal(0, 1))),
            Add(Mul(x, Scale(F(1, 2), Draw("v", Normal(0, 1)))), Mul(Exp(Scale(F(1, 2), Tanh(x))), eps)))
    if c:
        u = Add(u, Scale(c, Mul(w, Mul(w, w))))
    return ClusterLinear([10] * 40, cluster_ids=["a", "u", "v"], beta0=1, beta1=F(3, 2), x=x, u=u)


CONTRACT = Conj(ClusterIndep(40), Conj(NamedTarget("ols_slope", F(3, 2)), DesignInLp(4)))


def cr1_interval(s) -> tuple[float, float]:
    X = np.column_stack([np.ones_like(s.x), s.x])
    xtx_inv = np.linalg.inv(X.T @ X)
    b = xtx_inv @ X.T @ s.y
    r = s.y - X @ b
    groups = np.unique(s.cluster)
    meat = np.zeros((2, 2))
    for g in groups:
        m = s.cluster == g
        score = X[m].T @ r[m]
        meat += np.outer(score, score)
    n, p, G = len(s.y), X.shape[1], len(groups)
    V = G / (G - 1) * (n - 1) / (n - p) * xtx_inv @ meat @ xtx_inv
    half = stats.t.ppf(0.975, G - 1) * np.sqrt(V[1, 1])
    return b[1] - half, b[1] + half


def main() -> None:
    rows = []
    for c in (F(0), F(1, 10), F(1, 4)):
        q = dgp(c)
        true_slope = 1.5 + float(c) * 3 / np.sqrt(2)  # Cov(x, c w^3) = c E[w^4] / sqrt(2), Var(x) = 1
        rng = np.random.default_rng(SEED)
        hits_declared = hits_true = 0
        for _ in range(REPS):
            lo, hi = cr1_interval(sample(q, rng))
            hits_declared += lo <= 1.5 <= hi
            hits_true += lo <= true_slope <= hi
        rows.append({"c": str(c), "verdict": check(q, CONTRACT).name, "true_slope": true_slope,
                     "coverage_declared": hits_declared / REPS, "coverage_true": hits_true / REPS})
        print(rows[-1])
    RESULTS.write_text(json.dumps({"reps": REPS, "seed": SEED, "rows": rows}, indent=2) + "\n")


if __name__ == "__main__":
    main()
