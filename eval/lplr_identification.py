"""Case study: a declared parameter that the simulated data do not identify.

DoubleML's `make_lplr_LZZ2020` simulates the logistic partially linear model
P(Y = 1 | D, X) = sigma(alpha D + r0(X)). With its default `treatment="continuous"`, D = a0(X); in
the arXiv version of the design it adapts (Liu, Zhang and Zhou, 2009.14461, Section 5.2),
D | X ~ N(a0(X), 1); the accepted version adds that the noise is truncated to (-2, 2). Without noise,
any alpha' with r'(X) = r0(X) + (alpha - alpha') a0(X) gives the same law of (X, D, Y), so alpha is not
identified when r0 is unknown. The comparison below uses the untruncated noise.

1. dgptype: `CondIndep([D], [D], X)` holds exactly when D is a.s. a function of X.
2. The simulated outcome probabilities under several alpha'.
3. Estimates with and without the unit-variance noise, for learners that fit a0 increasingly well:
   random forests, additive splines and the exact terms of a0 and r0. The default
   data are also data with alpha = 0 and r'(X) = r0(X) + 0.5 a0(X), so coverage of 0 is reported too.
   "finite" counts the runs whose estimate and interval are all finite.

Run from python/:  uv run --with doubleml==0.11.5 python ../eval/lplr_identification.py
Output: eval/results/lplr_identification.json
"""
from __future__ import annotations

import os

os.environ.setdefault("OMP_NUM_THREADS", "1")

import json
import pathlib
import warnings
from concurrent.futures import ProcessPoolExecutor
from fractions import Fraction as F
from functools import reduce

import numpy as np
from dgptype import (
    IID,
    Add,
    Clip,
    CondIndep,
    Const,
    Dependent,
    Draw,
    Ind,
    Logistic,
    Mul,
    Normal,
    Scale,
    Sin,
    SqrtScale,
    check,
)
from scipy.special import expit

RESULTS = pathlib.Path(__file__).resolve().parent / "results" / "lplr_identification.json"
ALPHA = 0.5
SETTINGS = (("terms", 2000, 200), ("splines", 2000, 200), ("forest", 500, 200))


def encode(noise: bool) -> tuple[IID, list, object]:
    """The covariates (equicorrelated 0.2, clipped to [-2, 2]) and the treatment."""
    f = Draw("f", Normal(0, 1))
    x = [Clip(Add(SqrtScale(F(1, 5), f), SqrtScale(F(4, 5), Draw(f"z{j}", Normal(0, 1)))), -2, 2) for j in range(20)]
    d = reduce(Add, [
        Scale(2, Logistic(Scale(-1, x[0]))), Scale(-2, Logistic(Scale(-1, x[1]))),
        Sin(x[2]), Sin(Add(x[3], Const(F(355, 226)))),  # cos(t) = sin(t + pi/2), pi -> 355/113
        Scale(F(1, 2), Ind(x[4], 0)), Scale(F(-1, 2), Ind(x[5], 0)),
        Scale(F(1, 5), Mul(x[6], x[7])), Scale(F(-1, 5), Mul(x[8], x[9])),
    ])
    if noise:
        d = Add(d, Draw("v", Normal(0, 1)))
    return IID(500, d), x, d


def a0(x: np.ndarray) -> np.ndarray:
    return (2 * expit(-x[:, 0]) - 2 * expit(-x[:, 1]) + np.sin(x[:, 2]) + np.cos(x[:, 3])
            + 0.5 * (x[:, 4] > 0) - 0.5 * (x[:, 5] > 0) + 0.2 * x[:, 6] * x[:, 7] - 0.2 * x[:, 8] * x[:, 9])


def simulate(n: int, noise: bool) -> tuple[np.ndarray, np.ndarray, np.ndarray, np.ndarray]:
    from doubleml.plm.datasets import make_lplr_LZZ2020

    x, y, d, p = make_lplr_LZZ2020(n_obs=n, alpha=ALPHA, return_type="array")
    r0 = np.log(p / (1 - p)) - ALPHA * d
    if noise:
        d = a0(x) + np.random.standard_normal(n)
        y = np.random.binomial(1, expit(ALPHA * d + r0))
    return x, y, d, r0


def terms(z: np.ndarray) -> np.ndarray:
    """X (and D, when it is the leading column) with the terms of a0 and r0."""
    z = np.asarray(z)
    x = z[:, -20:]
    return np.column_stack([
        z, expit(-x[:, 0]), expit(-x[:, 1]), np.sin(x[:, 2]), np.cos(x[:, 3]), x[:, 4] > 0, x[:, 5] > 0,
        x[:, 6] * x[:, 7], x[:, 8] * x[:, 9], x[:, 0] * x[:, 1] * x[:, 2], x[:, 3] * x[:, 4], x[:, 5] ** 3,
        np.sin(x[:, 6]) ** 2, np.cos(x[:, 7]), 1 / (1 + x[:, 8] ** 2), expit(-x[:, 9]), x[:, 10] > 0, x[:, 12] > 0,
    ]).astype(float)


def estimate(job: tuple[str, int, bool, int]) -> tuple[float, float, float, float]:
    """Estimate, 95% interval, and the share of Var(D) that the treatment learner leaves unexplained."""
    import doubleml as dml
    from sklearn.base import clone
    from sklearn.ensemble import RandomForestClassifier, RandomForestRegressor
    from sklearn.linear_model import LinearRegression, LogisticRegression
    from sklearn.pipeline import make_pipeline
    from sklearn.preprocessing import FunctionTransformer, SplineTransformer

    warnings.filterwarnings("ignore")
    learners, n, noise, seed = job
    np.random.seed(seed)
    x, y, d, _ = simulate(n, noise)
    if learners == "forest":
        clf = RandomForestClassifier(200, min_samples_leaf=5)
        t, m = (RandomForestRegressor(200, min_samples_leaf=5) for _ in range(2))
    elif learners == "splines":
        clf = make_pipeline(SplineTransformer(6), LogisticRegression(C=0.1, max_iter=5000))
        t, m = (make_pipeline(SplineTransformer(6), LinearRegression()) for _ in range(2))
    else:
        clf = make_pipeline(FunctionTransformer(terms), LogisticRegression(max_iter=5000))
        t, m = (make_pipeline(FunctionTransformer(terms), LinearRegression()) for _ in range(2))
    half = n // 2
    residual = d[half:] - clone(m).fit(x[:half], d[:half]).predict(x[half:])
    model = dml.DoubleMLLPLR(dml.DoubleMLData.from_arrays(x, y, d), ml_M=clf, ml_t=t, ml_m=m).fit()
    lo, hi = model.confint().iloc[0]
    return float(model.coef[0]), float(lo), float(hi), float(residual.var() / d.var())


def main() -> None:
    import doubleml

    out: dict = {"doubleml": doubleml.__version__, "alpha": ALPHA, "dgptype": {}, "runs": []}
    for noise in (False, True):
        q, x, d = encode(noise)
        out["dgptype"]["noise" if noise else "default"] = {
            "CondIndep([D],[D],X)": check(q, CondIndep([d], [d], x)).name,
            "Dependent([D],[D],X)": check(q, Dependent([d], [d], x)).name,
        }
    print(out["dgptype"])

    np.random.seed(1)
    x, _, d, r0 = simulate(200_000, noise=False)
    p = expit(ALPHA * d + r0)
    out["max_abs_d_minus_a0"] = float(np.abs(d - a0(x)).max())
    out["max_abs_p_difference"] = {
        str(b): float(np.abs(expit(b * d + r0 + (ALPHA - b) * a0(x)) - p).max()) for b in (0, -3, 10)}
    print(out["max_abs_d_minus_a0"], out["max_abs_p_difference"])

    with ProcessPoolExecutor() as pool:
        for learners, n, reps in SETTINGS:
            for noise in (False, True):
                r = np.array(list(pool.map(estimate, [(learners, n, noise, s) for s in range(reps)])))
                ok = r[np.isfinite(r).all(axis=1)]
                row = {"learners": learners, "n": n, "noise": noise, "reps": reps, "finite": len(ok),
                       "residual_share": float(np.median(r[:, 3]))}
                if len(ok):
                    row |= {"median": float(np.median(ok[:, 0])), "sd": float(ok[:, 0].std()),
                            "ci_length": float(np.median(ok[:, 2] - ok[:, 1])),
                            **{f"coverage_{v}": float(np.mean((ok[:, 1] <= v) & (v <= ok[:, 2]))) for v in (ALPHA, 0)}}
                out["runs"].append(row)
                print(row, flush=True)
    RESULTS.write_text(json.dumps(out, indent=2) + "\n")


if __name__ == "__main__":
    main()
