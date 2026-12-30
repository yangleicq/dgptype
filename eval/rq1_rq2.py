"""RQ1 (precision and soundness on labelled specs) and RQ2 (gain over local checking).

Run: ``cd python && uv run python ../eval/rq1_rq2.py``.

Every case of ``benchmark.CASES`` goes through the Lean checker (``dgptype.check``) and the two
local baselines of ``baseline.py``. Labels come from hand derivations; as an independent sanity
check, support labels and named-target labels are also tested by Monte Carlo with the NumPy/SciPy
sampler (a wrong ``holds`` support label would show draws outside the interval, a wrong estimand
label a slope far from the claimed value).
"""

from __future__ import annotations

import json
import math
import sys
from collections import Counter
from pathlib import Path

import numpy as np

sys.path.insert(0, str(Path(__file__).resolve().parent))

from baseline import local, tags  # noqa: E402
from benchmark import CASES, Case  # noqa: E402
from dgptype import ClusterLinear, HasSupport, LinearClustered, NamedTarget, check, sample  # noqa: E402
# BEGIN t1cat
from dataclasses import replace  # noqa: E402

from dgptype import IID, Bandit  # noqa: E402
from dgptype.sample import sample_bandit  # noqa: E402
# END t1cat

OUT = Path(__file__).resolve().parent / "results"
TOOLS = {"dgptype": lambda q, c: check(q, c).value, "local": local, "tags": tags}
CATEGORIES = ["support", "moments", "structure", "estimand"]


def label_conflicts(rows: list[dict]) -> list[str]:
    """Ids of the cases whose Monte Carlo check contradicts the label; makes each result a plain bool."""
    for r in rows:
        if r["mc"].get("consistent") is not None:
            r["mc"]["consistent"] = bool(r["mc"]["consistent"])  # some checks return numpy.bool_
    return [r["id"] for r in rows if r["mc"].get("consistent") is False]


# BEGIN t1sym
from dgptype import GaussianPValues, NullsUniform, ScalarDGP, Symmetric  # noqa: E402
from dgptype.sample import sample_pvalues  # noqa: E402
from scipy import stats  # noqa: E402


def mc_symmetric(case: Case, rng: np.random.Generator, n: int = 200_000) -> dict:
    """Two-sample KS of ``x - c`` against ``c - x`` on disjoint halves of a sample."""
    if isinstance(case.dgp, ScalarDGP):
        x = sample(case.dgp, rng, n=n).x
    else:
        x = np.concatenate([sample(case.dgp, rng).x for _ in range(n // 50)])
    c, h = float(case.contract.center), len(x) // 2
    p = float(stats.ks_2samp(x[:h] - c, c - x[h:]).pvalue)
    return {"draws": len(x), "ks_p": p, "consistent": (p > 1e-4) == (case.label == "holds")}
# END t1sym
# BEGIN t2prds
from dgptype import Prds  # noqa: E402
# END t2prds


# BEGIN t1pv
def mc_pvalues(case: Case, rng: np.random.Generator, reps: int = 20_000) -> dict:
    """KS uniformity of every null p-value coordinate (the labels are all ``holds``)."""
    q = case.dgp
    p = sample_pvalues(q, rng, reps)
    ks = [float(stats.kstest(p[:, i], "uniform").pvalue) for i, m in enumerate(q.mu) if m == 0]
    return {"reps": reps, "nulls": len(ks), "min_ks_p": min(ks, default=1.0),
            "consistent": all(k > 1e-4 for k in ks)}
# END t1pv


# BEGIN t2prds
def prds_drop_z(p: np.ndarray, i: int, ts: tuple = (0.02, 0.05, 0.1, 0.2, 0.4, 0.7, 1.0)) -> float:
    """Largest z-score of a *decrease* of ``P(p in D | p_i <= t)`` in ``t`` over the increasing sets
    ``D = {p_j >= c}`` (``j != i``), ``{p_j >= 1/2 for all j != i}`` and ``{max_{j != i} p_j >= 0.9}``
    and all ``t_k < t_l`` (a nondecreasing conditional probability has no decrease; the standard error
    ignores the positive correlation of the nested samples, which only makes the test conservative)."""
    others = [j for j in range(p.shape[1]) if j != i]
    events = [p[:, j] >= c for j in others for c in (0.25, 0.5, 0.75)]
    events.append(np.all(p[:, others] >= 0.5, axis=1))
    events.append(np.max(p[:, others], axis=1) >= 0.9)
    worst = -math.inf
    for ev in events:
        est = []
        for t in ts:
            sel = p[:, i] <= t
            n = int(sel.sum())
            f = float(ev[sel].mean())
            est.append((f, math.sqrt(max(f * (1 - f), 1e-12) / n)))
        for k in range(len(ts)):
            for l in range(k + 1, len(ts)):
                worst = max(worst, (est[k][0] - est[l][0]) / math.hypot(est[k][1], est[l][1]))
    return worst


def mc_prds(case: Case, rng: np.random.Generator, reps: int = 400_000) -> dict:
    """Monte Carlo check of the ``Prds`` label on a ``GaussianPValues`` design: ``holds`` iff no null
    coordinate shows a significant (z > 4) decrease of ``P(p in D | p_i <= t)``; ``fails`` iff some
    null coordinate does."""
    q = case.dgp
    p = sample_pvalues(q, rng, reps)
    drops = [prds_drop_z(p, i) for i, m in enumerate(q.mu) if m == 0]
    worst = max(drops, default=-math.inf)
    return {"reps": reps, "nulls": len(drops), "max_drop_z": None if not drops else worst,
            "consistent": (worst < 4.0) if case.label == "holds" else (worst > 4.0)}
# END t2prds

def mc_support(case: Case, rng: np.random.Generator, n: int = 200_000) -> dict:
    s = sample(case.dgp, rng, n=n)
    v = s.y if type(case.dgp).__name__ == "PropensityModel" else s.x
    lo, hi = float(case.contract.lo), float(case.contract.hi)
    out = int(np.sum((v < lo - 1e-12) | (v > hi + 1e-12)))
    return {"draws": n, "outside": out, "consistent": out == 0 if case.label == "holds" else None}


def mc_slope(case: Case, rng: np.random.Generator, reps: int = 300) -> dict:
    slopes = []
    for _ in range(reps):
        s = sample(case.dgp, rng)
        vx = np.var(s.x)
        if vx == 0:
            return {"reps": 0, "note": "Var(x)=0: slope undefined"}
        slopes.append(np.cov(s.x, s.y, bias=True)[0, 1] / vx)
    slopes = np.asarray(slopes)
    val = float(case.contract.val)
    z = (slopes.mean() - val) / (slopes.std(ddof=1) / math.sqrt(reps))
    return {"reps": reps, "mean_slope": float(slopes.mean()), "z": float(z),
            "consistent": (abs(z) < 4) == (case.label == "holds")}


# BEGIN t1cat
def mc_bandit(case: Case, rng: np.random.Generator, n: int = 400_000) -> dict:
    """Sampler cross-check of ``NamedTarget("policy_value", v)`` (mean IPW reward vs ``v``) and of
    ``Overlap(eta)`` (smallest realised logging propensity vs ``eta``) for a tabular bandit."""
    s = sample_bandit(replace(case.dgp, n=n), rng)
    c = case.contract
    if isinstance(c, NamedTarget):
        mean, se = float(s.ipw.mean()), float(s.ipw.std(ddof=1)) / math.sqrt(n)
        z = (mean - float(c.val)) / se if se > 0 else (0.0 if abs(mean - float(c.val)) < 1e-12 else math.inf)
        return {"draws": n, "mean_ipw": mean, "z": z, "consistent": (abs(z) < 4) == (case.label == "holds")}
    eta, lo = float(c.eta), float(s.logging_propensity.min())
    qs = [float(p) for p in case.dgp.context_probs]
    if any(float(x) == 0.0 for p, row in zip(qs, case.dgp.logging, strict=True) if p > 0 for x in row):
        # an action with mu = 0 is never realised, so no sample can witness the failure of overlap
        return {"draws": n, "min_propensity": lo, "note": "zero propensity is unobservable", "consistent": None}
    holds = eta > 0 and lo >= eta - 1e-12
    return {"draws": n, "min_propensity": lo, "consistent": holds == (case.label == "holds")}


def mc_mean(case: Case, rng: np.random.Generator, reps: int = 2000) -> dict:
    """Sampler cross-check of ``NamedTarget("mean", v)`` on an i.i.d. design."""
    xs = np.concatenate([sample(case.dgp, rng).x for _ in range(reps)])
    se = float(xs.std(ddof=1)) / math.sqrt(len(xs))
    z = (float(xs.mean()) - float(case.contract.val)) / se
    return {"draws": len(xs), "mean": float(xs.mean()), "z": z, "consistent": (abs(z) < 4) == (case.label == "holds")}
# END t1cat


# BEGIN t1vec
from dgptype import (  # noqa: E402
    Component, EqualLaw, EqualScale, Gaussian, IIDVec, JointlyGaussian, RowExchangeable, TwoSample)
from dgptype.sample import sample_two_sample, sample_vec  # noqa: E402


def _ks_normal(x: np.ndarray) -> float:
    """KS p-value of ``x`` against the normal with its own mean and SD (a constant is a Dirac
    Gaussian). Estimating the parameters only makes the test conservative."""
    sd = float(x.std())
    if sd < 1e-12:
        return 1.0
    return float(stats.kstest((x - float(x.mean())) / sd, "norm").pvalue)


def mc_gaussian(case: Case, rng: np.random.Generator, n: int = 200_000) -> dict:
    """Sampler cross-check of ``Gaussian`` (primary expression), ``JointlyGaussian`` (the coordinate
    axes and four random directions, Bonferroni over directions) and ``Component(j, ...)`` of an
    ``IIDVec`` (``Gaussian`` or ``HasSupport`` on column ``j``)."""
    q, c = case.dgp, case.contract
    if isinstance(q, IIDVec):
        rows = sample_vec(replace(q, n=n), rng)
        if isinstance(c, Component):
            col = rows[:, c.j]
            if isinstance(c.contract, HasSupport):
                out = int(np.sum((col < float(c.contract.lo)) | (col > float(c.contract.hi))))
                return {"draws": n, "outside": out, "consistent": (out == 0) if case.label == "holds" else None}
            p = _ks_normal(col)
            return {"draws": n, "ks_p": p, "consistent": (p > 1e-4) == (case.label == "holds")}
        k = rows.shape[1]
        dirs = np.vstack([np.eye(k), rng.standard_normal((4, k))])
        p = min(_ks_normal(rows @ a) for a in dirs)
        return {"draws": n, "directions": len(dirs), "min_ks_p": p,
                "consistent": (p > 1e-4 / len(dirs)) == (case.label == "holds")}
    x = sample(q if isinstance(q, ScalarDGP) else replace(q, n=n), rng, n=n if isinstance(q, ScalarDGP) else None).x
    p = _ks_normal(np.asarray(x, dtype=float))
    return {"draws": len(x), "ks_p": p, "consistent": (p > 1e-4) == (case.label == "holds")}


def mc_two_sample(case: Case, rng: np.random.Generator, n: int = 200_000) -> dict:
    """Sampler cross-check of ``EqualLaw`` / ``RowExchangeable`` on ``TwoSample`` (two-sample KS
    between the arms) and of ``EqualScale`` (z-test of the variance difference, with the
    fourth-moment standard error of each sample variance)."""
    a, b = sample_two_sample(replace(case.dgp, n1=n, n2=n), rng)
    if isinstance(case.contract, EqualScale):
        se = np.sqrt((np.var((a - a.mean()) ** 2) + np.var((b - b.mean()) ** 2)) / n)
        z = float((a.var() - b.var()) / se) if se > 0 else 0.0
        return {"draws": 2 * n, "z": z, "consistent": (abs(z) < 4) == (case.label == "holds")}
    p = float(stats.ks_2samp(a, b).pvalue)
    return {"draws": 2 * n, "ks_p": p, "consistent": (p > 1e-4) == (case.label == "holds")}
# END t1vec

# BEGIN t2glm
from dgptype import GlmVec, NamedCoef  # noqa: E402
from dgptype.sample import sample_glm  # noqa: E402
from scipy import special  # noqa: E402


def _glm_parts(kind: str, theta: float, eta: np.ndarray) -> tuple[np.ndarray, np.ndarray, np.ndarray]:
    """Mean ``mu(eta)``, score weight ``w(eta)`` and ``w * mu'`` (the Fisher-scoring weight)."""
    eta = np.clip(eta, -30.0, 30.0)
    if kind == "binomial_logit":
        mu = special.expit(eta)
        return mu, np.ones_like(eta), mu * (1 - mu)
    mu = np.exp(eta)
    if kind == "poisson_log":
        return mu, np.ones_like(eta), mu
    w = 1.0 / (1.0 + mu / theta)
    return mu, w, mu * w


def glm_fit(kind: str, theta: float, x: np.ndarray, y: np.ndarray) -> tuple[np.ndarray, np.ndarray]:
    """Root of the sample score ``sum_i x~_i w(eta_i) (y_i - mu(eta_i)) = 0`` by Fisher scoring, and its
    sandwich standard errors."""
    n = len(y)
    X = np.column_stack([np.ones(n), x])
    b = np.zeros(X.shape[1])
    m = float(np.clip(y.mean(), 1e-3, 1 - 1e-3 if kind == "binomial_logit" else 1e9))
    b[0] = math.log(m / (1 - m)) if kind == "binomial_logit" else math.log(m)
    for _ in range(200):
        mu, w, d = _glm_parts(kind, theta, X @ b)
        step = np.linalg.solve(X.T @ (X * d[:, None]), X.T @ (w * (y - mu)))
        step = np.clip(step, -2.0, 2.0)
        b = b + step
        if np.max(np.abs(step)) < 1e-10:
            break
    mu, w, d = _glm_parts(kind, theta, X @ b)
    A = X.T @ (X * d[:, None]) / n
    s = X * (w * (y - mu))[:, None]
    B = s.T @ s / n
    Ai = np.linalg.inv(A)
    return b, np.sqrt(np.diag(Ai @ B @ Ai) / n)


def mc_glm(case: Case, rng: np.random.Generator, n: int = 300_000) -> dict:
    """Sampler cross-check of ``NamedCoef("glm_coef", j, v)`` on ``GlmVec``: draw one large sample, solve the
    sample score equation (the estimator whose population limit is the contract's root) and z-test the
    fitted coefficient ``j`` against ``v`` (a conflict is |z| < 4 for a ``fails`` label or |z| >= 4 for a
    ``holds`` label). Non-identified designs (collinear columns), out-of-range indices and other estimand
    names have no single root to estimate: reported, not tested."""
    q, c = case.dgp, case.contract
    x, y = sample_glm(replace(q, n=n), rng)
    if c.name != "glm_coef" or c.j > x.shape[1]:
        return {"note": "no such coefficient", "consistent": None}
    cov = np.atleast_2d(np.cov(x, rowvar=False))
    if float(np.linalg.eigvalsh(cov).min()) < 1e-9:
        return {"note": "singular design: coefficient not identified", "consistent": None}
    theta = float(q.family.theta) if q.family.theta is not None else 1.0
    b, se = glm_fit(q.family.kind, theta, x, y)
    z = float((b[c.j] - float(c.val)) / se[c.j])
    return {"draws": n, "b_hat": float(b[c.j]), "se": float(se[c.j]), "z": z,
            "consistent": (abs(z) < 4) == (case.label == "holds")}
# END t2glm


# BEGIN t2reg
from dgptype import HuberCoef, LinearVec, NamedCoef, StudentT  # noqa: E402, F811  (each tier section imports what it uses)
from dgptype.sample import sample_linear_vec  # noqa: E402
from benchmark import T2REG_EXPECTED  # noqa: E402


def _draw_dists(e) -> list:
    """All distributions of the draws inside an expression."""
    if hasattr(e, "dist"):
        return [e.dist]
    return [d for f in ("e", "e1", "e2") if hasattr(e, f) for d in _draw_dists(getattr(e, f))]


def _mc_reg_applicable(q: LinearVec, c) -> bool:
    """The sandwich z-test needs the second moment of the regressors (and of the noise for OLS);
    cases whose label rests on a failing moment condition are not testable by Monte Carlo."""
    def heavy(e, nu_max):
        return any(isinstance(d, StudentT) and float(d.nu) <= nu_max for d in _draw_dists(e))
    if any(heavy(x, 2) for x in q.xs):
        return False
    return not (isinstance(c, NamedCoef) and c.name == "ols_coef" and heavy(q.u, 2))


def _sandwich(z: np.ndarray, resid: np.ndarray, bread_w: np.ndarray, meat_w: np.ndarray) -> np.ndarray:
    n = len(resid)
    a = (z * bread_w[:, None]).T @ z / n
    b = (z * meat_w[:, None]).T @ z / n
    ai = np.linalg.inv(a)
    return np.sqrt(np.diag(ai @ b @ ai) / n)


def _irls(z: np.ndarray, y: np.ndarray, weight, iters: int = 1000) -> np.ndarray:
    """Iteratively reweighted least squares for a convex M-estimator, ``weight(r) = psi(r) / r``."""
    b = np.linalg.lstsq(z, y, rcond=None)[0]
    for _ in range(iters):
        w = weight(y - z @ b)
        nb = np.linalg.solve((z * w[:, None]).T @ z, (z * w[:, None]).T @ y)
        done = np.max(np.abs(nb - b)) < 1e-10
        b = nb
        if done:
            break
    return b


def mc_regression(case: Case, rng: np.random.Generator, n: int = 200_000) -> dict | None:
    """Sampler cross-check of ``ols_coef`` (least squares), ``median_coef`` (LAD by IRLS) and
    ``HuberCoef`` (Huber IRLS): a z-test of the fitted ``j``-th coefficient against the claimed value
    with the sandwich standard error. ``holds`` must not be rejected (|z| < 4), ``fails`` must be
    (a collinear design, whose fit is not unique, confirms a ``fails`` label by its rank deficiency)."""
    q, c = case.dgp, case.contract
    if c.j > len(q.xs) or not _mc_reg_applicable(q, c):
        return None
    x, y = sample_linear_vec(replace(q, n=n), rng)
    z = np.column_stack([np.ones(n), x])
    sv = np.linalg.svd(z / np.sqrt(n), compute_uv=False)
    if sv[-1] < 1e-8 * sv[0]:
        return {"draws": n, "rank_deficient": True, "consistent": case.label == "fails"}
    if isinstance(c, HuberCoef):
        k = float(c.k)
        b = _irls(z, y, lambda r: np.minimum(1.0, k / np.maximum(np.abs(r), 1e-12)))
        r = y - z @ b
        se = _sandwich(z, r, (np.abs(r) < k).astype(float), np.minimum(np.abs(r), k) ** 2)
    elif c.name == "median_coef":
        b = _irls(z, y, lambda r: 1.0 / np.maximum(np.abs(r), 1e-9))
        r = y - z @ b
        h = 0.5 * 1.4826 * float(np.median(np.abs(r - np.median(r)))) * n ** -0.2  # density bandwidth
        se = _sandwich(z, r, (np.abs(r) < h) / h, np.ones(n))
    else:
        b = np.linalg.lstsq(z, y, rcond=None)[0]
        r = y - z @ b
        se = _sandwich(z, r, np.ones(n), r * r)
    zs = float((b[c.j] - float(c.val)) / se[c.j])
    return {"draws": n, "estimate": float(b[c.j]), "se": float(se[c.j]), "z": zs,
            "consistent": (abs(zs) < 4) == (case.label == "holds")}
# END t2reg


def main() -> None:
    rng = np.random.default_rng(20270120)
    rows = []
    for case in CASES:
        row = {"id": case.id, "category": case.category, "label": case.label, "why": case.why}
        for name, fn in TOOLS.items():
            row[name] = fn(case.dgp, case.contract)
        if case.label != "malformed":
            if isinstance(case.contract, HasSupport):
                row["mc"] = mc_support(case, rng)
            elif isinstance(case.contract, NamedTarget) and isinstance(case.dgp, (ClusterLinear, LinearClustered)):
                row["mc"] = mc_slope(case, rng)
            # BEGIN t1cat
            elif isinstance(case.dgp, Bandit):
                row["mc"] = mc_bandit(case, rng)
            elif isinstance(case.contract, NamedTarget) and case.contract.name == "mean" and isinstance(case.dgp, IID):
                row["mc"] = mc_mean(case, rng)
            # END t1cat
            # BEGIN t1sym
            elif isinstance(case.contract, Symmetric):
                row["mc"] = mc_symmetric(case, rng)
            # END t1sym
            # BEGIN t1pv
            elif isinstance(case.dgp, GaussianPValues) and isinstance(case.contract, NullsUniform):
                row["mc"] = mc_pvalues(case, rng)
            # END t1pv
            # BEGIN t2prds
            elif isinstance(case.dgp, GaussianPValues) and isinstance(case.contract, Prds):
                row["mc"] = mc_prds(case, rng)
            # END t2prds
            # BEGIN t1vec
            elif isinstance(case.contract, (Gaussian, JointlyGaussian)) or (
                    isinstance(case.contract, Component) and isinstance(case.contract.contract, (Gaussian, HasSupport))):
                row["mc"] = mc_gaussian(case, rng)
            elif isinstance(case.dgp, TwoSample) and isinstance(case.contract, (EqualLaw, EqualScale, RowExchangeable)):
                row["mc"] = mc_two_sample(case, rng)
            # END t1vec
            # BEGIN t2reg
            elif isinstance(case.dgp, LinearVec) and isinstance(case.contract, (NamedCoef, HuberCoef)):
                mc = mc_regression(case, rng)
                if mc is not None:
                    row["mc"] = mc
            # END t2reg
            # BEGIN t2glm
            elif isinstance(case.dgp, GlmVec) and isinstance(case.contract, NamedCoef):
                row["mc"] = mc_glm(case, rng)
            # END t2glm
        rows.append(row)

    summary = {}
    for name in TOOLS:
        cnt = Counter((r["label"], r[name]) for r in rows)
        holds = sum(1 for r in rows if r["label"] == "holds")
        fails = sum(1 for r in rows if r["label"] == "fails")
        bad = sum(1 for r in rows if r["label"] == "malformed")
        summary[name] = {
            "holds": holds,
            "holds_certified": cnt["holds", "CERTIFIED"],
            "holds_unknown": cnt["holds", "UNKNOWN"],
            "holds_refuted": cnt["holds", "REFUTED"],
            "fails": fails,
            "fails_certified": cnt["fails", "CERTIFIED"],
            "fails_unknown": cnt["fails", "UNKNOWN"],
            "fails_refuted": cnt["fails", "REFUTED"],
            "malformed": bad,
            "malformed_detected": cnt["malformed", "INVALID_INPUT"],
            "wellformed_flagged_invalid": sum(cnt[lab, "INVALID_INPUT"] for lab in ("holds", "fails")),
            "per_category": {
                cat: {
                    "holds": sum(1 for r in rows if r["category"] == cat and r["label"] == "holds"),
                    "holds_certified": sum(1 for r in rows if r["category"] == cat and r["label"] == "holds" and r[name] == "CERTIFIED"),
                    "fails": sum(1 for r in rows if r["category"] == cat and r["label"] == "fails"),
                    "fails_refuted": sum(1 for r in rows if r["category"] == cat and r["label"] == "fails" and r[name] == "REFUTED"),
                    "unsound": sum(1 for r in rows if r["category"] == cat and (
                        (r["label"] == "holds" and r[name] == "REFUTED") or (r["label"] == "fails" and r[name] == "CERTIFIED"))),
                }
                for cat in CATEGORIES
            },
        }
        s = summary[name]
        s["unsound"] = s["holds_refuted"] + s["fails_certified"]
        s["recall_certify"] = s["holds_certified"] / s["holds"]
        s["recall_refute"] = s["fails_refuted"] / s["fails"]

    mc_rows = [r for r in rows if "mc" in r]
    mc_bad = label_conflicts(mc_rows)
    OUT.mkdir(exist_ok=True)
    (OUT / "rq1_rq2.json").write_text(json.dumps(
        {"n_cases": len(rows), "summary": summary, "mc_checked": len(mc_rows), "mc_label_conflicts": mc_bad, "cases": rows},
        indent=2, default=str))
    (OUT / "rq1_rq2.tex").write_text(_tex(summary, rows))

    for name, s in summary.items():
        print(f"{name:8s} holds C/U/R {s['holds_certified']}/{s['holds_unknown']}/{s['holds_refuted']} of {s['holds']}  "
              f"fails C/U/R {s['fails_certified']}/{s['fails_unknown']}/{s['fails_refuted']} of {s['fails']}  "
              f"malformed {s['malformed_detected']}/{s['malformed']}  unsound {s['unsound']}")
    print(f"Monte Carlo label checks: {len(mc_rows)} cases, conflicts: {mc_bad}")
    for r in rows:
        if r["label"] != "malformed" and r["dgptype"] not in ("CERTIFIED", "REFUTED"):
            print(f"  dgptype UNKNOWN on {r['label']:5s} {r['id']}")
    # BEGIN t2reg
    off = [(r["id"], T2REG_EXPECTED[r["id"]], r["dgptype"]) for r in rows
           if r["id"] in T2REG_EXPECTED and r["dgptype"] != T2REG_EXPECTED[r["id"]]]
    print(f"t2reg: {sum(r['id'] in T2REG_EXPECTED for r in rows)} cases, verdicts differing from the expected ones: {off}")
    # END t2reg


def _tex(summary: dict, rows: list[dict]) -> str:
    nice = {"dgptype": r"\dgptype{}", "local": "local (sound)", "tags": "tag conjunction"}
    lines = [
        r"\begin{tabular}{lrrrrrrrr}",
        r"\toprule",
        r" & \multicolumn{3}{c}{valid specs} & \multicolumn{3}{c}{invalid specs} & & \\",
        r"\cmidrule(lr){2-4}\cmidrule(lr){5-7}",
        r"Checker & \textsc{C} & \textsc{U} & \textsc{R} & \textsc{C} & \textsc{U} & \textsc{R} & malformed & unsound \\",
        r"\midrule",
    ]
    for name, s in summary.items():
        lines.append(
            f"{nice[name]} & {s['holds_certified']} & {s['holds_unknown']} & {s['holds_refuted']} & "
            f"{s['fails_certified']} & {s['fails_unknown']} & {s['fails_refuted']} & "
            f"{s['malformed_detected']}/{s['malformed']} & {s['unsound']} \\\\")
    lines += [r"\bottomrule", r"\end{tabular}", ""]
    lines += [
        "% per-category: certified valid / refuted invalid (unsound)",
        r"\begin{tabular}{l" + "c" * len(CATEGORIES) + "}",
        r"\toprule",
        "Checker & " + " & ".join(c.capitalize() for c in CATEGORIES) + r" \\",
        r"\midrule",
    ]
    for name, s in summary.items():
        cells = []
        for cat in CATEGORIES:
            p = s["per_category"][cat]
            cell = f"{p['holds_certified']}/{p['holds']}, {p['fails_refuted']}/{p['fails']}"
            if p["unsound"]:
                cell += f" ({p['unsound']})"
            cells.append(cell)
        lines.append(f"{nice[name]} & " + " & ".join(cells) + r" \\")
    lines += [r"\bottomrule", r"\end{tabular}", ""]
    return "\n".join(lines)


if __name__ == "__main__":
    main()
