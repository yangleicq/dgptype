"""Case study: a proportional-hazards generator whose hazards are not proportional.

lifelines' `generate_hazard_rates(..., model="cox")` calls
`constant_coefficients(d, timelines, independent)`, whose third parameter is `constant`. With the
default `independent=0` the covariate effects can therefore vary over time, and with `independent=k > 0`
they are constant but none of them is zero.

1. The generated effects: how often one varies over time or is NaN, and how many are zero for `independent=2`.
2. Rejections of the proportional-hazards test (Bonferroni over 3 covariates, 5%) on datasets of 1000
   subjects, as released and with the argument passed by name. Seeds with a non-finite effect or
   hazard, a baseline hazard that is negative somewhere, or fewer than 100 events are skipped.
3. dgptype, on the effects of seed 1: under proportional hazards the change of the log hazard between
   two times does not depend on the covariates, `CondIndep([change], X, [])`; a covariate requested to
   have no effect is independent of the covariate part of the log hazard.

Run from python/:  uv run --with lifelines==0.30.3 python ../eval/lifelines_cox.py
Output: eval/results/lifelines_cox.json
"""
from __future__ import annotations

import json
import pathlib
import warnings
from fractions import Fraction as F
from functools import reduce

import numpy as np
from dgptype import IID, Add, CondIndep, Const, Draw, Gamma, Scale, check

RESULTS = pathlib.Path(__file__).resolve().parent / "results" / "lifelines_cox.json"
TIMES = np.linspace(0, 10, 1000)
D = 3
X = [Draw(f"x{j}", Gamma(1)) for j in range(D)]  # generate_covariates draws Exp(1)


def effects(seed: int, **kwargs) -> np.ndarray:
    """Covariate effects over time, shape (len(TIMES), D)."""
    from lifelines.generate_datasets import generate_hazard_rates

    np.random.seed(seed)
    _, coefficients, _ = generate_hazard_rates(1, D, TIMES, model="cox", **kwargs)
    return coefficients.iloc[:, :D].to_numpy()


def ph_rejections(reps: int) -> dict:
    from lifelines import CoxPHFitter
    from lifelines import generate_datasets as g
    from lifelines.statistics import proportional_hazard_test

    warnings.filterwarnings("ignore")
    skipped = {"non_finite": 0, "negative_baseline": 0, "few_events": 0}
    used = rejected = 0
    for seed in range(reps):
        np.random.seed(seed)
        hazards, coefficients, covariates = g.generate_hazard_rates(1000, D, TIMES, model="cox")
        if not (np.isfinite(coefficients.to_numpy()).all() and np.isfinite(hazards.to_numpy()).all()):
            skipped["non_finite"] += 1
            continue
        if (coefficients.iloc[:, D] < 0).any():
            skipped["negative_baseline"] += 1
            continue
        t = g.generate_random_lifetimes(hazards, TIMES)[:, 0]
        event = np.isfinite(t)
        if event.sum() < 100:
            skipped["few_events"] += 1
            continue
        df = covariates.set_axis([f"x{j}" for j in range(D)], axis=1)
        df["t"], df["event"] = np.where(event, t, TIMES[-1]), event
        model = CoxPHFitter().fit(df, "t", "event")
        p = proportional_hazard_test(model, df, time_transform="identity").p_value
        used += 1
        rejected += bool((np.asarray(p) < 0.05 / D).any())
    return {"seeds": reps, "skipped": skipped, "used": used, "rejected": rejected, "rejection_rate": rejected / used}


def linear(b: np.ndarray):
    """The affine expression b'x, with the effects rounded to three decimals."""
    terms = [Scale(F(f"{c:.3f}"), x) for c, x in zip(b, X, strict=True) if F(f"{c:.3f}")]
    return reduce(Add, terms) if terms else Const(0)


def main() -> None:
    import lifelines
    from lifelines import generate_datasets as g

    released = g.constant_coefficients
    q = IID(1000, X[0])

    def proportional(b: np.ndarray) -> str:
        change = linear(np.round(b[800], 3) - np.round(b[200], 3))  # t = 8 against t = 2
        return check(q, CondIndep([change], X, [])).name

    def ignores(b: np.ndarray) -> list[str]:
        return [check(q, CondIndep([linear(b[200])], [x], [])).name for x in X]

    out: dict = {"lifelines": lifelines.__version__}
    for name in ("released", "argument passed by name"):
        g.constant_coefficients = (
            released if name == "released" else lambda d, t, independent: released(d, t, independent=independent))
        default = [effects(s) for s in range(500)]
        two = [effects(s, independent=2) for s in range(500)]
        out[name] = {
            "share_time_varying": float(np.mean([(np.nanmax(b, axis=0) - np.nanmin(b, axis=0) > 1e-3).any()
                                                 for b in default])),
            "share_with_nan": float(np.mean([np.isnan(b).any() for b in default])),
            "mean_zero_effects_independent_2": float(np.mean([(np.abs(b).max(axis=0) == 0).sum() for b in two])),
            "ph_test": ph_rejections(500),
            "dgptype_seed_1": {"effects_t2": default[1][200].round(3).tolist(), "effects_t8": default[1][800].round(3).tolist(),
                               "proportional": proportional(default[1]), "independent_2_ignores": ignores(two[1])},
        }
        print(name, json.dumps(out[name]), flush=True)
    RESULTS.write_text(json.dumps(out, indent=2) + "\n")


if __name__ == "__main__":
    main()
