"""Tier 2 (t2glm): population GLM coefficients (`GlmVec`, `NamedCoef("glm_coef", j, v)`)."""

from fractions import Fraction as F

import numpy as np
import pytest
from scipy import special

from dgptype import (
    Bernoulli,
    Const,
    Draw,
    GlmFamily,
    GlmVec,
    NamedCoef,
    Normal,
    Scale,
    Uniform,
    Verdict,
    check,
    sample_glm,
)

C, R, U, I = Verdict.CERTIFIED, Verdict.REFUTED, Verdict.UNKNOWN, Verdict.INVALID_INPUT

BL = GlmFamily("binomial_logit")
PL = GlmFamily("poisson_log")
NB = GlmFamily("nb2_log", 2)


def Un(id_, a=-1, b=1):
    return Draw(id_, Uniform(a, b))


def Nm(id_):
    return Draw(id_, Normal(0, 1))


Z = Draw("z", Bernoulli(F(1, 2)))


# ------------------------------------------------------------------ JSON shape
def test_json_shape():
    q = GlmVec(10, NB, [Un("x")], F(1, 2), [1])
    j = q.to_json()
    assert j["kind"] == "glm_vec" and j["n"] == 10
    assert j["family"] == {"kind": "nb2_log", "theta": {"num": 2, "den": 1}}
    assert j["xs"] == [Un("x").to_json()]
    assert j["beta0"] == {"num": 1, "den": 2} and j["beta"] == [{"num": 1, "den": 1}]
    assert BL.to_json() == {"kind": "binomial_logit"}
    assert NamedCoef("glm_coef", 1, F(1, 2)).to_json() == {
        "kind": "named_coef", "name": "glm_coef", "j": 1, "val": {"num": 1, "den": 2}}
    with pytest.raises(ValueError):
        GlmFamily("nb2_log").to_json()


# ------------------------------------------------------------------ CERTIFIED / REFUTED
@pytest.mark.parametrize("fam,xs,b0,beta", [
    (BL, [Un("x")], F(1, 2), [-1]),
    (BL, [Un("x"), Z], 0, [1, F(-1, 2)]),
    (PL, [Un("x", 0, 1), Z], F(1, 2), [F(1, 2), F(-1, 2)]),
    (NB, [Un("x")], 1, [F(1, 2)]),
])
def test_true_coefficients_certified_wrong_refuted(fam, xs, b0, beta):
    q = GlmVec(200, fam, xs, b0, beta)
    coefs = [b0] + list(beta)
    for j, v in enumerate(coefs):
        assert check(q, NamedCoef("glm_coef", j, v)) is C
        assert check(q, NamedCoef("glm_coef", j, F(v) + F(1, 3))) is R


def test_coefficient_is_exact_rational():
    q = GlmVec(200, BL, [Un("x")], 0, [F(1, 3)])
    assert check(q, NamedCoef("glm_coef", 1, F(1, 3))) is C
    assert check(q, NamedCoef("glm_coef", 1, F(333333, 1000000))) is R


# ------------------------------------------------------------------ UNKNOWN (sound incompleteness)
def test_unbounded_regressor_unknown():
    for fam in (BL, PL, NB):
        q = GlmVec(200, fam, [Nm("x")], 0, [F(1, 4)])
        assert check(q, NamedCoef("glm_coef", 1, F(1, 4))) is U
        assert check(q, NamedCoef("glm_coef", 1, 1)) is U


def test_collinear_or_constant_design_unknown():
    collinear = GlmVec(200, BL, [Un("x"), Scale(2, Un("x"))], F(1, 2), [F(1, 2), F(1, 4)])
    assert check(collinear, NamedCoef("glm_coef", 1, F(1, 2))) is U
    assert check(collinear, NamedCoef("glm_coef", 1, 7)) is U
    const = GlmVec(200, BL, [Const(1)], F(1, 2), [F(1, 2)])
    assert check(const, NamedCoef("glm_coef", 1, F(1, 2))) is U


def test_out_of_range_index_and_other_estimand_unknown():
    q = GlmVec(200, BL, [Un("x")], F(1, 2), [-1])
    assert check(q, NamedCoef("glm_coef", 2, 0)) is U
    assert check(q, NamedCoef("ols_coef", 1, -1)) is U


# ------------------------------------------------------------------ INVALID_INPUT
@pytest.mark.parametrize("q", [
    GlmVec(200, BL, [Un("x")], 0, [1, 2]),  # beta length mismatch
    GlmVec(0, PL, [Un("x")], 0, [1]),  # n = 0
    GlmVec(200, PL, [], 0, []),  # no regressors
    GlmVec(200, GlmFamily("nb2_log", 0), [Un("x")], 0, [1]),  # theta = 0
    GlmVec(200, GlmFamily("nb2_log", -1), [Un("x")], 0, [1]),  # theta < 0
])
def test_malformed_invalid(q):
    assert check(q, NamedCoef("glm_coef", 1, 1)) is I


def test_malformed_regressor_invalid():
    q = GlmVec(200, BL, [Draw("x", Uniform(1, 0))], 0, [1])
    assert check(q, NamedCoef("glm_coef", 1, 1)) is I


# ------------------------------------------------------------------ sampler
def test_sampler_shapes_and_validation():
    rng = np.random.default_rng(0)
    x, y = sample_glm(GlmVec(500, BL, [Un("x"), Z], 0, [1, 1]), rng)
    assert x.shape == (500, 2) and y.shape == (500,)
    assert set(np.unique(y)) <= {0.0, 1.0}
    for bad in (GlmVec(0, BL, [Un("x")], 0, [1]), GlmVec(5, BL, [], 0, []),
                GlmVec(5, BL, [Un("x")], 0, [1, 2]), GlmVec(5, GlmFamily("nb2_log", 0), [Un("x")], 0, [1]),
                GlmVec(5, GlmFamily("probit"), [Un("x")], 0, [1])):
        with pytest.raises(ValueError):
            sample_glm(bad, rng)


@pytest.mark.parametrize("fam", [BL, PL, NB])
def test_sampler_conditional_mean(fam):
    """E[y | x] = mu(eta): check the bin-wise mean of y against mu at the bin centre."""
    rng = np.random.default_rng(1)
    q = GlmVec(400_000, fam, [Un("x")], F(1, 2), [F(1, 2)])
    x, y = sample_glm(q, rng)
    x = x[:, 0]
    for lo in (-1.0, -0.5, 0.0, 0.5):
        m = (x >= lo) & (x < lo + 0.5)
        eta = 0.5 + 0.5 * x[m]
        mu = special.expit(eta) if fam.kind == "binomial_logit" else np.exp(eta)
        diff = y[m].mean() - mu.mean()
        se = y[m].std(ddof=1) / np.sqrt(m.sum())
        assert abs(diff) < 5 * se


def test_sampler_nb2_variance():
    """Var(y | x) = mu + mu^2 / theta for NB2; check at a fixed linear predictor."""
    rng = np.random.default_rng(2)
    q = GlmVec(400_000, NB, [Const(0)], F(1, 2), [1])
    _, y = sample_glm(q, rng)
    mu = np.exp(0.5)
    assert abs(y.mean() - mu) < 5 * y.std() / np.sqrt(len(y))
    assert abs(y.var() - (mu + mu * mu / 2)) / (mu + mu * mu / 2) < 0.03


def test_sampler_poisson_dispersion():
    rng = np.random.default_rng(3)
    _, y = sample_glm(GlmVec(400_000, PL, [Const(0)], F(1, 2), [1]), rng)
    mu = np.exp(0.5)
    assert abs(y.var() - mu) / mu < 0.03
