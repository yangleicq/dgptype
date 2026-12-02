"""Tier 2 (t2reg): vector linear regression and the ols_coef / median_coef / huber_coef estimands."""

from fractions import Fraction as F

import numpy as np
import pytest

from dgptype import (
    Add,
    ClusterIndep,
    ClusterLinear,
    Const,
    Draw,
    Exp,
    Gamma,
    HuberCoef,
    LinearVec,
    Logistic,
    Mul,
    NamedCoef,
    NamedTarget,
    Normal,
    RowExchangeable,
    Scale,
    StudentT,
    Tanh,
    Uniform,
    Verdict,
    check,
    sample_linear_vec,
)

C, R, U, I = Verdict.CERTIFIED, Verdict.REFUTED, Verdict.UNKNOWN, Verdict.INVALID_INPUT


def N(id_, mu=0, s=1):
    return Draw(id_, Normal(mu, s))


def Un(id_, a=-1, b=1):
    return Draw(id_, Uniform(a, b))


def T(id_, nu):
    return Draw(id_, StudentT(nu))


def ols(j, v):
    return NamedCoef("ols_coef", j, v)


def med(j, v):
    return NamedCoef("median_coef", j, v)


def hub(j, v, k=1):
    return HuberCoef(k, j, v)


def lv(xs, b0, b, u, n=200):
    return LinearVec(n, xs, b0, b, u)


X, E = N("x"), N("e")
Z1, Z2 = N("z1"), N("z2")
CORR = [Z1, Add(Scale(F(1, 2), Z1), Z2)]  # corr(x1, x2) = 1 / sqrt(5)
LAP = Add(Draw("la", Gamma(1)), Scale(-1, Draw("lb", Gamma(1))))  # Laplace(0, 1)
HET = Add(Const(1), Tanh(X))  # positive bounded scale 1 + tanh(x)


# ------------------------------------------------------------------ JSON shape
def test_json_shape():
    q = lv([X, Un("w")], F(1, 2), [2, F(-1, 3)], Mul(HET, E), n=7)
    j = q.to_json()
    assert j["kind"] == "linear_vec" and j["n"] == 7
    assert j["xs"] == [X.to_json(), Un("w").to_json()]
    assert len(j["beta"]) == 2 and j["u"] == Mul(HET, E).to_json()
    assert ols(1, 2).to_json()["kind"] == "named_coef" and ols(1, 2).to_json()["name"] == "ols_coef"
    assert ols(1, 2).to_json()["j"] == 1 and med(0, 1).to_json()["name"] == "median_coef"
    h = hub(2, F(1, 3), F(3, 2)).to_json()
    assert h["kind"] == "huber_coef" and h["j"] == 2


# ------------------------------------------------------------------ ols_coef
OLS_CASES = [
    # certified: independent zero-mean noise, affinely independent regressors
    (lv([X], 1, [2], E), ols(1, 2), C),
    (lv([X], 1, [2], E), ols(0, 1), C),
    (lv([X], 1, [2], Un("e")), ols(1, 2), C),
    (lv([X], 1, [2], Add(Draw("g", Gamma(2)), Const(-2))), ols(1, 2), C),  # skewed zero-mean noise
    (lv([X], 1, [2], T("e", 3)), ols(1, 2), C),
    (lv(CORR, 0, [1, -2], E), ols(1, 1), C),
    (lv(CORR, 0, [1, -2], E), ols(2, -2), C),
    (lv([Un("a"), Un("b", 0, 1)], F(1, 2), [3, -1], Scale(F(1, 2), E)), ols(2, -1), C),
    (lv([Z1, Add(Z1, Z2), Un("w")], 0, [1, 1, 1], E), ols(3, 1), C),
    # heteroskedastic noise h(x) * eps in either order
    (lv([X], 1, [2], Mul(HET, E)), ols(1, 2), C),
    (lv([X], 1, [2], Mul(E, HET)), ols(1, 2), C),
    (lv([X], 1, [2], Mul(HET, E)), ols(0, 1), C),
    # independent non-zero-mean noise: the intercept absorbs E u
    (lv([X], 1, [2], N("e", 3, 1)), ols(0, 4), C),
    (lv([X], 1, [2], N("e", 3, 1)), ols(1, 2), C),
    (lv([X], 1, [2], N("e", 3, 1)), ols(0, 1), R),
    # refuted: wrong value (slope or intercept)
    (lv([X], 1, [2], E), ols(1, 3), R),
    (lv([X], 1, [2], E), ols(0, 0), R),
    (lv([X], 1, [2], Mul(HET, E)), ols(1, F(3, 2)), R),
    (lv(CORR, 0, [1, -2], E), ols(2, 2), R),
    # refuted: j > K
    (lv([X], 1, [2], E), ols(2, 0), R),
    (lv(CORR, 0, [1, -2], E), ols(3, 0), R),
    # refuted: no unique solution (identical regressors / constant regressor)
    (lv([X, X], 0, [1, 1], E), ols(1, 1), R),
    (lv([X, Const(3)], 0, [1, 1], E), ols(1, 1), R),
    # UNKNOWN: collinear in a way the checker does not see, valid-but-outside-the-rules, false-but-unseen
    (lv([X, Scale(2, X)], 0, [1, 1], E), ols(1, 1), U),
    (lv([X, Mul(X, X)], 1, [1, 2], E), ols(2, 2), U),  # affinely independent, but nonlinear dependence
    (lv([X], 1, [1], Add(X, E)), ols(1, 1), U),  # false (the slope is 2), correctly not certified
    (lv([X], 1, [1], Add(X, E)), ols(1, 2), U),  # true, but u correlated with x is outside the rule
    (lv([X], 1, [2], Add(Mul(X, X), Const(-1))), ols(1, 2), U),  # uncorrelated dependent error
    (lv([X], 1, [2], T("e", 1)), ols(1, 2), U),  # Cauchy noise: y not in L2 (fails), not refuted
    (lv([T("x", 2)], 1, [2], E), ols(1, 2), U),  # t_2 regressor: not in L2
]


@pytest.mark.parametrize("q,c,v", OLS_CASES, ids=[f"ols{i}" for i in range(len(OLS_CASES))])
def test_ols_coef_verdicts(q, c, v):
    assert check(q, c) is v


# ------------------------------------------------------------------ median_coef / huber_coef
ROBUST_CASES = [
    # certified: symmetric noise independent of the regressors
    (lv([X], 1, [2], E), med(1, 2), C),
    (lv([X], 1, [2], E), med(0, 1), C),
    (lv([X], 1, [2], LAP), med(1, 2), C),
    (lv([X], 1, [2], T("e", 1)), med(1, 2), C),  # Cauchy: no moment of u needed
    (lv([X], 1, [2], T("e", 1)), med(0, 1), C),
    (lv([X], 1, [2], N("e", 3, 1)), med(0, 4), C),  # centre c = 3 moves the intercept
    (lv([X], 1, [2], Un("e", 0, 2)), med(0, 2), C),
    (lv(CORR, 0, [1, -2], T("e", 3)), med(2, -2), C),
    (lv([T("x", F(3, 2))], 1, [2], E), med(1, 2), C),  # regressor in L1 \ L2
    (lv([X], 1, [2], E), hub(1, 2), C),
    (lv([X], 1, [2], E), hub(0, 1), C),
    (lv([X], 1, [2], LAP), hub(1, 2, F(3, 2)), C),
    (lv([X], 1, [2], T("e", 1)), hub(1, 2), C),
    (lv([X], 1, [2], N("e", 3, 1)), hub(0, 4), C),
    (lv([X], 0, [1], Un("e")), hub(0, 0, F(1, 2)), C),
    (lv(CORR, 0, [1, -2], T("e", 3)), hub(2, -2, F(1, 2)), C),
    # refuted: wrong value
    (lv([X], 1, [2], E), med(0, 2), R),
    (lv([X], 1, [2], E), med(1, 3), R),
    (lv([X], 1, [2], N("e", 3, 1)), med(0, 1), R),
    (lv(CORR, 0, [1, -2], T("e", 3)), med(1, 2), R),
    (lv([X], 1, [2], E), hub(1, 1), R),
    (lv([X], 1, [2], N("e", 3, 1)), hub(0, 3), R),
    (lv(CORR, 0, [1, -2], T("e", 3)), hub(2, -1), R),
    # refuted: j > K, no unique solution
    (lv([X], 1, [2], E), med(2, 0), R),
    (lv([X], 1, [2], E), hub(5, 0), R),
    (lv([X, X], 0, [1, 1], E), med(1, 1), R),
    (lv([X, Const(3)], 0, [1, 1], E), med(1, 1), R),
    (lv([X, X], 0, [1, 1], E), hub(2, 1), R),
    # UNKNOWN: heteroskedastic (valid), asymmetric noise, correlated error, regressor not in L1
    (lv([X], 1, [2], Mul(HET, E)), med(1, 2), U),
    (lv([X], 1, [2], Mul(HET, E)), hub(1, 2), U),
    (lv([X], 1, [2], Draw("g", Gamma(2))), med(1, 2), U),  # slope is still 2 for skewed u
    (lv([X], 1, [2], Draw("g", Gamma(2))), med(0, 3), U),  # intercept is 1 + median(Gamma(2)) != 3
    (lv([X], 1, [2], Draw("g", Gamma(2))), hub(1, 2), U),
    (lv([X], 1, [1], Add(X, E)), med(1, 2), U),
    (lv([T("x", 1)], 1, [2], E), med(1, 2), U),
]


@pytest.mark.parametrize("q,c,v", ROBUST_CASES, ids=[f"rob{i}" for i in range(len(ROBUST_CASES))])
def test_median_huber_verdicts(q, c, v):
    assert check(q, c) is v


# ------------------------------------------------------------------ structure, exp non-degeneracy
def test_row_structure():
    q = lv([X], 1, [2], E, n=100)
    assert check(q, RowExchangeable()) is C
    assert check(q, ClusterIndep(40)) is C
    assert check(q, ClusterIndep(100)) is C
    assert check(lv([X], 1, [2], Mul(HET, E), n=100), ClusterIndep(40)) is C
    assert check(q, ClusterIndep(101)) is U  # incomplete, never wrongly certified
    assert check(lv(CORR, 0, [1, 1], E, n=10), RowExchangeable()) is C


def test_scalar_contracts_on_linear_vec_unknown():
    assert check(lv([X], 1, [2], E), NamedTarget("ols_slope", 2)) is U


def test_exp_nondegenerate_regressor():
    for g in (Exp, Tanh, Logistic):
        q = ClusterLinear([1] * 100, [], 0, 1, g(N("x")), N("e"))
        assert check(q, NamedTarget("ols_slope", 1)) is C
    # same regressor in the vector design
    assert check(lv([Exp(X)], 0, [1], E, n=100), ols(1, 1)) is C
    assert check(lv([Exp(X)], 0, [1], E, n=100), ols(1, 2)) is R
    # a degenerate transform is never certified (it is the constant e, collinear with the intercept)
    assert check(lv([Exp(Const(1))], 0, [1], E, n=100), ols(1, 1)) is U


# ------------------------------------------------------------------ INVALID_INPUT
def test_invalid_inputs():
    assert check(lv([X], 1, [2], E, n=0), ols(1, 2)) is I  # n < 1
    assert check(lv([], 1, [], E), ols(0, 1)) is I  # K = 0
    assert check(lv([X], 1, [2, 3], E), ols(1, 2)) is I  # len(beta) != K
    assert check(lv([X, N("w")], 1, [2], E), med(1, 2)) is I
    assert check(lv([X], 1, [2], Draw("e", Normal(0, 0))), med(1, 2)) is I  # ill-formed expression
    assert check(lv([Draw("x", Gamma(0))], 1, [2], E), hub(1, 2)) is I
    assert check(lv([X], 1, [2], Un("x", 0, 1)), ols(1, 2)) is I  # id x declared twice
    assert check(lv([X], 1, [2], E), hub(1, 2, 0)) is I  # k = 0
    assert check(lv([X], 1, [2], E), hub(1, 2, -1)) is I  # k < 0
    assert check(lv([X], 1, [2], E, n=0), RowExchangeable()) is I


# ------------------------------------------------------------------ sampler
def test_sample_shape_and_iid_rows():
    rng = np.random.default_rng(1)
    x, y = sample_linear_vec(lv(CORR, 1, [1, -2], E, n=20000), rng)
    assert x.shape == (20000, 2) and y.shape == (20000,)
    assert abs(np.corrcoef(x[:-1, 0], x[1:, 0])[0, 1]) < 0.03  # rows are independent
    assert abs(np.corrcoef(y[:-1], y[1:])[0, 1]) < 0.03


def test_sample_shared_draws_correlation():
    rng = np.random.default_rng(2)
    x, _ = sample_linear_vec(lv(CORR, 0, [1, 1], E, n=40000), rng)
    assert abs(np.corrcoef(x[:, 0], x[:, 1])[0, 1] - 1 / np.sqrt(5)) < 0.02
    assert abs(np.var(x[:, 1]) - 1.25) < 0.04
    # independent ids give independent columns
    x, _ = sample_linear_vec(lv([N("a"), N("b")], 0, [1, 1], E, n=40000), rng)
    assert abs(np.corrcoef(x[:, 0], x[:, 1])[0, 1]) < 0.02


def test_sample_y_is_the_linear_model():
    rng = np.random.default_rng(3)
    # u = x1 shares the draw with the first regressor: y = 1/2 + (3 + 1) x1 - 1/3 x2 exactly
    q = lv([N("a"), Un("b")], F(1, 2), [3, F(-1, 3)], N("a"), n=1000)
    x, y = sample_linear_vec(q, rng)
    np.testing.assert_allclose(y, 0.5 + 4 * x[:, 0] - x[:, 1] / 3, atol=1e-12)
    # heteroskedastic noise: Var(u | x) = h(x)^2
    x, y = sample_linear_vec(lv([X], 0, [0], Mul(HET, E), n=200000), rng)
    hx = 1 + np.tanh(x[:, 0])
    assert abs(np.mean((y / hx) ** 2) - 1) < 0.02
    assert abs(np.corrcoef(x[:, 0], y)[0, 1]) < 0.01  # uncorrelated with x ...
    assert abs(np.corrcoef(x[:, 0], y**2)[0, 1]) > 0.1  # ... but not independent of it


@pytest.mark.parametrize("q", [
    lv([X], 1, [2], E, n=0),
    lv([], 1, [], E),
    lv([X], 1, [2, 3], E),
    lv([X], 1, [2], Un("x", 0, 1)),
    lv([X], 1, [2], Draw("e", Normal(0, 0))),
])
def test_sample_validation(q):
    with pytest.raises(ValueError):
        sample_linear_vec(q, np.random.default_rng(0))


# ------------------------------------------------------------------ sampler vs certified verdicts
def _ols_fit(z, y):
    b = np.linalg.lstsq(z, y, rcond=None)[0]
    r = y - z @ b
    n = len(y)
    ai = np.linalg.inv(z.T @ z / n)
    meat = (z * (r * r)[:, None]).T @ z / n
    return b, np.sqrt(np.diag(ai @ meat @ ai) / n)


def _irls(z, y, weight):
    b = np.linalg.lstsq(z, y, rcond=None)[0]
    for _ in range(500):
        w = weight(y - z @ b)
        nb = np.linalg.solve((z * w[:, None]).T @ z, (z * w[:, None]).T @ y)
        done = np.max(np.abs(nb - b)) < 1e-10
        b = nb
        if done:
            break
    return b


def _lad_fit(z, y):
    n = len(y)
    b = _irls(z, y, lambda r: 1 / np.maximum(np.abs(r), 1e-9))
    r = y - z @ b
    h = 0.5 * 1.4826 * np.median(np.abs(r - np.median(r))) * n ** -0.2
    ai = np.linalg.inv((z * (np.abs(r) < h)[:, None] / h).T @ z / n)
    return b, np.sqrt(np.diag(ai @ (z.T @ z / n) @ ai) / n)


def _huber_fit(z, y, k):
    n = len(y)
    b = _irls(z, y, lambda r: np.minimum(1.0, k / np.maximum(np.abs(r), 1e-12)))
    r = y - z @ b
    ai = np.linalg.inv((z * (np.abs(r) < k)[:, None]).T @ z / n)
    meat = (z * (np.minimum(np.abs(r), k) ** 2)[:, None]).T @ z / n
    return b, np.sqrt(np.diag(ai @ meat @ ai) / n)


def _fit(q, fit, seed, n=60_000):
    x, y = sample_linear_vec(LinearVec(n, q.xs, q.beta0, q.beta, q.u), np.random.default_rng(seed))
    return fit(np.column_stack([np.ones(n), x]), y)


def _z(b, se, j, v):
    return (b[j] - float(v)) / se[j]


def test_least_squares_matches_ols_verdicts():
    for q, j, true, wrong in [
        (lv(CORR, 0, [1, -2], E), 2, -2, 2),
        (lv([X], 1, [2], Mul(HET, E)), 1, 2, F(3, 2)),
        (lv([X], 1, [2], Mul(HET, E)), 0, 1, 0),
    ]:
        assert check(q, ols(j, true)) is C and check(q, ols(j, wrong)) is R
        b, se = _fit(q, _ols_fit, 10)
        assert abs(_z(b, se, j, true)) < 4
        assert abs(_z(b, se, j, wrong)) > 10
    # correlated error: UNKNOWN verdict, but the sampler shows the slope is 2 (not beta = 1)
    q = lv([X], 1, [1], Add(X, E))
    b, se = _fit(q, _ols_fit, 11)
    assert abs(_z(b, se, 1, 2)) < 4 and abs(_z(b, se, 1, 1)) > 10


def test_lad_matches_median_verdicts():
    for q, j, true, wrong in [
        (lv([X], 1, [2], E), 1, 2, 3),
        (lv([X], 1, [2], N("e", 3, 1)), 0, 4, 1),
        (lv([X], 1, [2], T("e", 1)), 1, 2, F(5, 2)),  # Cauchy noise: OLS would not even exist
        (lv([X], 1, [2], LAP), 0, 1, 2),
        (lv(CORR, 0, [1, -2], T("e", 3)), 2, -2, -1),
    ]:
        assert check(q, med(j, true)) is C and check(q, med(j, wrong)) is R
        b, se = _fit(q, _lad_fit, 20)
        assert abs(_z(b, se, j, true)) < 4
        assert abs(_z(b, se, j, wrong)) > 10
    # asymmetric noise (UNKNOWN): the slope is still beta, the intercept is 1 + median(Gamma(2)) ~ 2.678
    q = lv([X], 1, [2], Draw("g", Gamma(2)))
    b, se = _fit(q, _lad_fit, 21)
    assert abs(_z(b, se, 1, 2)) < 4
    assert abs(b[0] - 2.6783469900166612) < 5 * se[0]
    assert abs(_z(b, se, 0, 3)) > 10


def test_huber_matches_huber_verdicts():
    for q, j, k, true, wrong in [
        (lv([X], 1, [2], E), 1, 1, 2, 1),
        (lv([X], 1, [2], N("e", 3, 1)), 0, 1, 4, 3),
        (lv([X], 1, [2], T("e", 1)), 1, 1, 2, F(5, 2)),
        (lv([X], 0, [1], Un("e")), 0, F(1, 2), 0, F(1, 4)),
        (lv(CORR, 0, [1, -2], T("e", 3)), 2, F(1, 2), -2, -1),
    ]:
        assert check(q, hub(j, true, k)) is C and check(q, hub(j, wrong, k)) is R
        b, se = _fit(q, lambda z, y, k=float(k): _huber_fit(z, y, k), 30)
        assert abs(_z(b, se, j, true)) < 4
        assert abs(_z(b, se, j, wrong)) > 10
    # asymmetric noise (UNKNOWN): the Huber slope is beta but the intercept is not beta0
    q = lv([X], 1, [2], Draw("g", Gamma(2)))
    b, se = _fit(q, lambda z, y: _huber_fit(z, y, 1.0), 31)
    assert abs(_z(b, se, 1, 2)) < 4 and abs(_z(b, se, 0, 1)) > 10


def test_median_differs_from_ols_for_skewed_noise():
    # OLS intercept is beta0 + E u = 3 and the median intercept beta0 + med u ~ 2.678 for u ~ Gamma(2)
    q = lv([X], 1, [2], Draw("g", Gamma(2)))
    b_ols, se_ols = _fit(q, _ols_fit, 40)
    b_lad, se_lad = _fit(q, _lad_fit, 41)
    assert abs(_z(b_ols, se_ols, 0, 3)) < 4
    assert abs(_z(b_lad, se_lad, 0, 3)) > 10


def test_collinear_design_is_rank_deficient():
    for xs in ([X, X], [X, Scale(2, X)], [X, Const(3)], [X, Add(X, Const(1))]):
        x, _ = sample_linear_vec(lv(xs, 0, [1, 1], E, n=5000), np.random.default_rng(50))
        z = np.column_stack([np.ones(len(x)), x])
        s = np.linalg.svd(z / np.sqrt(len(x)), compute_uv=False)
        assert s[-1] < 1e-8 * s[0]
