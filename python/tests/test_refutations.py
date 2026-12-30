"""Refutation of claims that contradict a fact the checker derives: too few clusters, a wrong
estimand value, a missing regression moment, the slope of an endogenous
regression, and unequal arms claimed exchangeable."""
from __future__ import annotations

from fractions import Fraction as F

import pytest

from dgptype import (
    GLM,
    IID,
    Add,
    BanditOPE,
    Bernoulli,
    Clip,
    Clustered,
    ClusterIndep,
    ClusterLinear,
    Component,
    Conj,
    Const,
    ConstantBroadcast,
    Draw,
    Exp,
    Gamma,
    HuberCoef,
    IIDVec,
    LinearClustered,
    LinearVec,
    Logistic,
    Mul,
    MultinomialLogit,
    NamedCoef,
    NamedTarget,
    Normal,
    PotentialOutcomes,
    RowExchangeable,
    Scale,
    SqrtScale,
    StudentT,
    SurvivalCox,
    Tanh,
    TwoSample,
    Uniform,
    Verdict,
    check,
)

C, R, U = Verdict.CERTIFIED, Verdict.REFUTED, Verdict.UNKNOWN
X, E, V = (Draw(i, Normal(0, 1)) for i in "xev")
B = Draw("b", Uniform(-1, 1))
OVERLAP = Clip(Logistic(X), F(1, 10), F(9, 10))


@pytest.mark.parametrize("q", [
    IID(30, X),
    IIDVec(30, [X, E]),
    LinearVec(30, [X], 0, [1], E),
    PotentialOutcomes(30, X, OVERLAP, E, V),
    GLM(30, B, B, 1),
    BanditOPE(30, OVERLAP, E),
    SurvivalCox(30, [B], 0, [1], Draw("c", Gamma(1))),
    MultinomialLogit(30, [B], [B]),
    Clustered(30, 50, "cluster", V, E),
    LinearClustered(30, 50, "cluster", 0, 1, X, V, E),
    ClusterLinear([50] * 30, [], 0, 1, X, E),
    TwoSample(10, 20, X, B),
], ids=lambda q: type(q).__name__)
def test_cluster_count(q):
    assert check(q, ClusterIndep(30)) is C
    assert check(q, ClusterIndep(31)) is R


def test_broadcast_cluster_count():
    single = ConstantBroadcast(1, 5, Normal(0, 1))
    assert check(single, ClusterIndep(1)) is U
    assert check(single, ClusterIndep(2)) is R


def test_count_refutes_inside_composite_contracts():
    assert check(IID(30, X), Conj(RowExchangeable(), ClusterIndep(31))) is R
    assert check(IIDVec(30, [X, E]), Component(1, ClusterIndep(31))) is R


@pytest.mark.parametrize(("q", "name", "value"), [
    (IID(10, Add(X, Const(2))), "mean", 2),
    (LinearClustered(30, 5, "cluster", 0, F(3, 2), X, V, E), "ols_slope", F(3, 2)),
    (ClusterLinear([5] * 30, [], 0, F(3, 2), X, E), "ols_slope", F(3, 2)),
    (PotentialOutcomes(10, X, OVERLAP, E, Add(E, Const(2))), "ate", 2),
    (TwoSample(10, 10, Add(X, Const(2)), E), "mean_diff", 2),
    (GLM(10, B, B, 2), "glm_slope", 2),
    (BanditOPE(10, OVERLAP, Add(E, Const(2))), "policy_value", 2),
], ids=lambda p: p if isinstance(p, str) else None)
def test_estimand_value(q, name, value):
    assert check(q, NamedTarget(name, value)) is C
    assert check(q, NamedTarget(name, value + F(1, 1000))) is R
    assert check(q, NamedTarget("no_such_target", value)) is U


def test_wrong_value_needs_an_identified_estimand():
    endogenous = ClusterLinear([5] * 30, [], 0, 1, X, Add(X, E))  # slope 2, not beta1
    assert check(endogenous, NamedTarget("ols_slope", 1)) is R
    assert check(endogenous, NamedTarget("ols_slope", 2)) is U
    unknown_mean = IID(10, Exp(X))
    assert check(unknown_mean, NamedTarget("mean", 1)) is U
    unbounded = GLM(10, X, X, 2)
    assert check(unbounded, NamedTarget("glm_slope", 2)) is R
    assert check(unbounded, NamedTarget("glm_slope", 3)) is R


def test_regression_moments():
    def lv(x, u):
        return LinearVec(100, [E, x], 0, [1, 2], u)

    t1, t2, t3 = (Draw("t", StudentT(nu)) for nu in (1, 2, 3))
    ols, median, huber = NamedCoef("ols_coef", 2, 2), NamedCoef("median_coef", 2, 2), HuberCoef(1, 2, 2)
    # OLS needs x and u in L^2
    for heavy in (t1, t2):
        assert check(lv(heavy, V), ols) is R
        assert check(lv(X, heavy), ols) is R
    assert check(lv(t3, V), ols) is C
    assert check(lv(X, t3), ols) is C
    # median and Huber need x in L^1 and nothing of the error
    for robust in (median, huber):
        assert check(lv(t1, V), robust) is R
        assert check(lv(t2, V), robust) is C
        assert check(lv(X, t1), robust) is C


def test_exchangeability_of_unequal_arms():
    def exch(e1, e2):
        return check(TwoSample(1, 1, e1, e2), RowExchangeable())

    assert exch(X, E) is C
    assert exch(X, Add(E, Const(1))) is R  # means differ
    assert exch(X, Scale(2, E)) is R  # variances differ
    assert exch(X, Draw("w", Uniform(-1, 1))) is U  # EqualLaw is undecided


W, A = Draw("w", Normal(0, 1)), Draw("a", Normal(0, 1))
XW = Add(SqrtScale(F(1, 2), A), SqrtScale(F(1, 2), W))
CUBE = Mul(W, Mul(W, W))


def _slope_verdicts(u, x=XW):
    """Verdicts for a claimed slope below, at and above the declared 3/2."""
    q = ClusterLinear([5] * 30, ["a"], 0, F(3, 2), x, u)
    return tuple(check(q, NamedTarget("ols_slope", v)) for v in (1, F(3, 2), 2))


@pytest.mark.parametrize(("u", "expected"), [
    # Cov(x, u) > 0: the slope is above 3/2, by an amount the checker does not compute
    (Add(E, Scale(F(1, 10), CUBE)), (R, R, U)),
    (Add(E, Mul(Mul(W, W), W)), (R, R, U)),
    (Add(E, Tanh(XW)), (R, R, U)),
    (Add(E, Mul(XW, Mul(XW, XW))), (R, R, U)),
    (Add(E, Add(CUBE, A)), (R, R, U)),
    # Cov(x, u) < 0: the slope is below 3/2
    (Add(E, Scale(F(-1, 10), CUBE)), (U, R, R)),
    (Add(E, Scale(-1, Exp(W))), (U, R, R)),
    # opposite signs, an even power (true slope 3/2) and a zero coefficient decide nothing
    (Add(E, Add(CUBE, Scale(-1, A))), (U, U, U)),
    (Add(E, Add(Mul(W, W), Const(-1))), (U, U, U)),
    (Add(E, Scale(0, W)), (U, U, U)),
    # the error is not in L^2, so no slope claim is decided by this rule
    (Add(E, Mul(Draw("t", StudentT(2)), W)), (U, U, U)),
    # exogenous errors keep their exact verdicts
    (Add(E, Mul(XW, V)), (R, C, R)),
])
def test_endogenous_slope_sign(u, expected):
    assert _slope_verdicts(u) == expected


def test_endogenous_slope_sign_follows_the_regressor():
    assert _slope_verdicts(Add(E, W), x=Scale(-1, W)) == (U, R, R)
    assert _slope_verdicts(Add(E, W), x=Exp(W)) == (R, R, U)
    # w enters x with both signs: not a monotone function of w term by term
    assert _slope_verdicts(Add(E, W), x=Add(W, Scale(F(-1, 2), CUBE))) == (U, U, U)
    # degenerate shared draw: Var(x) = 0
    b = Draw("w", Bernoulli(1))
    assert _slope_verdicts(Add(E, b), x=b)[1] is not C


def test_endogenous_slope_sign_linear_clustered():
    q = LinearClustered(30, 5, "cluster", 0, F(3, 2), W, V, Add(E, CUBE))
    assert check(q, NamedTarget("ols_slope", F(3, 2))) is R
    assert check(q, NamedTarget("ols_slope", 2)) is U
