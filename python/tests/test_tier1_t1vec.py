"""Tier 1 (t1vec): vector rows, Gaussian / jointly Gaussian laws, equal law / equal scale."""

from fractions import Fraction as F

import numpy as np
import pytest
from scipy import stats

from dgptype import (
    IID,
    Add,
    Bernoulli,
    Bounded,
    Clip,
    ClusterIndep,
    Component,
    Const,
    Draw,
    EqualLaw,
    EqualScale,
    Exp,
    Gaussian,
    HasSupport,
    IIDVec,
    InLp,
    JointlyGaussian,
    Mul,
    Normal,
    RowExchangeable,
    ScalarDGP,
    Scale,
    SqrtScale,
    StudentT,
    TwoSample,
    Uniform,
    Verdict,
    check,
    sample_two_sample,
    sample_vec,
)

C, R, U, I = Verdict.CERTIFIED, Verdict.REFUTED, Verdict.UNKNOWN, Verdict.INVALID_INPUT


def N(id_, mu=0, s=1):
    return Draw(id_, Normal(mu, s))


def Un(id_, a=-1, b=1):
    return Draw(id_, Uniform(a, b))


# x and y = x/2 + sqrt(3)/2 w: standard normals with correlation 1/2
PAIR = [N("x"), Add(Scale(F(1, 2), N("x")), SqrtScale(F(3, 4), N("w")))]


# ------------------------------------------------------------------ JSON shape
def test_json_keys():
    assert IIDVec(3, PAIR).to_json()["kind"] == "iid_vec"
    assert IIDVec(3, PAIR).to_json()["exprs"][0] == N("x").to_json()
    assert Component(1, Bounded()).to_json() == {"kind": "component", "j": 1, "contract": {"kind": "bounded"}}
    assert Gaussian().to_json() == {"kind": "gaussian"}
    assert JointlyGaussian().to_json() == {"kind": "jointly_gaussian"}
    assert EqualLaw().to_json() == {"kind": "equal_law"}
    assert EqualScale().to_json() == {"kind": "equal_scale"}


# ------------------------------------------------------------------ vector rows
def test_vec_structure():
    q = IIDVec(100, PAIR)
    assert check(q, RowExchangeable()) is C
    assert check(q, ClusterIndep(40)) is C
    assert check(q, ClusterIndep(100)) is C
    assert check(q, ClusterIndep(101)) is U  # incomplete, never wrongly certified


def test_vec_components():
    q = IIDVec(50, [N("x"), Un("u")])
    assert check(q, Component(1, HasSupport(-1, 1))) is C
    assert check(q, Component(0, HasSupport(-5, 5))) is R
    assert check(q, Component(0, Bounded())) is R
    assert check(q, Component(1, Bounded())) is C
    assert check(IIDVec(50, [N("x"), Draw("t", StudentT(3))]), Component(1, InLp(2))) is C
    assert check(q, Component(7, Bounded())) is U  # no such component
    # nested component structure and conjunction
    assert check(q, Component(1, RowExchangeable())) is C


def test_vec_invalid():
    assert check(IIDVec(5, []), RowExchangeable()) is I
    assert check(IIDVec(0, PAIR), RowExchangeable()) is I
    assert check(IIDVec(5, [N("x"), Un("x", 0, 1)]), JointlyGaussian()) is I


# ------------------------------------------------------------------ Gaussian
def test_gaussian_scalar():
    assert check(ScalarDGP(Add(N("a"), Scale(2, N("b", 1, 1)))), Gaussian()) is C
    assert check(ScalarDGP(Const(3)), Gaussian()) is C
    assert check(IID(20, N("z", 1, 2)), Gaussian()) is C
    assert check(ScalarDGP(Add(Un("a"), Un("b"))), Gaussian()) is R
    assert check(ScalarDGP(Draw("b", Bernoulli(F(1, 2)))), Gaussian()) is R
    # bounded but not provably non-degenerate: sound incompleteness
    assert check(ScalarDGP(Clip(N("z"), -1, 1)), Gaussian()) is U
    assert check(ScalarDGP(Un("u", 0, 1)), Gaussian()) is R
    assert check(ScalarDGP(Mul(N("a"), N("b"))), Gaussian()) is U
    assert check(ScalarDGP(Exp(N("z"))), Gaussian()) is U


def test_jointly_gaussian():
    assert check(IIDVec(50, PAIR), JointlyGaussian()) is C
    assert check(IIDVec(50, [N("x"), Scale(-2, N("x"))]), JointlyGaussian()) is C
    assert check(IIDVec(50, [N("x"), Un("u")]), JointlyGaussian()) is R
    assert check(IIDVec(50, [N("x"), Scale(3, Add(Un("a"), Un("b")))]), JointlyGaussian()) is R
    assert check(IIDVec(50, [N("x"), Clip(N("y"), -1, 1)]), JointlyGaussian()) is U
    assert check(IIDVec(50, [N("x"), Mul(N("x"), N("y"))]), JointlyGaussian()) is U
    # a Gaussian marginal never refutes joint Gaussianity by itself
    assert check(IIDVec(50, PAIR), Component(1, Gaussian())) is C
    assert check(IIDVec(50, [N("x"), Un("u")]), Component(1, Gaussian())) is R
    # jointly Gaussian is only defined for vector rows
    assert check(ScalarDGP(N("z")), JointlyGaussian()) is U


# ------------------------------------------------------------------ equal law / equal scale
def test_equal_law():
    assert check(TwoSample(50, 60, N("a"), N("b")), EqualLaw()) is C
    assert check(TwoSample(50, 60, Add(N("a"), Un("c")), Add(N("b"), Un("d"))), EqualLaw()) is C
    assert check(TwoSample(50, 60, N("a"), N("a")), EqualLaw()) is C
    assert check(TwoSample(50, 60, N("a"), N("b", 1, 1)), EqualLaw()) is R
    assert check(TwoSample(50, 60, N("a", 0, 1), N("b", 0, 2)), EqualLaw()) is R
    # sound incompleteness: equal laws not related by renaming, and different laws with equal moments
    assert check(TwoSample(50, 60, Add(N("a"), N("b")), SqrtScale(2, N("c"))), EqualLaw()) is U
    assert check(TwoSample(50, 60, Un("a", -3, 3), N("b")), EqualLaw()) is U
    # a renaming that merges two independent draws changes the law
    assert check(TwoSample(50, 60, Add(N("a"), N("b")), Scale(2, N("c"))), EqualLaw()) is R
    assert check(TwoSample(50, 60, Add(N("a"), N("b")), Add(N("c"), N("c"))), EqualLaw()) is U  # shared draw


def test_equal_scale():
    assert check(TwoSample(50, 60, N("a", 0, 2), N("b", 3, 2)), EqualScale()) is C
    assert check(TwoSample(50, 60, Add(N("a"), N("b")), SqrtScale(2, N("c"))), EqualScale()) is C
    assert check(TwoSample(50, 60, N("a", 0, 1), N("b", 0, 2)), EqualScale()) is R
    assert check(TwoSample(50, 60, Un("a", -3, 3), SqrtScale(3, N("c"))), EqualScale()) is U
    assert check(ScalarDGP(N("z")), EqualScale()) is U


def test_two_sample_rows():
    renamed = TwoSample(50, 60, N("a"), N("b"))
    assert check(renamed, RowExchangeable()) is C
    assert check(TwoSample(50, 60, N("a"), N("a")), RowExchangeable()) is C  # pre-existing rule
    assert check(TwoSample(50, 60, N("a"), N("b", 1, 1)), RowExchangeable()) is U
    mixed = TwoSample(50, 60, N("a"), Un("b", 0, 1))
    assert check(mixed, ClusterIndep(100)) is C
    assert check(mixed, ClusterIndep(110)) is C
    assert check(mixed, ClusterIndep(120)) is U


def test_rq4_family_a_unchanged():
    # the pre-existing designs keep their verdicts
    assert check(IID(100, N("z")), RowExchangeable()) is C
    assert check(IID(30, N("z")), ClusterIndep(40)) is U  # unchanged: not refuted by the checker


# ------------------------------------------------------------------ sampler sanity
def test_sample_vec_shape_and_correlation():
    rng = np.random.default_rng(1)
    x = sample_vec(IIDVec(20000, PAIR), rng)
    assert x.shape == (20000, 2)
    assert abs(np.corrcoef(x[:, 0], x[:, 1])[0, 1] - 0.5) < 0.03
    assert abs(np.var(x[:, 1]) - 1) < 0.05
    # rows are independent: lag-1 correlation vanishes
    assert abs(np.corrcoef(x[:-1, 0], x[1:, 0])[0, 1]) < 0.03


def test_sample_vec_validation():
    rng = np.random.default_rng(0)
    with pytest.raises(ValueError):
        sample_vec(IIDVec(5, []), rng)
    with pytest.raises(ValueError):
        sample_vec(IIDVec(5, [N("x"), Un("x", 0, 1)]), rng)


def test_two_sample_rejects_id_clash_across_arms():
    # the checker answers INVALID when one ID has two laws across the arms; the sampler must agree
    clash = TwoSample(5, 5, N("x"), Un("x", 0, 1))
    assert check(clash, EqualLaw()) is I
    with pytest.raises(ValueError):
        sample_two_sample(clash, np.random.default_rng(0))


def test_sampler_agrees_with_jointly_gaussian_verdicts():
    rng = np.random.default_rng(2)
    # certified: every linear combination of a sample is consistent with a normal law
    x = sample_vec(IIDVec(5000, PAIR), rng)
    for a in ([1, 0], [0, 1], [1, -1], [3, 2]):
        assert stats.normaltest(x @ np.asarray(a, float)).pvalue > 1e-4
    # refuted: the (0, 1) combination of (normal, uniform) is uniform
    bad = sample_vec(IIDVec(5000, [N("x"), Un("u")]), rng)
    assert stats.normaltest(bad[:, 1]).pvalue < 1e-6
    assert np.all(np.abs(bad[:, 1]) <= 1)


def test_sampler_agrees_with_equal_law_and_scale_verdicts():
    rng = np.random.default_rng(3)
    # certified equal law: two-sample Kolmogorov-Smirnov does not reject
    a, b = sample_two_sample(TwoSample(4000, 4000, Add(N("a"), Un("c")), Add(N("b"), Un("d"))), rng)
    assert stats.ks_2samp(a, b).pvalue > 1e-4
    # refuted equal law (mean shift / Welch variance)
    a, b = sample_two_sample(TwoSample(4000, 4000, N("a"), N("b", 1, 1)), rng)
    assert stats.ks_2samp(a, b).pvalue < 1e-6
    a, b = sample_two_sample(TwoSample(4000, 4000, N("a", 0, 1), N("b", 0, 2)), rng)
    assert stats.ks_2samp(a, b).pvalue < 1e-6
    # equal scale holds across a mean shift; fails for Welch
    a, b = sample_two_sample(TwoSample(40000, 40000, N("a", 0, 2), N("b", 3, 2)), rng)
    assert abs(np.var(a) / np.var(b) - 1) < 0.05
    a, b = sample_two_sample(TwoSample(40000, 40000, Add(N("a"), N("b")), SqrtScale(2, N("c"))), rng)
    assert abs(np.var(a) / np.var(b) - 1) < 0.05
    a, b = sample_two_sample(TwoSample(40000, 40000, N("a", 0, 1), N("b", 0, 2)), rng)
    assert np.var(b) / np.var(a) > 3
