"""Tests for Tier 0 extensions: Abs, Ncdf, Sin, Ind, Center, product/square/odd means, IID mean target."""

from fractions import Fraction as F

import numpy as np

from dgptype import (
    IID,
    Abs,
    Add,
    Bernoulli,
    Bounded,
    Center,
    ClusterIndep,
    ClusterLinear,
    Conj,
    Const,
    DesignInLp,
    Draw,
    Exp,
    Gamma,
    HasSupport,
    Ind,
    InLp,
    Mul,
    NamedTarget,
    Ncdf,
    Normal,
    RowExchangeable,
    ScalarDGP,
    Scale,
    Sin,
    StudentT,
    Tanh,
    Uniform,
    Verdict,
    check,
    sample,
)


def test_abs_support_moments_and_bounded():
    u_mix = Draw("u", Uniform(-3, 2))
    assert check(ScalarDGP(Abs(u_mix)), HasSupport(0, 3)) is Verdict.CERTIFIED
    assert check(ScalarDGP(Abs(u_mix)), HasSupport(0, 2)) is Verdict.UNKNOWN
    assert check(ScalarDGP(Abs(Draw("u", Uniform(1, 3)))), HasSupport(1, 3)) is Verdict.CERTIFIED
    assert check(ScalarDGP(Abs(Draw("u", Uniform(-5, -2)))), HasSupport(2, 5)) is Verdict.CERTIFIED
    assert check(ScalarDGP(Abs(u_mix)), Bounded()) is Verdict.CERTIFIED
    assert check(ScalarDGP(Abs(Draw("z", Normal(0, 1)))), Bounded()) is Verdict.REFUTED
    assert check(ScalarDGP(Abs(Draw("t", StudentT(3)))), InLp(2)) is Verdict.CERTIFIED
    assert check(ScalarDGP(Abs(Draw("t", StudentT(3)))), InLp(3)) is Verdict.REFUTED


def test_ncdf_enclosure_and_bounded():
    z = Draw("z", Normal(0, 1))
    assert check(ScalarDGP(Ncdf(z)), HasSupport(0, 1)) is Verdict.CERTIFIED
    assert check(ScalarDGP(Ncdf(z)), Bounded()) is Verdict.CERTIFIED
    assert check(ScalarDGP(Ncdf(z)), InLp(4)) is Verdict.CERTIFIED
    # Rational monotone enclosure on compact support gives strict interior bounds
    u = Draw("u", Uniform(-1, 1))
    assert check(ScalarDGP(Ncdf(u)), HasSupport(F(1, 100), F(99, 100))) is Verdict.CERTIFIED
    assert check(ScalarDGP(Ncdf(Draw("u", Uniform(0, 1)))), HasSupport(F(1, 2), 1)) is Verdict.CERTIFIED
    assert check(ScalarDGP(Ncdf(Draw("u", Uniform(-1, 0)))), HasSupport(0, F(1, 2))) is Verdict.CERTIFIED


def test_sin_and_odd_function_means():
    z0 = Draw("z", Normal(0, 1))
    z1 = Draw("z", Normal(1, 1))
    assert check(ScalarDGP(Sin(z0)), HasSupport(-1, 1)) is Verdict.CERTIFIED
    assert check(ScalarDGP(Sin(z0)), Bounded()) is Verdict.CERTIFIED
    assert check(IID(50, Sin(z0)), NamedTarget("mean", 0)) is Verdict.CERTIFIED
    assert check(IID(50, Sin(Draw("u", Uniform(-2, 2)))), NamedTarget("mean", 0)) is Verdict.CERTIFIED
    assert check(IID(50, Tanh(Draw("t", StudentT(2)))), NamedTarget("mean", 0)) is Verdict.CERTIFIED
    # Non-zero-centered normal is not symmetric about 0
    assert check(IID(50, Sin(z1)), NamedTarget("mean", 0)) is Verdict.UNKNOWN


def test_ind_support_bounded_and_nondegenerate():
    z = Draw("z", Normal(0, 1))
    ind_z = Ind(z, 0)
    assert check(ScalarDGP(ind_z), HasSupport(0, 1)) is Verdict.CERTIFIED
    assert check(ScalarDGP(ind_z), Bounded()) is Verdict.CERTIFIED
    # Thresholded Gaussian regressor is certified non-degenerate in ClusterLinear
    dgp = ClusterLinear([10] * 10, [], 0, 1, ind_z, Draw("e", Normal(0, 1)))
    assert check(dgp, Conj(ClusterIndep(10), NamedTarget("ols_slope", 1))) is Verdict.CERTIFIED


def test_center_lognormal_and_cauchy():
    lognorm = Exp(Scale(F(1, 2), Draw("z", Normal(0, 1))))
    c_ln = Center(lognorm)
    assert check(IID(100, c_ln), NamedTarget("mean", 0)) is Verdict.CERTIFIED
    assert check(ScalarDGP(c_ln), InLp(4)) is Verdict.CERTIFIED
    assert check(ScalarDGP(c_ln), Bounded()) is Verdict.REFUTED
    # Centred lognormal noise works directly as exogenous error in ClusterLinear
    dgp = ClusterLinear([10] * 10, [], 0, 2, Draw("x", Normal(0, 1)), c_ln)
    assert check(
        dgp,
        Conj(ClusterIndep(10), Conj(NamedTarget("ols_slope", 2), DesignInLp(4))),
    ) is Verdict.CERTIFIED
    # Cauchy is not in L^1, so Center(StudentT(1)) and Center(Abs(StudentT(1))) are undefined and rejected
    c_cauchy = Center(Draw("c", StudentT(1)))
    assert check(IID(50, c_cauchy), NamedTarget("mean", 0)) is Verdict.INVALID_INPUT
    assert check(ScalarDGP(c_cauchy), InLp(1)) is Verdict.INVALID_INPUT
    c_abs_cauchy = Center(Abs(Draw("t", StudentT(1))))
    assert check(ScalarDGP(c_abs_cauchy), Bounded()) is Verdict.INVALID_INPUT
    assert check(ScalarDGP(c_abs_cauchy), InLp(1)) is Verdict.INVALID_INPUT
    # When L^1 integrability of the centered expression cannot be established, return UNKNOWN
    c_unproved = Center(Exp(Draw("t", StudentT(5))))
    assert check(ScalarDGP(c_unproved), Bounded()) is Verdict.UNKNOWN
    assert check(IID(50, c_unproved), NamedTarget("mean", 0)) is Verdict.UNKNOWN
    # Compact support folds via [a - b, b - a]
    assert check(ScalarDGP(Center(Draw("u", Uniform(1, 3)))), HasSupport(-2, 2)) is Verdict.CERTIFIED
    assert check(ScalarDGP(Center(Draw("u", Uniform(1, 3)))), Bounded()) is Verdict.CERTIFIED


def test_product_and_square_means():
    a = Draw("a", Normal(2, 3))
    b = Draw("b", Uniform(0, 6))
    # Independent product mean: 2 * 3 = 6
    assert check(IID(50, Mul(a, b)), NamedTarget("mean", 6)) is Verdict.CERTIFIED
    # Wrong target returns UNKNOWN (no refutation rule for mean mismatch)
    assert check(IID(50, Mul(a, b)), NamedTarget("mean", 5)) is Verdict.UNKNOWN
    # Primitive second moments
    assert check(IID(50, Mul(a, a)), NamedTarget("mean", 13)) is Verdict.CERTIFIED  # 2^2 + 3^2
    u = Draw("u", Uniform(0, 3))
    assert check(IID(50, Mul(u, u)), NamedTarget("mean", 3)) is Verdict.CERTIFIED   # (0+0+9)/3
    bern = Draw("p", Bernoulli(F(1, 4)))
    assert check(IID(50, Mul(bern, bern)), NamedTarget("mean", F(1, 4))) is Verdict.CERTIFIED
    gam = Draw("g", Gamma(3))
    assert check(IID(50, Mul(gam, gam)), NamedTarget("mean", 12)) is Verdict.CERTIFIED  # 3*4
    t5 = Draw("t5", StudentT(5))
    assert check(IID(50, Mul(t5, t5)), NamedTarget("mean", F(5, 3))) is Verdict.CERTIFIED
    t2 = Draw("t2", StudentT(2))
    assert check(IID(50, Mul(t2, t2)), NamedTarget("mean", 1)) is Verdict.UNKNOWN


def test_tier0_sampler_smoke():
    rng = np.random.default_rng(42)
    z = Draw("z", Normal(0, 1))
    s_abs = sample(ScalarDGP(Abs(z)), rng, n=1000)
    assert np.all(s_abs.x >= 0.0)
    s_ncdf = sample(ScalarDGP(Ncdf(z)), rng, n=1000)
    assert np.all((s_ncdf.x >= 0.0) & (s_ncdf.x <= 1.0))
    s_sin = sample(ScalarDGP(Sin(z)), rng, n=1000)
    assert np.all((s_sin.x >= -1.0) & (s_sin.x <= 1.0))
    s_ind = sample(ScalarDGP(Ind(z, 0)), rng, n=1000)
    assert set(np.unique(s_ind.x)).issubset({0.0, 1.0})
    s_ctr = sample(IID(50_000, Center(Exp(Scale(F(1, 2), z)))), rng)
    assert abs(float(np.mean(s_ctr.x))) < 0.05
