"""Tests for full-support Logistic refutation (#1), lognormal Exp(Normal) L^p (#2),
and PotentialOutcomes / NamedTarget('ate', val) (#3)."""
from __future__ import annotations

from fractions import Fraction as F

import numpy as np

from dgptype import (
    GLM,
    Add,
    BanditOPE,
    Bernoulli,
    Bounded,
    Clip,
    ClusterIndep,
    Conj,
    Const,
    Draw,
    Exp,
    HasSupport,
    InLp,
    Logistic,
    Mul,
    NamedTarget,
    Normal,
    PotentialOutcomes,
    PropensityModel,
    RowExchangeable,
    ScalarDGP,
    Scale,
    SqrtScale,
    StudentT,
    Tanh,
    TruncNormal,
    TwoSample,
    Uniform,
    Verdict,
    check,
    sample,
)


def test_verbatim_multicovariate_logistic_refuted() -> None:
    # Kang & Schafer (2007) verbatim 4-covariate linear predictor
    lp_ks = Add(
        Scale(-1, Draw("z1", Normal(0, 1))),
        Add(
            Scale(F(1, 2), Draw("z2", Normal(0, 1))),
            Add(
                Scale(F(-1, 4), Draw("z3", Normal(0, 1))),
                Scale(F(-1, 10), Draw("z4", Normal(0, 1))),
            ),
        ),
    )
    assert check(PropensityModel(Draw("z1", Normal(0, 1)), Logistic(lp_ks)),
                 HasSupport(F(1, 100), F(99, 100))) == Verdict.REFUTED

    # Nie & Wager (2021) Setup C verbatim 2-covariate sum
    lp_nw = Add(Draw("x2", Normal(0, 1)), Draw("x3", Normal(0, 1)))
    assert check(PropensityModel(Draw("x2", Normal(0, 1)), Logistic(lp_nw)),
                 HasSupport(F(1, 20), F(19, 20))) == Verdict.REFUTED

    # Normal + independent Bernoulli still has full support
    lp_mix = Add(Draw("x1", Normal(0, 1)), Draw("x3", Bernoulli(F(1, 2))))
    assert check(ScalarDGP(Logistic(lp_mix)), HasSupport(F(1, 10), F(9, 10))) == Verdict.REFUTED

    # StudentT scaled by SqrtScale has full support
    assert check(ScalarDGP(Logistic(SqrtScale(F(3, 5), Draw("t", StudentT(5))))),
                 HasSupport(F(1, 10), F(9, 10))) == Verdict.REFUTED

    # Dependent self-cancellation Z - Z must NOT be refuted (soundness guard)
    z = Draw("z", Normal(0, 1))
    assert check(ScalarDGP(Logistic(Add(z, Scale(-1, z)))),
                 HasSupport(F(1, 10), F(9, 10))) == Verdict.UNKNOWN


def test_lognormal_exp_in_lp() -> None:
    # Imbens & Kolesar (2016) lognormal error exp(Z) in L^4 and L^10
    z = Draw("z", Normal(0, 1))
    assert check(ScalarDGP(Exp(z)), InLp(4)) == Verdict.CERTIFIED
    assert check(ScalarDGP(Exp(z)), InLp(10)) == Verdict.CERTIFIED

    # Affine combination of Normal + Uniform inside Exp
    lin = Add(Scale(F(3, 2), z), Add(Draw("u", Uniform(-1, 1)), Const(1)))
    assert check(ScalarDGP(Exp(lin)), InLp(4)) == Verdict.CERTIFIED

    # Exp(StudentT) has no finite moments -> must NOT be certified
    assert check(ScalarDGP(Exp(Draw("t", StudentT(5)))), InLp(2)) == Verdict.UNKNOWN


def test_potential_outcomes_ate_certify_and_refute() -> None:
    x = Draw("x", TruncNormal(0, 1, -2, 2))
    e_prop_ok = Logistic(x)
    y0 = Add(Exp(Tanh(x)), Draw("eps", Normal(0, 1)))
    y1 = Add(y0, Const(F(3, 2)))
    q_ok = PotentialOutcomes(n=200, e_x=x, e_prop=e_prop_ok, e_y0=y0, e_y1=y1)

    contract = Conj(
        RowExchangeable(),
        Conj(ClusterIndep(100), Conj(HasSupport(F(1, 20), F(19, 20)), NamedTarget("ate", F(3, 2)))),
    )
    assert check(q_ok, contract) == Verdict.CERTIFIED

    # Wrong ATE value is never certified
    assert check(q_ok, NamedTarget("ate", 5)) == Verdict.UNKNOWN

    # Unclipped Gaussian-logit propensity refutes BOTH overlap and ATE identification
    z1, z2 = Draw("z1", Normal(0, 1)), Draw("z2", Normal(0, 1))
    q_bad = PotentialOutcomes(
        n=200,
        e_x=z1,
        e_prop=Logistic(Add(z1, Scale(F(1, 2), z2))),
        e_y0=z1,
        e_y1=Add(z1, Const(F(3, 2))),
    )
    assert check(q_bad, NamedTarget("ate", F(3, 2))) == Verdict.REFUTED
    assert check(q_bad, HasSupport(F(1, 100), F(99, 100))) == Verdict.REFUTED

    # Invalid n=0 -> INVALID_INPUT
    q_inv = PotentialOutcomes(n=0, e_x=x, e_prop=e_prop_ok, e_y0=y0, e_y1=y1)
    assert check(q_inv, NamedTarget("ate", F(3, 2))) == Verdict.INVALID_INPUT


def test_potential_outcomes_sampler() -> None:
    x = Draw("x", TruncNormal(0, 1, -2, 2))
    y0 = Add(Exp(Tanh(x)), Draw("eps", Normal(0, 1)))
    y1 = Add(y0, Const(F(3, 2)))
    q = PotentialOutcomes(n=500, e_x=x, e_prop=Logistic(x), e_y0=y0, e_y1=y1)
    s = sample(q, np.random.default_rng(42))
    assert s.x.shape == (500,)
    assert np.allclose(s.y, 1.5)


def test_part1_refutation_and_uniform_mean_rules() -> None:
    # General Uniform(a, b) mean = (a + b) / 2 (no longer needs symmetric [-b, b] rewrite)
    x1, x2 = Draw("x1", Uniform(0, 1)), Draw("x2", Uniform(0, 1))
    y0 = Draw("eps", Normal(0, 1))
    y1 = Add(y0, Scale(F(1, 2), Add(x1, x2)))
    q = PotentialOutcomes(n=100, e_x=x1, e_prop=Clip(x1, F(1, 10), F(9, 10)), e_y0=y0, e_y1=y1)
    assert check(q, NamedTarget("ate", F(1, 2))) == Verdict.CERTIFIED

    # Independent sum L^p and Bounded refutations
    t3, z = Draw("t3", StudentT(3)), Draw("z", Normal(0, 1))
    assert check(ScalarDGP(Add(t3, z)), InLp(3)) == Verdict.REFUTED
    assert check(ScalarDGP(Add(z, Draw("u", Uniform(0, 1)))), Bounded()) == Verdict.REFUTED
    # Self-square L^p refutation: t5^2 not in L^4
    t5 = Draw("t5", StudentT(5))
    assert check(ScalarDGP(Mul(t5, t5)), InLp(4)) == Verdict.REFUTED
    # Exp of full-support unbounded
    assert check(ScalarDGP(Exp(z)), Bounded()) == Verdict.REFUTED


def test_family_bcd_constructors() -> None:
    # Family (b): TwoSample
    e = Draw("x", Normal(0, 1))
    ts_null = TwoSample(n1=50, n2=50, e1=e, e2=e)
    null_contract = Conj(RowExchangeable(), Conj(ClusterIndep(100), NamedTarget("mean_diff", 0)))
    assert check(ts_null, null_contract) == Verdict.CERTIFIED
    ts_shift = TwoSample(n1=50, n2=50, e1=Add(e, Const(2)), e2=e)
    assert check(ts_shift, NamedTarget("mean_diff", 2)) == Verdict.CERTIFIED

    # Family (c): GLM
    u = Draw("u", Uniform(-1, 1))
    glm_ok = GLM(n=200, e_x=u, e_eta=Add(Const(F(1, 2)), Scale(2, u)), beta1=2)
    glm_contract = Conj(RowExchangeable(), Conj(HasSupport(F(-3, 2), F(5, 2)), NamedTarget("glm_slope", 2)))
    assert check(glm_ok, glm_contract) == Verdict.CERTIFIED
    z = Draw("z", Normal(0, 1))
    glm_unbd = GLM(n=200, e_x=z, e_eta=Scale(2, z), beta1=2)
    assert check(glm_unbd, NamedTarget("glm_slope", 2)) == Verdict.REFUTED

    # Family (d): BanditOPE
    ope_ok = BanditOPE(n=500, e_prop=Logistic(u), e_reward=Draw("r", Bernoulli(F(3, 5))))
    ope_contract = Conj(RowExchangeable(), Conj(HasSupport(F(1, 5), F(4, 5)), NamedTarget("policy_value", F(3, 5))))
    assert check(ope_ok, ope_contract) == Verdict.CERTIFIED
    ope_bad = BanditOPE(n=500, e_prop=Logistic(z), e_reward=Draw("r", Bernoulli(F(3, 5))))
    assert check(ope_bad, NamedTarget("policy_value", F(3, 5))) == Verdict.REFUTED
