"""Tests for Tier 3 extensions: AR(1), Cox PH survival, MultinomialLogit, WeightedCovShift."""

from fractions import Fraction as F

from dgptype import (
    AR1,
    Add,
    ClusterIndep,
    Conj,
    Const,
    Draw,
    Exp,
    Gamma,
    IndepCensoring,
    InLp,
    MultinomialLogit,
    Normal,
    Overlap,
    RowExchangeable,
    Scale,
    Stationary,
    StudentT,
    SurvivalCox,
    Uniform,
    Verdict,
    WeightedCovShift,
    WeightedExchangeable,
    check,
)


def test_ar1_stationary():
    # Causal stationary AR(1) with Gaussian or t_5 innovations
    assert check(AR1(100, F(7, 10), Draw("e", Normal(0, 1))), Stationary()) is Verdict.CERTIFIED
    assert check(AR1(100, F(-1, 2), Draw("e", StudentT(5))), Stationary()) is Verdict.CERTIFIED
    assert check(AR1(100, F(7, 10), Draw("e", Normal(0, 1))), InLp(4)) is Verdict.CERTIFIED
    # Unit root and explosive AR(1) are REFUTED
    assert check(AR1(100, 1, Draw("e", Normal(0, 1))), Stationary()) is Verdict.REFUTED
    assert check(AR1(100, -1, Draw("e", Normal(0, 1))), Stationary()) is Verdict.REFUTED
    assert check(AR1(100, F(11, 10), Draw("e", Normal(0, 1))), Stationary()) is Verdict.REFUTED
    # Infinite-variance innovations (t_2) are REFUTED even with |phi| < 1
    assert check(AR1(100, F(1, 2), Draw("e", StudentT(2))), Stationary()) is Verdict.REFUTED


def test_survival_cox_indep_censoring():
    x1 = Draw("x1", Uniform(-1, 1))
    c_ind = Draw("c", Gamma(2))
    dgp = SurvivalCox(200, [x1], 0, [F(1, 2)], c_ind)
    assert check(dgp, IndepCensoring()) is Verdict.CERTIFIED
    assert check(dgp, Conj(RowExchangeable(), ClusterIndep(200))) is Verdict.CERTIFIED
    # Unbounded Gaussian log-hazard is REFUTED
    z1 = Draw("z1", Normal(0, 1))
    assert check(SurvivalCox(200, [z1], 0, [1], c_ind), IndepCensoring()) is Verdict.REFUTED
    # Covariate-dependent censoring C = c + (x1 + 1)/2 is non-informative (C ⊥ T | X): CERTIFIED
    c_dep = Add(Draw("c", Gamma(2)), Scale(F(1, 2), Add(x1, Const(1))))
    assert check(SurvivalCox(200, [x1], 0, [F(1, 2)], c_dep), IndepCensoring()) is Verdict.CERTIFIED
    # Censoring that reads part of a covariate's draws, not its value: UNKNOWN
    x2a, x2b = Draw("x2a", Uniform(-1, 1)), Draw("x2b", Uniform(-1, 1))
    x2 = Add(x2a, x2b)
    c_part = Add(Draw("c", Gamma(2)), Add(x2a, Const(1)))
    assert check(SurvivalCox(200, [x2], 0, [F(1, 2)], c_part), IndepCensoring()) is Verdict.UNKNOWN
    # The event-time noise ID is reserved
    c_res = Add(Draw("cox.t", Gamma(1)), c_ind)
    assert check(SurvivalCox(200, [x1], 0, [F(1, 2)], c_res), IndepCensoring()) is Verdict.INVALID_INPUT


def test_multinomial_logit_overlap():
    x1 = Draw("x1", Uniform(-1, 1))
    x2 = Draw("x2", Uniform(-1, 1))
    # 3-class softmax with etas in [-1, 1]: range = 2, K = 3 -> lower bound 1/(3 * 3^2) = 1/27
    dgp = MultinomialLogit(200, [x1, x2], [x1, x2])
    assert check(dgp, Overlap(F(1, 30))) is Verdict.CERTIFIED
    assert check(dgp, Conj(RowExchangeable(), ClusterIndep(200))) is Verdict.CERTIFIED
    # Tighter than conservative rational bound -> UNKNOWN
    assert check(dgp, Overlap(F(1, 5))) is Verdict.UNKNOWN
    # Non-positive eta -> REFUTED
    assert check(dgp, Overlap(0)) is Verdict.REFUTED
    # 2-class Gaussian linear predictor violates strict overlap -> REFUTED
    z = Draw("z", Normal(0, 1))
    assert check(MultinomialLogit(200, [z], [z]), Overlap(F(1, 100))) is Verdict.REFUTED


def test_weighted_cov_shift():
    x = Draw("x", Normal(0, 1))
    # Exponential covariate shift w(x) = exp(0.5 * x) with Gaussian x -> positive & L^1 (Tibshirani et al. 2019)
    dgp = WeightedCovShift(200, x, Exp(Scale(F(1, 2), x)))
    assert check(dgp, WeightedExchangeable()) is Verdict.CERTIFIED
    # Positive bounded weight Uniform(1, 3) -> CERTIFIED
    assert check(WeightedCovShift(200, x, Draw("w", Uniform(1, 3))), WeightedExchangeable()) is Verdict.CERTIFIED
    # Heavy-tailed StudentT(1) weight not in L^1 -> REFUTED
    assert check(WeightedCovShift(200, x, Draw("w", StudentT(1))), WeightedExchangeable()) is Verdict.REFUTED
    # Non-positive Gaussian weight (in L^1, not strictly positive) -> UNKNOWN
    assert check(WeightedCovShift(200, x, x), WeightedExchangeable()) is Verdict.UNKNOWN
