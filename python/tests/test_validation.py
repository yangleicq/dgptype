"""Whole-query validation: contract expressions are validated like DGP expressions."""

from fractions import Fraction as F

import numpy as np
import pytest

import dgptype as dg
from dgptype import (
    Abs,
    Add,
    Bernoulli,
    Center,
    CondIndep,
    Conj,
    ConstantBroadcast,
    Correlated,
    Dependent,
    Draw,
    Exp,
    Gamma,
    IndepCensoring,
    InLp,
    Lipschitz,
    MeanIndep,
    Normal,
    ScalarDGP,
    StudentT,
    SurvivalCox,
    Uniform,
    Verdict,
    check,
    check_batch,
)

X = Draw("x", Normal(0, 1))
UNDEFINED = Center(Abs(Draw("c", StudentT(1))))  # E|t_1| = inf
UNDECIDED = Center(Exp(Draw("g", StudentT(3))))  # exp(t_3) not in L^1; no rule proves it

CONTRACTS_WITH = [
    lambda e: CondIndep([e], [X], []),
    lambda e: Dependent([e], [X], []),
    lambda e: Correlated(Add(X, e), X),
    lambda e: MeanIndep(e, [X], 0),
    lambda e: Lipschitz(e, [X], 1),
    lambda e: Conj(InLp(2), CondIndep([X], [e], [])),
]


@pytest.mark.parametrize("contract", CONTRACTS_WITH)
def test_contract_center_not_integrable_is_invalid(contract):
    assert check(ScalarDGP(X), contract(UNDEFINED)) == Verdict.INVALID_INPUT


@pytest.mark.parametrize("contract", CONTRACTS_WITH)
def test_contract_center_undecided_is_unknown(contract):
    assert check(ScalarDGP(X), contract(UNDECIDED)) == Verdict.UNKNOWN


def test_contract_center_integrable_is_checked():
    centred = Center(Draw("z", Normal(1, 1)))
    assert check(ScalarDGP(X), CondIndep([centred], [X], [])) == Verdict.CERTIFIED


def test_contract_id_conflicting_with_dgp_is_invalid():
    other = Draw("x", Uniform(0, 1))
    assert check(ScalarDGP(X), CondIndep([other], [X], [])) == Verdict.INVALID_INPUT


def _cox():
    z = Draw("z", Uniform(0, 1))
    return SurvivalCox(100, [z], 0, [1], Draw("cc", Uniform(0, 1))), z


def test_cox_event_draw_with_other_law_is_invalid():
    q, z = _cox()
    c = Conj(IndepCensoring(), CondIndep([Draw("cox.t", Normal(0, 1))], [z], []))
    assert check(q, c) == Verdict.INVALID_INPUT


def test_cox_event_draw_with_its_law_is_accepted():
    q, z = _cox()
    c = CondIndep([Draw("cox.t", Gamma(1))], [z], [])
    assert check(q, c) == Verdict.CERTIFIED


def test_broadcast_coin_with_other_law_is_invalid():
    q = ConstantBroadcast(G=4, m=3, dist=Bernoulli(F(1, 2)))
    c = CondIndep([Draw("coin", Normal(0, 1))], [X], [])
    assert check(q, c) == Verdict.INVALID_INPUT


@pytest.mark.parametrize("p", [0, 1])
def test_covariance_witness_needs_non_degenerate_draws(p):
    b = Draw("b", Bernoulli(p))
    y = Draw("y", Normal(0, 1))
    assert check(ScalarDGP(X), Dependent([Add(b, X)], [Add(b, y)], [])) == Verdict.UNKNOWN
    assert check(ScalarDGP(X), Correlated(Add(b, X), Add(b, y))) == Verdict.UNKNOWN


@pytest.mark.parametrize("integer", [int, np.int64])
def test_integer_sizes_and_indices(integer):
    q = dg.TwoSample(integer(2), integer(3), X, X)
    assert check(q, dg.EqualLaw()) == Verdict.CERTIFIED
    a, b = dg.sample_two_sample(q, np.random.default_rng(1))
    assert (a.size, b.size) == (2, 3)
    vec = dg.IIDVec(integer(3), [X])
    assert check(vec, dg.Component(integer(0), InLp(2))) == Verdict.CERTIFIED


@pytest.mark.parametrize("n", [1e3, 2.7, True, False, np.bool_(True)])
def test_non_integer_sizes_are_not_coerced(n):
    for q in (
        dg.GLM(n, X, X, 1),
        dg.PotentialOutcomes(n, X, dg.Const(0.5), X, X),
        dg.BanditOPE(n, dg.Const(0.5), X),
        dg.TwoSample(n, 3, X, X),
        dg.TwoSample(3, n, X, X),
        dg.IIDVec(n, [X]),
        dg.LinearVec(n, [X], 0, [1], X),
        dg.GlmVec(n, dg.GlmFamily("poisson_log"), [X], 0, [1]),
        dg.GaussianPValues(n, (0, 0), (2,), 0),
        dg.GaussianPValues(2, (0, 0), (n,), 0),
        dg.Bandit(n, [1], [[1]], [[1]], [[1]]),
        dg.AR1(n, 0.5, X),
        SurvivalCox(n, [X], 0, [1], X),
        dg.MultinomialLogit(n, [X], [X]),
        dg.WeightedCovShift(n, X, dg.Const(1)),
    ):
        with pytest.raises(TypeError):
            check(q, dg.EqualLaw())


@pytest.mark.parametrize("j", [1.0, 1.7, True, False, np.bool_(False)])
def test_batch_rejects_non_integer_indices_and_cluster_counts(j):
    for c in (dg.Component(j, InLp(2)), dg.NamedCoef("ols_coef", j, 1), dg.HuberCoef(1.5, j, 1), dg.ClusterIndep(j)):
        with pytest.raises(TypeError):
            check_batch([(dg.IIDVec(3, [X, X]), c)])


@pytest.mark.parametrize("n", [True, False, np.bool_(True)])
def test_boolean_sizes_rejected_before_sampling(n):
    rng = np.random.default_rng(1)
    with pytest.raises(TypeError):
        dg.sample(dg.IID(n, X), rng)
    with pytest.raises(TypeError):
        dg.sample(ScalarDGP(X), rng, n=n)
    with pytest.raises(TypeError):
        dg.sample_vec(dg.IIDVec(n, [X]), rng)
    assert rng.random() == np.random.default_rng(1).random()


def test_invalid_second_arm_does_not_consume_first_arm_draws():
    rng = np.random.default_rng(1)
    with pytest.raises(TypeError):
        dg.sample_two_sample(dg.TwoSample(3, 2.7, X, X), rng)
    assert rng.random() == np.random.default_rng(1).random()


def test_check_batch_empty():
    assert check_batch([]) == []


def test_check_batch_matches_check():
    queries = [
        (ScalarDGP(X), InLp(4)),
        (ScalarDGP(Draw("t", StudentT(3))), InLp(4)),
        (ScalarDGP(X), CondIndep([UNDECIDED], [X], [])),
        (ScalarDGP(X), CondIndep([UNDEFINED], [X], [])),
    ]
    assert check_batch(queries) == [check(q, c) for q, c in queries]


def test_dgptype_check_env_resolved_dynamically(monkeypatch, tmp_path):
    missing = tmp_path / "no-such-dgptype-check"
    monkeypatch.setenv("DGPTYPE_CHECK", str(missing))
    with pytest.raises(FileNotFoundError, match="no-such-dgptype-check"):
        check(ScalarDGP(X), InLp(2))
    with pytest.raises(FileNotFoundError, match="no-such-dgptype-check"):
        check_batch([(ScalarDGP(X), InLp(2))])


@pytest.mark.parametrize("integer", [int, np.int64])
def test_large_integer_parameters_are_exact(integer):
    b = 2**53
    q = dg.ClusterLinear([2, 2], [], 0, b, X, X)  # y = b x + x, so the slope is b + 1
    assert check(q, dg.NamedTarget("ols_slope", integer(b + 1))) == Verdict.UNKNOWN
    assert check(q, dg.NamedTarget("ols_slope", integer(b))) == Verdict.REFUTED
