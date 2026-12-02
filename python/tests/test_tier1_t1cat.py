"""Tier 1 (`t1cat`): Categorical distribution, tabular Bandit, Overlap contract, IPW policy value."""

from fractions import Fraction as F

import numpy as np
import pytest

from dgptype import (
    IID,
    Add,
    Bandit,
    Bounded,
    Categorical,
    ClusterIndep,
    Draw,
    HasSupport,
    InLp,
    NamedTarget,
    Overlap,
    RowExchangeable,
    ScalarDGP,
    Verdict,
    check,
    sample,
)
from dgptype.sample import BanditSample, bandit_policy_value, sample_bandit

C, U, R, I = Verdict.CERTIFIED, Verdict.UNKNOWN, Verdict.REFUTED, Verdict.INVALID_INPUT
PV = "policy_value"

CAT3 = Categorical((F(1, 4), F(1, 2), F(1, 4)))

# 2 contexts x 2 actions; value = 1/2 (3/4*2 + 1/4*4) + 1/2 (1/2*1 + 1/2*3) = 9/4.
Q = (F(1, 2), F(1, 2))
MU = ((F(1, 2), F(1, 2)), (F(1, 4), F(3, 4)))
PI = ((F(3, 4), F(1, 4)), (F(1, 2), F(1, 2)))
M = ((2, 4), (1, 3))


def bandit(q=Q, mu=MU, pi=PI, m=M, n=100) -> Bandit:
    return Bandit(n, q, mu, pi, m)


def scalar(d) -> ScalarDGP:
    return ScalarDGP(Draw("k", d))


# ------------------------------------------------------------------ JSON
def test_json_shape():
    assert CAT3.to_json() == {
        "kind": "categorical",
        "probs": [{"num": 1, "den": 4}, {"num": 1, "den": 2}, {"num": 1, "den": 4}],
    }
    j = bandit().to_json()
    assert j["kind"] == "bandit" and j["n"] == 100
    assert set(j) == {"kind", "n", "context_probs", "logging", "target", "reward_means"}
    assert j["logging"][1][0] == {"num": 1, "den": 4}
    assert Overlap(F(1, 4)).to_json() == {"kind": "overlap", "eta": {"num": 1, "den": 4}}


# ------------------------------------------------------------------ Categorical (Dist level)
def test_categorical_support_certified_and_refuted():
    assert check(scalar(CAT3), HasSupport(0, 2)) is C
    assert check(scalar(CAT3), HasSupport(-1, 5)) is C
    assert check(scalar(CAT3), HasSupport(0, 1)) is R  # P(K = 2) = 1/4
    assert check(scalar(CAT3), HasSupport(1, 2)) is R  # P(K = 0) = 1/4
    assert check(scalar(CAT3), HasSupport(F(1, 2), F(3, 2))) is R


def test_categorical_zero_atom():
    d = Categorical((F(1, 2), F(1, 2), F(0)))
    assert check(scalar(d), HasSupport(1, 2)) is R  # atom 0 has mass 1/2
    # K in {0,1} a.s., but the checker's support interval is [0, K-1]: sound UNKNOWN
    assert check(scalar(d), HasSupport(0, 1)) is U


def test_categorical_moments_and_structure():
    assert check(scalar(CAT3), Bounded()) is C
    assert check(scalar(CAT3), InLp(8)) is C
    assert check(IID(10, Draw("k", CAT3)), RowExchangeable()) is C
    assert check(IID(10, Draw("k", CAT3)), ClusterIndep(5)) is C
    two = Categorical((F(1, 2), F(1, 2)))
    assert check(ScalarDGP(Add(Draw("a", two), Draw("b", two))), HasSupport(0, 2)) is C


def test_categorical_mean_target():
    assert check(IID(10, Draw("k", CAT3)), NamedTarget("mean", 1)) is C  # 0*1/4 + 1*1/2 + 2*1/4
    assert check(IID(10, Draw("k", CAT3)), NamedTarget("mean", F(3, 2))) is not C


def test_categorical_malformed():
    for probs in [(F(1, 2), F(1, 4)), (F(3, 2), F(-1, 2)), ()]:
        assert check(scalar(Categorical(probs)), Bounded()) is I


def test_categorical_sampler():
    rng = np.random.default_rng(1)
    x = sample(ScalarDGP(Draw("k", CAT3)), rng, n=200_000).x
    assert set(np.unique(x)) <= {0.0, 1.0, 2.0}
    assert abs(x.mean() - 1.0) < 0.01  # exact mean 1
    assert abs(np.mean(x == 0) - 0.25) < 0.01 and abs(np.mean(x == 1) - 0.5) < 0.01
    z = sample(ScalarDGP(Draw("k", Categorical((F(1, 2), F(1, 2), F(0))))), rng, n=50_000).x
    assert not np.any(z == 2.0)
    with pytest.raises(ValueError):
        sample(ScalarDGP(Draw("k", Categorical((F(1, 2), F(1, 4))))), rng, n=5)


# ------------------------------------------------------------------ Overlap
def test_overlap_certified_refuted():
    assert check(bandit(), Overlap(F(1, 4))) is C  # min mu = 1/4
    assert check(bandit(), Overlap(F(1, 10))) is C
    assert check(bandit(), Overlap(F(1, 3))) is R  # mu(0|1) = 1/4
    assert check(bandit(), Overlap(0)) is R  # eta > 0 is part of overlap
    assert check(bandit(), Overlap(-1)) is R


def test_overlap_ignores_unsupported_contexts():
    b = bandit(q=(F(1), F(0)), mu=((F(1, 2), F(1, 2)), (F(0), F(1))), pi=((F(3, 4), F(1, 4)), (F(1), F(0))))
    assert check(b, Overlap(F(1, 2))) is C
    assert check(b, Overlap(F(3, 4))) is R


def test_overlap_zero_propensity_refuted():
    b = bandit(mu=((F(1), F(0)), (F(1, 4), F(3, 4))))
    assert check(b, Overlap(F(1, 100))) is R


def test_overlap_unknown_off_bandit():
    assert check(IID(10, Draw("k", CAT3)), Overlap(F(1, 2))) is U
    assert check(scalar(CAT3), Overlap(F(1, 2))) is U


# ------------------------------------------------------------------ policy value
def test_policy_value_certified():
    assert bandit_policy_value(bandit()) == F(9, 4)
    assert check(bandit(), NamedTarget(PV, F(9, 4))) is C
    assert check(bandit(n=1), NamedTarget(PV, F(9, 4))) is C


def test_policy_value_wrong_value_refuted():
    assert check(bandit(), NamedTarget(PV, 2)) is R
    assert check(bandit(), NamedTarget(PV, F(9, 4) + F(1, 10**6))) is R


def test_policy_value_zero_propensity_refuted():
    # context 0 (q = 1/2) never plays action 1 under mu while pi plays it with probability 1/2
    b = bandit(mu=((F(1), F(0)), (F(1, 4), F(3, 4))), pi=((F(1, 2), F(1, 2)), (F(1, 2), F(1, 2))))
    assert check(b, NamedTarget(PV, bandit_policy_value(b))) is R
    assert check(b, NamedTarget(PV, 0)) is R


def test_policy_value_unsupported_context_irrelevant():
    b = bandit(q=(F(1), F(0)), mu=((F(1, 2), F(1, 2)), (F(0), F(1))), pi=((F(3, 4), F(1, 4)), (F(1), F(0))),
               m=((2, 4), (5, 7)))
    assert bandit_policy_value(b) == F(5, 2)
    assert check(b, NamedTarget(PV, F(5, 2))) is C
    assert check(b, NamedTarget(PV, F(7, 2))) is R


def test_policy_value_unknown_cases():
    assert check(bandit(), NamedTarget("ols_slope", 1)) is U  # not a bandit estimand
    assert check(bandit(), NamedTarget("mean", F(9, 4))) is U
    assert check(bandit(), RowExchangeable()) is U
    assert check(bandit(), ClusterIndep(1)) is U
    assert check(IID(10, Draw("k", CAT3)), NamedTarget(PV, 1)) is U
    # zero propensity where the target also plays 0: the target value is still defined, no rule fires
    b = bandit(mu=((F(1), F(0)), (F(1, 4), F(3, 4))), pi=((F(1), F(0)), (F(1, 2), F(1, 2))))
    assert check(b, NamedTarget(PV, bandit_policy_value(b))) is U


def test_bandit_malformed():
    assert check(bandit(mu=((F(1, 2), F(1, 4)), (F(1, 4), F(3, 4)))), Overlap(F(1, 8))) is I
    assert check(bandit(m=((2, 4),)), NamedTarget(PV, 1)) is I
    assert check(bandit(q=(F(1, 2), F(1, 4))), Overlap(F(1, 8))) is I
    assert check(bandit(n=0), Overlap(F(1, 8))) is I
    assert check(bandit(mu=((F(1, 2), F(1, 2), F(0)), (F(1, 4), F(3, 4)))), Overlap(F(1, 8))) is I


def test_conj_overlap_and_value():
    from dgptype import Conj

    assert check(bandit(), Conj(Overlap(F(1, 4)), NamedTarget(PV, F(9, 4)))) is C
    assert check(bandit(), Conj(Overlap(F(1, 3)), NamedTarget(PV, F(9, 4)))) is R


# ------------------------------------------------------------------ bandit sampler
def test_bandit_sampler_distribution_and_value():
    rng = np.random.default_rng(7)
    n = 400_000
    s = sample(bandit(n=n), rng)
    assert isinstance(s, BanditSample) and isinstance(sample_bandit(bandit(n=5), rng), BanditSample)
    assert abs(np.mean(s.context == 0) - 0.5) < 0.01
    for c, row in enumerate(MU):
        sel = s.action[s.context == c]
        for a, p in enumerate(row):
            assert abs(np.mean(sel == a) - float(p)) < 0.01
    # logging propensity / reward columns agree with the tables
    mu = np.array([[float(x) for x in r] for r in MU])
    m = np.array([[float(x) for x in r] for r in M])
    assert np.allclose(s.logging_propensity, mu[s.context, s.action])
    assert np.allclose(s.reward, m[s.context, s.action])
    # E[IPW] = policy value exactly (the certified value)
    se = s.ipw.std(ddof=1) / np.sqrt(n)
    assert abs(s.ipw.mean() - 9 / 4) < 4 * se


def test_bandit_sampler_zero_propensity_biases_ipw():
    b = bandit(mu=((F(1), F(0)), (F(1, 4), F(3, 4))), pi=((F(1, 2), F(1, 2)), (F(1, 2), F(1, 2))), n=300_000)
    rng = np.random.default_rng(8)
    s = sample_bandit(b, rng)
    assert not np.any((s.context == 0) & (s.action == 1))
    true_value = float(bandit_policy_value(b))  # 5/2
    assert abs(s.ipw.mean() - 3 / 2) < 0.02  # IPW misses the unreachable action
    assert true_value - s.ipw.mean() > 0.9


def test_bandit_sampler_rejects_invalid():
    rng = np.random.default_rng(0)
    with pytest.raises(ValueError):
        sample_bandit(bandit(mu=((F(1, 2), F(1, 4)), (F(1, 4), F(3, 4)))), rng)
    with pytest.raises(ValueError):
        sample(bandit(), rng, n=5)
