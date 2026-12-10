"""Tests for the contracts ``CondIndep(a, b | c)`` and ``MeanIndep(e | c) = m``."""

from fractions import Fraction as F

import numpy as np

from dgptype import (
    IID,
    Add,
    Bernoulli,
    ClusterCondIndep,
    Clustered,
    ClusterLinear,
    CondIndep,
    Const,
    ConstantBroadcast,
    Draw,
    Exp,
    Gamma,
    Ind,
    Logistic,
    MeanIndep,
    Mul,
    Normal,
    PotentialOutcomes,
    ScalarDGP,
    Scale,
    SurvivalCox,
    Uniform,
    Verdict,
    check,
)
from dgptype.sample import _canon, _draw, _eval

X = Draw("x", Normal(0, 1))
U = Draw("u", Uniform(0, 1))
E0 = Draw("e0", Normal(0, 1))
E1 = Draw("e1", Normal(0, 1))
V = Draw("v", Normal(0, 1))  # an unobserved confounder

# Treatment W = 1{sigma(X) > U}: W | X ~ Bernoulli(sigma(X)).
W = Ind(Add(Logistic(X), Scale(-1, U)), 0)
Y0 = Add(X, E0)
Y1 = Add(Scale(2, X), E1)
PO = PotentialOutcomes(500, X, Logistic(X), Y0, Y1)


def test_unconfoundedness_certified():
    # (Y0, Y1) ⊥ W | X when treatment and outcomes use separate fresh noise
    assert check(PO, CondIndep([W], [Y0, Y1], [X])) is Verdict.CERTIFIED


def test_confounded_treatment_not_certified():
    # Treatment and outcome share the unobserved V: W ⊥ Y1 | X fails, never CERTIFIED
    w_conf = Ind(Add(Logistic(Add(X, V)), Scale(-1, U)), 0)
    y1_conf = Add(Y1, V)
    assert check(PO, CondIndep([w_conf], [y1_conf], [X])) is Verdict.UNKNOWN


def test_conditioning_is_on_the_value_not_on_the_draws():
    # X = x1 + x2 and W depends on x1 alone: W is not a function of the value of X,
    # so the rule must not certify W ⊥ Y | X even though all draws are "explained".
    x1, x2 = Draw("x1", Normal(0, 1)), Draw("x2", Normal(0, 1))
    xs = Add(x1, x2)
    w = Ind(Add(Logistic(x1), Scale(-1, U)), 0)
    y = Add(x1, E1)
    assert check(ScalarDGP(xs), CondIndep([w], [y], [xs])) is Verdict.UNKNOWN


def test_random_effect_conditional_but_not_marginal():
    # Two observations sharing a random intercept: independent given it, dependent marginally
    a = Draw("a", Normal(0, 1))
    y1, y2 = Add(a, E0), Add(a, E1)
    q = IID(1, y1)
    assert check(q, CondIndep([y1], [y2], [a])) is Verdict.CERTIFIED
    # Marginally they share `a`: Cov(y1, y2) = Var(a) > 0 refutes y1 ⊥ y2
    assert check(q, CondIndep([y1], [y2], [])) is Verdict.REFUTED


def test_cox_censoring_given_covariate():
    # Covariate-dependent censoring C = exp(X/2) * G and event time T = Exp(1) * exp(-(X/2)):
    # C ⊥ T | X holds although C is not independent of X.
    eta = Scale(F(1, 2), X)
    c = Mul(Exp(eta), Draw("g", Gamma(2)))
    t = Mul(Draw("t0", Gamma(1)), Exp(Scale(-1, eta)))
    q = SurvivalCox(200, [X], 0, [F(1, 2)], c)
    assert check(q, CondIndep([c], [t], [X])) is Verdict.CERTIFIED
    # Both are written through `eta`, so conditioning on it works as well
    assert check(q, CondIndep([c], [t], [eta])) is Verdict.CERTIFIED
    # Without conditioning, C and T both depend on X: not certified
    assert check(q, CondIndep([c], [t], [])) is Verdict.UNKNOWN


def test_inconsistent_ids_are_invalid():
    # The contract reuses ID "x" with a different law than the DGP
    bad = Draw("x", Uniform(0, 1))
    assert check(PO, CondIndep([W], [Y0], [bad])) is Verdict.INVALID_INPUT


def test_malformed_contract_expression_is_invalid():
    bad = Draw("z", Normal(0, -1))
    assert check(PO, CondIndep([W], [bad], [X])) is Verdict.INVALID_INPUT


def _sample_exprs(exprs, n, seed):
    rng = np.random.default_rng(seed)
    cache: dict[tuple[str, str], np.ndarray] = {}

    def look(id_, d):
        key = (id_, _canon(d))
        if key not in cache:
            cache[key] = _draw(d, rng, n)
        return cache[key]

    return [np.broadcast_to(_eval(e, look), (n,)) for e in exprs]


def _max_within_stratum_corr(a, b, c):
    return max(abs(np.corrcoef(a[c == v], b[c == v])[0, 1]) for v in (0.0, 1.0))


def test_monte_carlo_agrees_with_verdicts():
    # With a binary conditioning variable, conditional independence means zero correlation
    # within each stratum; the certified design shows it, the shared-noise design does not.
    c = Draw("c", Bernoulli(F(1, 2)))
    a, b = Add(c, E0), Add(Scale(2, c), E1)
    a_dep, b_dep = Add(a, V), Add(b, V)
    q = ScalarDGP(c)
    assert check(q, CondIndep([a], [b], [c])) is Verdict.CERTIFIED
    # The parts of a_dep, b_dep not explained by c are E0 + V and E1 + V: covariance Var(V) > 0
    assert check(q, CondIndep([a_dep], [b_dep], [c])) is Verdict.REFUTED
    sa, sb, sad, sbd, sc = _sample_exprs([a, b, a_dep, b_dep, c], 40_000, seed=7)
    assert _max_within_stratum_corr(sa, sb, sc) < 0.03
    assert _max_within_stratum_corr(sad, sbd, sc) > 0.3


def test_shared_noise_is_refuted():
    # E0 is non-degenerate and independent of X: E0 ⊥ E0 | X would force it to be constant
    assert check(PO, CondIndep([E0], [E0], [X])) is Verdict.REFUTED
    assert check(PO, CondIndep([W, E0], [Y1, E0], [X])) is Verdict.REFUTED
    # A shared expression that depends on C: y = X + E0, and given X the part E0 is shared
    y = Add(X, E0)
    assert check(PO, CondIndep([y], [y], [X])) is Verdict.REFUTED


def test_covariance_refutation():
    # Non-Gaussian shared draw: X = Z + A, Y = Z + B with Z uniform
    z = Draw("z", Uniform(0, 1))
    g = Draw("g", Gamma(2))
    q = ScalarDGP(X)
    assert check(q, CondIndep([Add(z, E0)], [Add(Scale(3, z), g)], [])) is Verdict.REFUTED
    # Same after conditioning on X when both also depend on X
    a, b = Add(Scale(2, X), Add(z, E0)), Add(Scale(-1, X), Add(z, E1))
    assert check(q, CondIndep([a], [b], [X])) is Verdict.REFUTED
    # Negative coefficient products throughout: Cov = -Var(z) < 0, still refuted
    assert check(q, CondIndep([Add(z, E0)], [Add(Scale(-1, z), E1)], [])) is Verdict.REFUTED
    # Mixed signs: E0 + E1 and E0 - E1 are uncorrelated (independent for normals): no verdict
    assert check(q, CondIndep([Add(E0, E1)], [Add(E0, Scale(-1, E1))], [])) is Verdict.UNKNOWN
    # Shared draw only inside a nonlinear function: the rule does not apply
    assert check(q, CondIndep([Exp(z)], [Add(z, E1)], [])) is Verdict.UNKNOWN
    # Instrument that also enters the outcome: Z ⊥ Y fails through a direct effect
    zi = Draw("zi", Normal(0, 1))
    assert check(ScalarDGP(zi), CondIndep([zi], [Add(Scale(F(1, 2), zi), E1)], [])) is Verdict.REFUTED


H = Exp(Scale(F(1, 2), Logistic(X)))  # bounded positive function of x


def test_mean_independence_exogeneity():
    # Heteroskedastic error u = h(x) eps: E[u | x] = 0, though u is not independent of x
    u = Mul(H, E0)
    q = ScalarDGP(X)
    assert check(q, MeanIndep(u, [X], 0)) is Verdict.CERTIFIED
    assert check(q, MeanIndep(u, [X], 1)) is Verdict.REFUTED
    # Sums, scaling and terms independent of x: E[2u + (e1 + 3) | x] = 3
    v = Add(Scale(2, u), Add(E1, Const(3)))
    assert check(q, MeanIndep(v, [X], 3)) is Verdict.CERTIFIED
    # The noise factor may come first
    assert check(q, MeanIndep(Mul(E0, H), [X], 0)) is Verdict.CERTIFIED


def test_mean_independence_is_stronger_than_uncorrelatedness():
    # u = x^2 - 1 is uncorrelated with x (E[x^3] = 0) but E[u | x] = x^2 - 1 is not constant
    u = Add(Mul(X, X), Const(-1))
    assert check(ScalarDGP(X), MeanIndep(u, [X], 0)) is Verdict.UNKNOWN
    # A noise factor that is not mean zero is not certified either
    assert check(ScalarDGP(X), MeanIndep(Mul(H, Add(E0, Const(1))), [X], 0)) is Verdict.UNKNOWN


def test_mean_independence_monte_carlo():
    # Binary conditioning variable: the certified error has mean ~0 in both strata
    c = Draw("c", Bernoulli(F(1, 2)))
    u = Mul(Add(c, Const(1)), E0)
    assert check(ScalarDGP(c), MeanIndep(u, [c], 0)) is Verdict.CERTIFIED
    su, sc = _sample_exprs([u, c], 40_000, seed=11)
    assert max(abs(su[sc == v].mean()) for v in (0.0, 1.0)) < 0.05


def test_cluster_rows_given_random_intercept():
    # x_gj = a_g + e_gj: rows of a cluster are independent given a_g, not unconditionally
    a = Draw("a", Normal(0, 1))
    q = Clustered(10, 5, "cluster", a, E0)
    assert check(q, ClusterCondIndep([a])) is Verdict.CERTIFIED
    assert check(q, ClusterCondIndep([])) is Verdict.UNKNOWN
    # A function of the cluster effect that occurs in the rows works as conditioning value
    q2 = Clustered(10, 5, "cluster", Scale(2, a), E0)
    assert check(q2, ClusterCondIndep([Scale(2, a)])) is Verdict.CERTIFIED
    # Conditioning on a row-level draw is outside the rule
    assert check(q, ClusterCondIndep([E0])) is Verdict.UNKNOWN


def test_cluster_rows_random_slope_needs_both_effects():
    # u = a + b x + e with a random intercept a and a random slope b, both cluster-level
    a, b = Draw("a", Normal(0, 1)), Draw("b", Normal(0, 1))
    u = Add(a, Add(Mul(b, X), E1))
    q = ClusterLinear([4, 6, 5], ["a", "b"], 1, 2, X, u)
    assert check(q, ClusterCondIndep([a, b])) is Verdict.CERTIFIED
    # Given a alone, the shared slope b still links the rows
    assert check(q, ClusterCondIndep([a])) is Verdict.UNKNOWN


def test_cluster_rows_trivial_cases():
    # i.i.d. rows share nothing; a broadcast coin is fixed given its value
    assert check(IID(20, X), ClusterCondIndep([])) is Verdict.CERTIFIED
    coin = Bernoulli(F(1, 2))
    q = ConstantBroadcast(5, 4, coin)
    assert check(q, ClusterCondIndep([])) is Verdict.UNKNOWN
    assert check(q, ClusterCondIndep([Draw("coin", coin)])) is Verdict.CERTIFIED
