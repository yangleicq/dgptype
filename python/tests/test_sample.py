"""Statistical and exact tests of the NumPy/SciPy sampler against the Lean denotation."""

from fractions import Fraction

import numpy as np
import pytest
from scipy import special, stats

from dgptype import (
    GLM,
    IID,
    Add,
    BanditOPE,
    Bernoulli,
    Categorical,
    Center,
    Clip,
    Clustered,
    ClusterLinear,
    Const,
    ConstantBroadcast,
    Draw,
    Exp,
    Gamma,
    HasSupport,
    LinearClustered,
    Logistic,
    Mul,
    NamedTarget,
    Normal,
    PotentialOutcomes,
    PropensityModel,
    ScalarDGP,
    Scale,
    SqrtScale,
    StudentT,
    Tanh,
    TruncNormal,
    Uniform,
    Verdict,
    check,
    sample,
)

N = 20_000
ALPHA = 1e-4  # per-test KS level; seeds are fixed, so the suite is deterministic


def rng(seed: int) -> np.random.Generator:
    return np.random.default_rng(seed)


# --------------------------------------------------------------------------- primitive laws
@pytest.mark.parametrize(
    ("dist", "law"),
    [
        (Normal(1, 2), stats.norm(1, 2)),
        (TruncNormal(Fraction(1, 2), 1, -1, 2), stats.truncnorm(-1.5, 1.5, loc=0.5, scale=1)),
        (StudentT(5), stats.t(5)),
        (StudentT(Fraction(5, 2)), stats.t(2.5)),
        (Uniform(-1, 3), stats.uniform(-1, 4)),
        (Gamma(Fraction(3, 2)), stats.gamma(1.5)),
        (Gamma(1), stats.expon()),
    ],
)
def test_primitive_matches_law(dist, law):
    s = sample(ScalarDGP(Draw("z", dist)), rng(1), n=N)
    assert stats.kstest(s.x, law.cdf).pvalue > ALPHA


def test_bernoulli_law():
    x = sample(ScalarDGP(Draw("z", Bernoulli(Fraction(3, 10)))), rng(2), n=N).x
    assert set(np.unique(x)) <= {0.0, 1.0}
    assert abs(x.mean() - 0.3) < 4 * np.sqrt(0.3 * 0.7 / N)


# --------------------------------------------------------------------------- expressions
def test_same_key_is_one_draw_and_distinct_keys_are_independent():
    z = Draw("z", Normal(0, 1))
    assert np.all(sample(ScalarDGP(Add(z, Scale(-1, z))), rng(3), n=1000).x == 0)
    s = sample(PropensityModel(z, Draw("w", Normal(0, 1))), rng(4), n=N)
    assert abs(np.corrcoef(s.x, s.y)[0, 1]) < 4 / np.sqrt(N)


@pytest.mark.parametrize(
    ("make", "f"),
    [
        (lambda z: Logistic(z), special.expit),
        (lambda z: Tanh(z), np.tanh),
        (lambda z: Exp(z), np.exp),
        (lambda z: Clip(z, -1, Fraction(1, 2)), lambda v: np.clip(v, -1, 0.5)),
        (lambda z: SqrtScale(2, z), lambda v: np.sqrt(2) * v),
        (lambda z: Mul(z, z), lambda v: v * v),
        (lambda z: Add(Scale(3, z), Const(-1)), lambda v: 3 * v - 1),
    ],
)
def test_expression_semantics(make, f):
    z = Draw("z", Normal(0, 1))
    s = sample(PropensityModel(z, make(z)), rng(5), n=1000)
    np.testing.assert_allclose(s.y, f(s.x), rtol=1e-12, atol=0)


# --------------------------------------------------------------------------- validity
@pytest.mark.parametrize(
    "q",
    [
        ScalarDGP(Add(Draw("z", Normal(0, 1)), Draw("z", Normal(0, 2)))),
        ScalarDGP(Draw("z", Normal(0, -1))),
        ScalarDGP(Draw("z", Uniform(1, 1))),
        ScalarDGP(Clip(Draw("z", Normal(0, 1)), 1, -1)),
        ScalarDGP(SqrtScale(-1, Draw("z", Normal(0, 1)))),
        ScalarDGP(Scale(0, Draw("z", Gamma(0)))),
    ],
)
def test_invalid_ast_is_rejected_like_the_checker(q):
    assert check(q, HasSupport(-1, 1)) is Verdict.INVALID_INPUT
    with pytest.raises(ValueError):
        sample(q, rng(0), n=10)


@pytest.mark.parametrize(
    "q",
    [
        ClusterLinear([], ["a"], 0, 1, Draw("a", Normal(0, 1)), Const(0)),
        ClusterLinear([3, 0], ["a"], 0, 1, Draw("a", Normal(0, 1)), Const(0)),
    ],
)
def test_invalid_design_is_rejected(q):
    with pytest.raises(ValueError, match="sizes >= 1"):
        sample(q, rng(0))


def test_invalid_iid_reports_size_or_distribution():
    with pytest.raises(ValueError, match="IID needs n >= 1"):
        sample(IID(0, Const(1)), rng(0))
    with pytest.raises(ValueError, match=r"ill-formed distribution Normal\(mu=0, sigma=-1\)"):
        sample(IID(1, Tanh(Draw("bad", Normal(0, -1)))), rng(0))


def test_deep_certified_expression_samples():
    e = Const(1)
    expected = 1.0
    for _ in range(900):
        e = Tanh(e)
        expected = np.tanh(expected)
    q = IID(2, e)
    assert check(q, HasSupport(-1, 1)) is Verdict.CERTIFIED
    np.testing.assert_allclose(sample(q, rng(0)).x, [expected, expected])


@pytest.mark.parametrize(
    "q",
    [
        IID(np.int64(10), Const(1)),
        Clustered(np.int64(2), np.int64(5), "cluster", Const(1), Const(0)),
        ConstantBroadcast(np.int64(2), np.int64(5), Normal()),
        LinearClustered(np.int64(2), np.int64(5), "cluster", 0, 1, Const(1), Const(0), Const(0)),
        ClusterLinear([np.int64(4), np.int64(6)], [], 0, 1, Const(1), Const(0)),
        PotentialOutcomes(np.int64(10), Const(1), Const(0), Const(0), Const(1)),
        GLM(np.int64(10), Const(1), Const(1), 1),
        BanditOPE(np.int64(10), Const(1), Const(1)),
    ],
)
def test_numpy_integer_design_sizes(q):
    assert check(q, HasSupport(-1, 1)) is not Verdict.INVALID_INPUT
    assert sample(q, rng(0)).x.shape == (10,)


def test_fractional_cluster_size_is_not_truncated():
    q = ClusterLinear([2.7, 3], [], 0, 1, Const(1), Const(0))
    with pytest.raises(TypeError):
        sample(q, rng(0))
    with pytest.raises(TypeError):
        check(q, HasSupport(-1, 1))


def test_size_argument():
    with pytest.raises(ValueError):
        sample(ScalarDGP(Const(1)), rng(0))
    with pytest.raises(ValueError):
        sample(IID(3, Const(1)), rng(0), n=3)


# --------------------------------------------------------------------------- designs
def test_constant_broadcast_copies_one_coin():
    s = sample(ConstantBroadcast(5, 3, Bernoulli(Fraction(1, 2))), rng(6))
    assert s.x.shape == (15,) and len(set(s.x)) == 1
    np.testing.assert_array_equal(s.cluster, np.repeat(np.arange(5), 3))


def test_iid_rows_are_fresh():
    s = sample(IID(50, Draw("z", Normal(0, 1))), rng(7))
    np.testing.assert_array_equal(s.cluster, np.arange(50))
    assert len(set(s.x)) == 50


def test_clustered_shares_cluster_ids_only():
    c, r = Draw("c", Normal(0, 1)), Draw("r", Normal(0, 1))
    # an ID of e_cluster is cluster-level wherever it occurs, also inside e_row
    s = sample(Clustered(30, 4, "cluster", c, c), rng(8))
    assert all(len(set(s.x[s.cluster == g])) == 1 for g in range(30))
    s = sample(Clustered(30, 4, "cluster", c, r), rng(8))
    assert all(len(set(s.x[s.cluster == g])) == 4 for g in range(30))


def test_linear_clustered_x_level():
    ex, eu, ee = Draw("x", Normal(0, 1)), Draw("u", Normal(0, 1)), Draw("e", Normal(0, 1))
    s = sample(LinearClustered(20, 5, "cluster", 1, 2, ex, eu, ee), rng(9))
    assert all(len(set(s.x[s.cluster == g])) == 1 for g in range(20))
    s = sample(LinearClustered(20, 5, "within_cluster", 1, 2, ex, eu, ee), rng(9))
    assert all(len(set(s.x[s.cluster == g])) == 5 for g in range(20))


def test_unequal_clusters_reuse_draws_across_outputs_and_resample():
    a = Draw("a", Normal(1, 2))
    w = Draw("w", Uniform(-1, 1))
    sizes = [1, 3, 2]
    q = ClusterLinear(sizes, ["a"], Fraction(-1, 2), 2, Add(a, w), Add(w, a))
    actual, reference = rng(21), rng(21)
    for layout in ([0, 1, 1, 1, 2, 2], [0, 1, 1, 1, 2, 2], [0, 0, 1, 2, 2, 2]):
        sizes[:] = np.bincount(layout).tolist()
        s = sample(q, actual)
        c = reference.normal(1, 2, 3)[layout]
        r = reference.uniform(-1, 1, 6)
        np.testing.assert_array_equal(s.cluster, layout)
        np.testing.assert_array_equal(s.x, c + r)
        np.testing.assert_array_equal(s.y, -0.5 + (2 * (c + r) + (r + c)))


def test_plan_handles_constants_and_categorical_parameters():
    s = sample(ClusterLinear([1, 2], [], 1, -1, Const(2), Const(3)), rng(22))
    np.testing.assert_array_equal(s.x, [2, 2, 2])
    np.testing.assert_array_equal(s.y, [2, 2, 2])
    cat = Draw("k", Categorical((Fraction(1, 4), 0, Fraction(3, 4))))
    s = sample(IID(30, cat), rng(23))
    np.testing.assert_array_equal(s.x, rng(23).choice(3, 30, p=[0.25, 0, 0.75]))


def test_conflicting_plan_draws_rejected_before_sampling():
    source = rng(24)
    q = ClusterLinear([2], [], 0, 1, Draw("x", Normal()), Draw("x", StudentT(3)))
    with pytest.raises(ValueError, match="draw id 'x'"):
        sample(q, source)
    assert source.random() == rng(24).random()


def _icc(v: np.ndarray, cl: np.ndarray, m: int) -> float:
    """One-way ANOVA intraclass correlation for balanced clusters of size m."""
    G = cl.max() + 1
    means = np.bincount(cl, v) / m
    msb = m * np.sum((means - v.mean()) ** 2) / (G - 1)
    msw = np.sum((v - means[cl]) ** 2) / (G * (m - 1))
    return (msb - msw) / (msb + (m - 1) * msw)


def test_cluster_linear_covariate_icc():
    rho = Fraction(3, 10)
    x = Add(SqrtScale(rho, Draw("a", Normal(0, 1))), SqrtScale(1 - rho, Draw("w", Normal(0, 1))))
    s = sample(ClusterLinear([5] * 4000, ["a"], 0, 1, x, Const(0)), rng(10))
    assert abs(s.x.var() - 1) < 0.03
    assert abs(_icc(s.x, s.cluster, 5) - 0.3) < 0.03


# --------------------------------------------------------------------------- checker agreement
def _clustered_regression(G: int, u_extra=None) -> ClusterLinear:
    x = Add(SqrtScale(Fraction(1, 2), Draw("a", Normal(0, 1))), SqrtScale(Fraction(1, 2), Draw("w", Normal(0, 1))))
    eps = SqrtScale(Fraction(3, 5), Draw("e", StudentT(5)))
    u = Add(
        Scale(Fraction(1, 2), Draw("u", Normal(0, 1))),
        Add(Mul(x, Scale(Fraction(1, 2), Draw("v", Normal(0, 1)))),
            Mul(Exp(Scale(Fraction(1, 2), Tanh(x))), eps)),
    )
    if u_extra is not None:
        u = Add(u, u_extra)
    return ClusterLinear([5] * G, ["a", "u", "v"], 1, Fraction(3, 2), x, u)


def _slope(s) -> float:
    return float(np.cov(s.x, s.y)[0, 1] / s.x.var(ddof=1))


def test_certified_ols_slope_is_the_population_slope():
    target = NamedTarget("ols_slope", Fraction(3, 2))
    assert check(_clustered_regression(40), target) is Verdict.CERTIFIED
    assert abs(_slope(sample(_clustered_regression(20_000), rng(11))) - 1.5) < 0.03


def test_endogenous_error_is_not_certified_and_shifts_the_slope():
    q = _clustered_regression(40, u_extra=Draw("w", Normal(0, 1)))  # u now correlated with x
    assert check(q, NamedTarget("ols_slope", Fraction(3, 2))) is Verdict.UNKNOWN
    slope = _slope(sample(_clustered_regression(20_000, u_extra=Draw("w", Normal(0, 1))), rng(12)))
    assert abs(slope - (1.5 + np.sqrt(0.5))) < 0.05


@pytest.mark.parametrize(
    ("e", "lo", "hi"),
    [
        (Logistic(Draw("z", TruncNormal(0, 1, -2, 2))), Fraction(1, 20), Fraction(19, 20)),
        (Tanh(Draw("z", StudentT(1))), -1, 1),
        (Add(Clip(Draw("z", StudentT(3)), -2, 3), Draw("w", Uniform(0, 1))), -2, 4),
        (Mul(Draw("z", Uniform(-1, 2)), Draw("w", Uniform(0, 3))), -3, 6),
        (SqrtScale(2, Draw("z", Uniform(-1, 1))), -2, 2),
        (Exp(Scale(Fraction(1, 2), Draw("z", Uniform(-1, 1)))), 0, 3),
    ],
)
def test_certified_support_contains_every_sample(e, lo, hi):
    q = ScalarDGP(e)
    assert check(q, HasSupport(lo, hi)) is Verdict.CERTIFIED
    x = sample(q, rng(13), n=N).x
    assert x.min() >= lo and x.max() <= hi


def test_center_exact_bernoulli_one_third():
    """Center(Bernoulli(1/3)) must subtract the exact population mean 1/3, not a Monte Carlo estimate."""
    from dgptype.sample import exact_mean

    b = Draw("b", Bernoulli(Fraction(1, 3)))
    assert exact_mean(b) == pytest.approx(1.0 / 3.0, rel=0, abs=1e-15)
    vals = np.unique(sample(IID(5_000, Center(b)), rng(14)).x)
    assert len(vals) == 2
    assert np.allclose(vals, [-1.0 / 3.0, 2.0 / 3.0], rtol=0, atol=1e-15)


def test_center_exact_affine_normal_exp():
    from dgptype.sample import exact_mean

    e = Exp(Scale(Fraction(1, 2), Draw("z", Normal(0, 1))))
    assert exact_mean(e) == pytest.approx(np.exp(0.125), rel=1e-15, abs=0)


def test_center_unsupported_requires_explicit_approx_flag():
    """Unsupported Center(e) expressions must not silently fall back to approximate centering."""
    q = IID(100, Center(Tanh(Draw("g", Gamma(2)))))
    with pytest.raises(NotImplementedError):
        sample(q, rng(15))
    s = sample(q, rng(15), allow_approx_center=True)
    assert s.x.shape == (100,)


def test_glm_rows_share_draws_and_respect_certified_support():
    z = Draw("z", Uniform(-1, 1))
    q = GLM(N, z, Add(Const(1), Scale(2, z)), 2)
    assert check(q, HasSupport(-1, 3)) is Verdict.CERTIFIED  # about the linear predictor
    s = sample(q, rng(16))
    assert np.allclose(s.y, 1 + 2 * s.x)  # x and eta read the same draw within a row
    assert s.y.min() >= -1 and s.y.max() <= 3
    assert stats.kstest(s.x, stats.uniform(-1, 2).cdf).pvalue > ALPHA
    assert len(np.unique(s.cluster)) == N  # i.i.d. rows


def test_bandit_ope_propensity_overlap_and_shared_reward_draw():
    z = Draw("z", TruncNormal(0, 1, -2, 2))
    q = BanditOPE(N, Logistic(z), Add(z, Draw("r", Normal(0, 1))))
    assert check(q, HasSupport(Fraction(1, 20), Fraction(19, 20))) is Verdict.CERTIFIED
    s = sample(q, rng(17))
    assert s.x.min() >= 0.05 and s.x.max() <= 0.95
    assert np.corrcoef(s.x, s.y)[0, 1] > 0.3  # the reward reads the propensity's draw
    assert abs(np.corrcoef(s.x[:-1], s.x[1:])[0, 1]) < 0.03  # rounds are independent


@pytest.mark.parametrize(
    "q",
    [
        GLM(5, Draw("x", Normal(0, 1)), Draw("x", Uniform(0, 1)), 1),
        BanditOPE(5, Logistic(Draw("x", Normal(0, 1))), Draw("x", Uniform(0, 1))),
    ],
)
def test_glm_and_bandit_ope_reject_what_the_checker_rejects(q):
    assert check(q, HasSupport(-10, 10)) is Verdict.INVALID_INPUT
    with pytest.raises(ValueError):
        sample(q, rng(18))
