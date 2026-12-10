"""Tests for NonDegenerate, Correlated, FullRankDesign, SubGaussian, NoAtoms and Lipschitz."""

from fractions import Fraction as F

import numpy as np

from dgptype import (
    Abs,
    Add,
    Bernoulli,
    Clip,
    Const,
    Correlated,
    Dependent,
    Draw,
    Exp,
    FullRankDesign,
    Ind,
    LinearVec,
    Lipschitz,
    Logistic,
    Mul,
    NoAtoms,
    NonDegenerate,
    Normal,
    ScalarDGP,
    Scale,
    Sin,
    StudentT,
    SubGaussian,
    Tanh,
    Uniform,
    Verdict,
    check,
)
from dgptype.sample import _canon, _draw, _eval

X = Draw("x", Normal(0, 1))
Z = Draw("z", Normal(0, 1))
V = Draw("v", Normal(0, 1))
U = Draw("u", Uniform(-1, 1))
B = Draw("b", Bernoulli(F(1, 2)))


def test_dependent():
    a = Draw("a", Normal(0, 1))
    e0, e1 = Draw("e0", Normal(0, 1)), Draw("e1", Normal(0, 1))
    q = ScalarDGP(X)
    # Shared affine draw: Cov(Z + V, Z) = 1
    assert check(q, Dependent([Add(Z, V)], [Z])) is Verdict.CERTIFIED
    # The same non-degenerate nonlinear expression on both sides
    assert check(q, Dependent([Exp(Z)], [Exp(Z)])) is Verdict.CERTIFIED
    # Confounding is present: given X, treatment score and outcome share the confounder V
    t = Add(X, Add(V, Draw("ut", Normal(0, 1))))
    y = Add(X, Add(V, e1))
    assert check(q, Dependent([t], [y], [X])) is Verdict.CERTIFIED
    # A random effect: dependent marginally, independent given it
    assert check(q, Dependent([Add(a, e0)], [Add(a, e1)])) is Verdict.CERTIFIED
    assert check(q, Dependent([Add(a, e0)], [Add(a, e1)], [a])) is Verdict.REFUTED
    # Independent draws
    assert check(q, Dependent([Z], [V])) is Verdict.REFUTED
    # X and X^2 are dependent but uncorrelated: outside the rules
    assert check(q, Dependent([X], [Mul(X, X)])) is Verdict.UNKNOWN
    # sign(X) and |X| are independent for symmetric X: never certified
    assert check(q, Dependent([Ind(X, 0)], [Abs(X)])) is Verdict.UNKNOWN


def _sample(exprs, n, seed):
    rng = np.random.default_rng(seed)
    cache: dict[tuple[str, str], np.ndarray] = {}

    def look(id_, d):
        key = (id_, _canon(d))
        if key not in cache:
            cache[key] = _draw(d, rng, n)
        return cache[key]

    return [np.broadcast_to(_eval(e, look), (n,)) for e in exprs]


def test_non_degenerate():
    assert check(ScalarDGP(X), NonDegenerate()) is Verdict.CERTIFIED
    assert check(ScalarDGP(Add(X, Const(3))), NonDegenerate()) is Verdict.CERTIFIED
    # An expression without draws is a constant
    assert check(ScalarDGP(Add(Const(1), Const(2))), NonDegenerate()) is Verdict.REFUTED
    # Cancellation X - X is degenerate but outside the rules: never certified
    assert check(ScalarDGP(Add(X, Scale(-1, X))), NonDegenerate()) is Verdict.UNKNOWN


def test_correlated_instrument_relevance():
    # Relevance: X = Z/2 + V is correlated with the instrument Z (Cov = 1/2)
    x_endog = Add(Scale(F(1, 2), Z), V)
    assert check(ScalarDGP(Z), Correlated(Z, x_endog)) is Verdict.CERTIFIED
    # Non-Gaussian shared draw, negative covariance
    assert check(ScalarDGP(U), Correlated(Add(U, Z), Scale(-2, U))) is Verdict.CERTIFIED
    # Independent expressions are uncorrelated: refuted
    assert check(ScalarDGP(Z), Correlated(Z, V)) is Verdict.REFUTED
    # Z + V and Z - V are uncorrelated although they share draws: never certified
    assert check(ScalarDGP(Z), Correlated(Add(Z, V), Add(Z, Scale(-1, V)))) is Verdict.UNKNOWN
    # Correlated through a nonlinear map: outside the rule
    assert check(ScalarDGP(Z), Correlated(Exp(Z), Z)) is Verdict.UNKNOWN


def test_full_rank_design():
    x1, x2, u = Draw("x1", Normal(0, 1)), Draw("x2", Uniform(0, 1)), Draw("e", Normal(0, 1))
    assert check(LinearVec(100, (x1, x2), 0, (1, 1), u), FullRankDesign()) is Verdict.CERTIFIED
    # A repeated or a constant regressor gives an exact affine dependency
    assert check(LinearVec(100, (x1, x1), 0, (1, 1), u), FullRankDesign()) is Verdict.REFUTED
    assert check(LinearVec(100, (x1, Const(2)), 0, (1, 1), u), FullRankDesign()) is Verdict.REFUTED
    # Hidden collinearity x and 2x is not detected, but never certified
    assert check(LinearVec(100, (x1, Scale(2, x1)), 0, (1, 1), u), FullRankDesign()) is Verdict.UNKNOWN
    # No regressors in a scalar design
    assert check(ScalarDGP(x1), FullRankDesign()) is Verdict.UNKNOWN


def test_sub_gaussian():
    n2 = Draw("n2", Normal(0, 2))  # variance 4
    assert check(ScalarDGP(n2), SubGaussian(4)) is Verdict.CERTIFIED
    assert check(ScalarDGP(n2), SubGaussian(5)) is Verdict.CERTIFIED
    # A sub-Gaussian proxy is at least the variance
    assert check(ScalarDGP(n2), SubGaussian(3)) is Verdict.REFUTED
    # Hoeffding: U[-1, 1] has proxy (b - a)^2 / 4 = 1
    assert check(ScalarDGP(U), SubGaussian(1)) is Verdict.CERTIFIED
    # The optimal proxy 1/3 is outside Hoeffding's bound: no verdict
    assert check(ScalarDGP(U), SubGaussian(F(1, 2))) is Verdict.UNKNOWN
    # Independent sums add proxies; scaling multiplies by k^2
    assert check(ScalarDGP(Add(X, U)), SubGaussian(2)) is Verdict.CERTIFIED
    assert check(ScalarDGP(Scale(3, X)), SubGaussian(9)) is Verdict.CERTIFIED
    # A bounded transform of an unbounded draw
    assert check(ScalarDGP(Logistic(X)), SubGaussian(F(1, 4))) is Verdict.CERTIFIED
    # Student-t has no exponential moments
    assert check(ScalarDGP(Draw("t", StudentT(3))), SubGaussian(100)) is Verdict.REFUTED


def test_sub_gaussian_monte_carlo():
    # The empirical MGF of the centred certified expression stays below exp(c t^2 / 2)
    e = Add(X, U)
    assert check(ScalarDGP(e), SubGaussian(2)) is Verdict.CERTIFIED
    (s,) = _sample([e], 400_000, seed=3)
    s = s - s.mean()
    for t in (0.5, 1.0, 1.5):
        assert np.mean(np.exp(t * s)) <= np.exp(2 * t * t / 2) * 1.01


def test_no_atoms():
    assert check(ScalarDGP(X), NoAtoms()) is Verdict.CERTIFIED
    assert check(ScalarDGP(Add(X, B)), NoAtoms()) is Verdict.CERTIFIED  # atomless summand
    assert check(ScalarDGP(Mul(X, Z)), NoAtoms()) is Verdict.CERTIFIED
    assert check(ScalarDGP(Abs(X)), NoAtoms()) is Verdict.CERTIFIED
    assert check(ScalarDGP(Logistic(Scale(2, U))), NoAtoms()) is Verdict.CERTIFIED
    # Finitely valued: Bernoulli, indicators, sums of Bernoullis
    assert check(ScalarDGP(B), NoAtoms()) is Verdict.REFUTED
    assert check(ScalarDGP(Ind(X, 0)), NoAtoms()) is Verdict.REFUTED
    assert check(ScalarDGP(Add(B, Draw("b2", Bernoulli(F(1, 3))))), NoAtoms()) is Verdict.REFUTED
    # Clipping creates atoms at the bounds, but there is no rule for it
    assert check(ScalarDGP(Clip(X, -1, 1)), NoAtoms()) is Verdict.UNKNOWN


def test_no_atoms_ties():
    # Certified: no ties in a large sample; refuted: ties
    (a,) = _sample([Add(X, B)], 100_000, seed=5)
    (b,) = _sample([Add(B, Draw("b2", Bernoulli(F(1, 3))))], 100_000, seed=5)
    assert len(np.unique(a)) == len(a)
    assert len(np.unique(b)) <= 3


def test_lipschitz():
    m = Add(Logistic(X), Sin(X))  # 1/4 + 1
    assert check(ScalarDGP(X), Lipschitz(m, [X], F(5, 4))) is Verdict.CERTIFIED
    assert check(ScalarDGP(X), Lipschitz(m, [X], 2)) is Verdict.CERTIFIED
    assert check(ScalarDGP(X), Lipschitz(m, [X], 1)) is Verdict.UNKNOWN
    # Two inputs, sup norm: |2 Δx1| + |Δ tanh x2| ≤ 3 max |Δx_i|
    x1, x2 = Draw("x1", Normal(0, 1)), Draw("x2", Normal(0, 1))
    assert check(ScalarDGP(x1), Lipschitz(Add(Scale(-2, x1), Tanh(x2)), [x1, x2], 3)) is Verdict.CERTIFIED
    # A regression function with noise is not a function of x
    assert check(ScalarDGP(X), Lipschitz(Add(X, Z), [X], 100)) is Verdict.UNKNOWN
    # exp is not globally Lipschitz
    assert check(ScalarDGP(X), Lipschitz(Exp(X), [X], 100)) is Verdict.UNKNOWN


def test_lipschitz_monte_carlo():
    # Difference quotients of the certified function stay below its constant
    m = Add(Logistic(Scale(2, X)), Abs(Sin(X)))  # 2 * 1/4 + 1 = 3/2
    assert check(ScalarDGP(X), Lipschitz(m, [X], F(3, 2))) is Verdict.CERTIFIED
    rng = np.random.default_rng(0)
    xs = rng.normal(size=200_000)
    ys = xs + rng.normal(scale=0.1, size=xs.size)
    f = lambda t: 1 / (1 + np.exp(-2 * t)) + np.abs(np.sin(t))  # noqa: E731
    q = np.abs(f(xs) - f(ys)) / np.abs(xs - ys)
    assert q.max() <= 1.5 + 1e-9
