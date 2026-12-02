"""Tier 1 item 4 (``t1sym``): ``Symmetric(center)`` on the primary expression of a DGP.

Semantics (Lean ``DGPType.Model.ExprSymmetric``): ``PE.map (e - c) = PE.map (c - e)``.
"""

from fractions import Fraction as F

import numpy as np
import pytest
from scipy import stats

from dgptype import (
    IID,
    Add,
    Bernoulli,
    Clip,
    Const,
    Draw,
    Exp,
    Gamma,
    GaussianPValues,
    Logistic,
    Ncdf,
    Normal,
    ScalarDGP,
    Scale,
    Sin,
    SqrtScale,
    StudentT,
    Symmetric,
    Tanh,
    TruncNormal,
    Uniform,
    Verdict,
    check,
    sample,
)


def laplace(a="a", b="b"):
    """`sqrt(1/2) (G1 - G2)` with `G1, G2` i.i.d. Gamma(1): a Laplace variable, symmetric about 0."""
    return SqrtScale(F(1, 2), Add(Draw(a, Gamma(1)), Scale(-1, Draw(b, Gamma(1)))))


def test_primitive_laws_certified():
    assert check(ScalarDGP(Draw("z", Normal(1, 1))), Symmetric(1)) is Verdict.CERTIFIED
    assert check(ScalarDGP(Draw("z", Normal(0, 2))), Symmetric(0)) is Verdict.CERTIFIED
    assert check(ScalarDGP(Draw("t", StudentT(3))), Symmetric(0)) is Verdict.CERTIFIED
    assert check(ScalarDGP(Draw("u", Uniform(0, 4))), Symmetric(2)) is Verdict.CERTIFIED
    assert check(ScalarDGP(Draw("c", Bernoulli(F(1, 2)))), Symmetric(F(1, 2))) is Verdict.CERTIFIED
    assert check(ScalarDGP(Draw("w", TruncNormal(1, 1, 0, 2))), Symmetric(1)) is Verdict.CERTIFIED
    assert check(IID(5, Draw("z", Normal(3, 1))), Symmetric(3)) is Verdict.CERTIFIED


def test_laplace_construction_certified():
    assert check(ScalarDGP(laplace()), Symmetric(0)) is Verdict.CERTIFIED
    # the same construction with one shared draw id is the zero variable, outside the rule
    same = SqrtScale(F(1, 2), Add(Draw("a", Gamma(1)), Scale(-1, Draw("a", Gamma(1)))))
    assert check(ScalarDGP(same), Symmetric(0)) is Verdict.UNKNOWN
    # different laws: the difference is not exchangeable
    skew = SqrtScale(F(1, 2), Add(Draw("a", Gamma(1)), Scale(-1, Draw("b", Gamma(2)))))
    assert check(ScalarDGP(skew), Symmetric(0)) is Verdict.UNKNOWN


def test_wrong_center_is_refuted():
    assert check(ScalarDGP(Draw("z", Normal(1, 1))), Symmetric(0)) is Verdict.REFUTED
    assert check(ScalarDGP(Draw("t", StudentT(3))), Symmetric(1)) is Verdict.REFUTED
    assert check(ScalarDGP(laplace()), Symmetric(F(1, 3))) is Verdict.REFUTED
    assert check(ScalarDGP(Draw("u", Uniform(0, 4))), Symmetric(1)) is Verdict.REFUTED


def test_unknown_cases():
    assert check(ScalarDGP(Draw("g", Gamma(2))), Symmetric(2)) is Verdict.UNKNOWN
    assert check(ScalarDGP(Draw("c", Bernoulli(F(1, 3)))), Symmetric(F(1, 3))) is Verdict.UNKNOWN
    assert check(ScalarDGP(Exp(Draw("z", Normal(0, 1)))), Symmetric(1)) is Verdict.UNKNOWN
    # `clip` is odd only for a symmetric window
    assert check(ScalarDGP(Clip(Draw("z", Normal(0, 1)), 0, 1)), Symmetric(F(1, 2))) is Verdict.UNKNOWN
    # p-value DGPs have no scalar primary expression
    pv = GaussianPValues(2, (0, 0), (2,), F(1, 2))
    assert check(pv, Symmetric(0)) is Verdict.UNKNOWN


def test_closure_rules():
    z = Draw("z", Normal(1, 1))
    assert check(ScalarDGP(Scale(2, z)), Symmetric(2)) is Verdict.CERTIFIED
    assert check(ScalarDGP(Scale(2, z)), Symmetric(1)) is Verdict.REFUTED
    assert check(ScalarDGP(Add(z, Draw("u", Uniform(0, 2)))), Symmetric(2)) is Verdict.CERTIFIED
    assert check(ScalarDGP(Add(z, Const(5))), Symmetric(6)) is Verdict.CERTIFIED
    # dependent summands (same draw id) are outside the independent-sum rule
    assert check(ScalarDGP(Add(z, z)), Symmetric(2)) is Verdict.UNKNOWN
    n = Draw("n", Normal(0, 1))
    t = Draw("t", StudentT(5))
    assert check(ScalarDGP(Logistic(n)), Symmetric(F(1, 2))) is Verdict.CERTIFIED
    assert check(ScalarDGP(Ncdf(n)), Symmetric(F(1, 2))) is Verdict.CERTIFIED
    assert check(ScalarDGP(Ncdf(n)), Symmetric(0)) is Verdict.REFUTED
    assert check(ScalarDGP(Tanh(t)), Symmetric(0)) is Verdict.CERTIFIED
    assert check(ScalarDGP(Sin(n)), Symmetric(0)) is Verdict.CERTIFIED
    assert check(ScalarDGP(Clip(n, -2, 2)), Symmetric(0)) is Verdict.CERTIFIED
    assert check(ScalarDGP(SqrtScale(2, laplace())), Symmetric(0)) is Verdict.CERTIFIED
    # odd functions are only symmetric about 0 when the argument is
    assert check(ScalarDGP(Tanh(Draw("z", Normal(1, 1)))), Symmetric(0)) is Verdict.UNKNOWN


def test_sampler_symmetric_about_center():
    """The sampler agrees with the certified verdicts and with the refutation."""
    rng = np.random.default_rng(20260707)
    for dgp, c in [
        (ScalarDGP(laplace()), 0.0),
        (ScalarDGP(Draw("t", StudentT(3))), 0.0),
        (ScalarDGP(Draw("z", Normal(1, 1))), 1.0),
        (ScalarDGP(Logistic(Draw("n", Normal(0, 1)))), 0.5),
        (ScalarDGP(Draw("w", TruncNormal(1, 1, 0, 2))), 1.0),
    ]:
        x = sample(dgp, rng, n=20_000).x
        h = len(x) // 2
        p = stats.ks_2samp(x[:h] - c, c - x[h:]).pvalue
        assert p > 1e-3, (dgp, p)
    # the wrong centre is detected
    x = sample(ScalarDGP(Draw("z", Normal(1, 1))), rng, n=20_000).x
    h = len(x) // 2
    assert stats.ks_2samp(x[:h] - 0.0, 0.0 - x[h:]).pvalue < 1e-6
    # the Gamma law (UNKNOWN above) is genuinely not symmetric
    g = sample(ScalarDGP(Draw("g", Gamma(2))), rng, n=20_000).x
    assert stats.ks_2samp(g[:h] - 2.0, 2.0 - g[h:]).pvalue < 1e-6


def test_symmetric_json_roundtrip():
    assert Symmetric(F(1, 2)).to_json() == {"kind": "symmetric", "center": {"num": 1, "den": 2}}
    with pytest.raises(TypeError):
        Symmetric(True).to_json()
