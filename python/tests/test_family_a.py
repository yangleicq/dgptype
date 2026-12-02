"""Clustered linear-regression (`ClusterLinear`) certification: the family-(a) fragment."""

from fractions import Fraction

from dgptype import (
    Add,
    ClusterIndep,
    ClusterLinear,
    Conj,
    Const,
    DesignInLp,
    Draw,
    Exp,
    Gamma,
    Mul,
    NamedTarget,
    Normal,
    Scale,
    SqrtScale,
    StudentT,
    Tanh,
    Verdict,
    check,
)

SIZES = [5] * 20
IDS = ["a", "u", "v"]
BETA1 = Fraction(1, 2)


def contract(beta1=BETA1, p=4, min_G=20):
    return Conj(ClusterIndep(min_G), Conj(NamedTarget("ols_slope", beta1), DesignInLp(p)))


def std_normal(i):
    return Draw(i, Normal(0, 1))


def hetero_random_slope(nu=4):
    x = Add(SqrtScale(Fraction(1, 2), std_normal("a")), SqrtScale(Fraction(1, 2), std_normal("w")))
    eps = SqrtScale(Fraction(nu - 2, nu), Draw("e", StudentT(nu)))
    noise = Mul(Scale(1, Exp(Scale(Fraction(1, 2), Tanh(x)))), eps)
    u = Add(Add(Scale(1, std_normal("u")), Mul(x, Scale(Fraction(1, 2), std_normal("v")))), noise)
    return ClusterLinear(SIZES, IDS, 0, BETA1, x, u), x


def test_heteroskedastic_random_slope_certified():
    q, _ = hetero_random_slope(nu=5)
    assert check(q, contract()) is Verdict.CERTIFIED


def test_gamma_noise_certified():
    x = std_normal("a")
    eps = SqrtScale(Fraction(1, 3), Add(Draw("e", Gamma(3)), Const(-3)))
    u = Add(Scale(1, std_normal("u")), eps)
    assert check(ClusterLinear(SIZES, IDS, 0, BETA1, x, u), contract()) is Verdict.CERTIFIED


def test_design_in_lp_refuted_for_heavy_tail_error_alone():
    # Only error term: sqrt((nu-2)/nu) * t(nu=4) -> infinite 4th moment
    x = std_normal("a")
    u = SqrtScale(Fraction(1, 2), Draw("e", StudentT(4)))
    q = ClusterLinear(SIZES, IDS, 0, BETA1, x, u)
    assert check(q, DesignInLp(4)) is Verdict.REFUTED
    assert check(q, contract()) is Verdict.REFUTED
    # with p = 3 the moment exists
    assert check(q, DesignInLp(3)) is Verdict.CERTIFIED


def test_named_target_wrong_value_unknown():
    q, _ = hetero_random_slope(nu=5)
    assert check(q, NamedTarget("ols_slope", Fraction(3, 4))) is Verdict.UNKNOWN
    assert check(q, NamedTarget("ols_slope", BETA1)) is Verdict.CERTIFIED


def test_endogenous_error_unknown():
    # Error term shares draw id "a" with x -> exogeneity not provable.
    x = std_normal("a")
    u = Add(Scale(1, std_normal("u")), Scale(Fraction(1, 2), std_normal("a")))
    q = ClusterLinear(SIZES, IDS, 0, BETA1, x, u)
    assert check(q, NamedTarget("ols_slope", BETA1)) is Verdict.UNKNOWN
    assert check(q, contract()) is Verdict.UNKNOWN
