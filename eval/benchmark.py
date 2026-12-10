"""Independently labelled benchmark for RQ1/RQ2.

Every case is a DGP, a contract and a ground-truth label derived by hand from the mathematical
denotation (`DGPType.Model`), never from the checker:

* ``holds``     the denotation satisfies the contract;
* ``fails``     it does not;
* ``malformed`` the AST is ill-formed, so the expected verdict is ``INVALID_INPUT``.

``why`` records the derivation. Categories: support/overlap, moments, symmetry/independence,
estimand, malformed.
"""

from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction as F
from typing import Any

from dgptype import (
    IID,
    Add,
    Bernoulli,
    Bounded,
    Clip,
    ClusterIndep,
    ClusterLinear,
    Clustered,
    Conj,
    Const,
    ConstantBroadcast,
    DesignInLp,
    Draw,
    Exp,
    Gamma,
    HasSupport,
    InLp,
    LinearClustered,
    Logistic,
    Mul,
    NamedTarget,
    Normal,
    PropensityModel,
    RowExchangeable,
    ScalarDGP,
    Scale,
    SqrtScale,
    StudentT,
    Tanh,
    TruncNormal,
    Uniform,
)
# BEGIN t1sym
from dgptype import GaussianPValues, NullsUniform, Symmetric  # noqa: E402  (Tier 1: t1sym, t1pv)
# END t1sym
# BEGIN t2prds
from dgptype import Prds  # noqa: E402  (Tier 2: t2prds)
# END t2prds


@dataclass(frozen=True)
class Case:
    id: str
    category: str
    dgp: Any
    contract: Any
    label: str  # "holds" | "fails" | "malformed"
    why: str


def N(id_: str, mu: Any = 0, s: Any = 1) -> Draw:
    return Draw(id_, Normal(mu, s))


def T(id_: str, nu: Any) -> Draw:
    return Draw(id_, StudentT(nu))


def U(id_: str, a: Any = -1, b: Any = 1) -> Draw:
    return Draw(id_, Uniform(a, b))


def TN(id_: str, a: Any = -2, b: Any = 2) -> Draw:
    return Draw(id_, TruncNormal(0, 1, a, b))


def S(e: Any) -> ScalarDGP:
    return ScalarDGP(e)


OLS = "ols_slope"


def _family_a(eps: Any, *, het: bool = True, extra: Any = None, G: int = 40) -> ClusterLinear:
    """y = 1 + 3/2 x + u, x = sqrt(1/2) a_g + sqrt(1/2) w, u = u_g/2 + x v_g/2 + s(x) eps."""
    x = Add(SqrtScale(F(1, 2), N("a")), SqrtScale(F(1, 2), N("w")))
    noise = Mul(Exp(Scale(F(1, 2), Tanh(x))), eps) if het else Scale(F(3, 2), eps)
    u = Add(Scale(F(1, 2), N("u")), Add(Mul(x, Scale(F(1, 2), N("v"))), noise))
    if extra is not None:
        u = Add(u, extra)
    return ClusterLinear([10] * G, ["a", "u", "v"], 1, F(3, 2), x, u)


A_CONTRACT = Conj(ClusterIndep(40), Conj(NamedTarget(OLS, F(3, 2)), DesignInLp(4)))
T5_STD = SqrtScale(F(3, 5), T("e", 5))


# BEGIN t1sym
_LAPLACE = SqrtScale(F(1, 2), Add(Draw("a", Gamma(1)), Scale(-1, Draw("b", Gamma(1)))))
# END t1sym

CASES: list[Case] = [
    # ------------------------------------------------------------------ support / overlap
    Case("ovl-trunc-logistic", "support", PropensityModel(TN("x"), Logistic(TN("x"))), HasSupport(F(1, 20), F(19, 20)), "holds",
         "x in [-2,2] a.s.; sigmoid increasing; sigmoid(2)=0.881<0.95"),
    Case("ovl-normal-logistic", "support", PropensityModel(N("x"), Logistic(N("x"))), HasSupport(F(1, 20), F(19, 20)), "fails",
         "P(sigmoid(X)<0.05)=P(X<-2.944)>0 for Gaussian X"),
    Case("ovl-normal-logistic-01", "support", S(Logistic(N("x"))), HasSupport(0, 1), "holds",
         "sigmoid maps R into (0,1)"),
    Case("ovl-scaled-normal-logistic", "support", S(Logistic(Scale(F(1, 2), N("x")))), HasSupport(F(1, 20), F(19, 20)), "fails",
         "X/2 still has full support on R"),
    Case("ovl-uniform-logistic-tight", "support", PropensityModel(U("x", -2, 2), Logistic(U("x", -2, 2))), HasSupport(F(1, 10), F(9, 10)), "holds",
         "sigmoid([-2,2]) = [0.119, 0.881] within [0.1, 0.9]"),
    Case("ovl-clip-logistic", "support", S(Logistic(Clip(N("x"), -3, 3))), HasSupport(F(1, 25), F(24, 25)), "holds",
         "sigmoid([-3,3]) = [0.0474, 0.9526] within [0.04, 0.96]"),
    Case("ovl-clip-logistic-loose", "support", S(Logistic(Clip(N("x"), -3, 3))), HasSupport(F(1, 50), F(49, 50)), "holds",
         "sigmoid([-3,3]) within [0.02, 0.98]"),
    Case("sup-tanh-cauchy", "support", S(Tanh(T("x", 1))), HasSupport(-1, 1), "holds", "tanh maps R into (-1,1)"),
    Case("sup-bernoulli", "support", S(Draw("b", Bernoulli(F(3, 10)))), HasSupport(0, 1), "holds", "Bernoulli takes values in {0,1}"),
    Case("sup-bernoulli-upper", "support", S(Draw("b", Bernoulli(F(3, 10)))), HasSupport(F(1, 2), 1), "fails", "P(B=0)=0.7>0"),
    Case("sup-trunc-exact", "support", S(TN("x")), HasSupport(-2, 2), "holds", "truncation interval"),
    Case("sup-trunc-narrow", "support", S(TN("x")), HasSupport(F(-19, 10), F(19, 10)), "fails", "positive density on (1.9,2]"),
    Case("sup-sum-uniform", "support", S(Add(U("a", 0, 1), U("b", 0, 1))), HasSupport(0, 2), "holds", "sum of [0,1] variables"),
    Case("sup-sum-uniform-narrow", "support", S(Add(U("a", 0, 1), U("b", 0, 1))), HasSupport(0, F(3, 2)), "fails", "P(A+B>1.5)=1/8"),
    Case("sup-square-uniform", "support", S(Mul(U("a"), U("a"))), HasSupport(0, 1), "holds", "a^2 in [0,1] for a in [-1,1]"),
    Case("sup-product-uniform", "support", S(Mul(U("a", -1, 2), U("b", 0, 3))), HasSupport(-3, 6), "holds", "corner products of [-1,2]x[0,3]"),
    Case("sup-product-uniform-narrow", "support", S(Mul(U("a", -1, 2), U("b", 0, 3))), HasSupport(-3, 5), "fails", "P(AB>5)>0"),
    Case("sup-sqrtscale", "support", S(SqrtScale(2, U("a"))), HasSupport(F(-3, 2), F(3, 2)), "holds", "sqrt(2)=1.414<1.5"),
    Case("sup-exp-uniform", "support", S(Exp(U("a"))), HasSupport(0, 3), "holds", "e^1=2.718<3"),
    Case("sup-exp-uniform-tight", "support", S(Exp(U("a"))), HasSupport(F(1, 3), F(14, 5)), "holds", "[e^-1,e]=[0.368,2.718] within [1/3,2.8]"),
    Case("sup-gamma", "support", S(Draw("g", Gamma(2))), HasSupport(0, 100), "fails", "Gamma has unbounded support"),
    Case("sup-clip-t", "support", S(Add(Clip(T("t", 3), -2, 3), U("u", 0, 1))), HasSupport(-2, 4), "holds", "clip in [-2,3] plus [0,1]"),
    # ------------------------------------------------------------------ moments
    Case("lp-t3-L2", "moments", S(T("t", 3)), InLp(2), "holds", "t_nu in L^p iff p<nu"),
    Case("lp-t3-L2.9", "moments", S(T("t", 3)), InLp(F(29, 10)), "holds", "2.9<3"),
    Case("lp-t3-L3", "moments", S(T("t", 3)), InLp(3), "fails", "p=nu"),
    Case("lp-t3-L4", "moments", S(T("t", 3)), InLp(4), "fails", "p>nu"),
    Case("lp-t5-scaled-L3", "moments", S(Scale(2, T("t", 3))), InLp(3), "fails", "non-zero scaling preserves L^p membership"),
    Case("lp-t3-zero-scale", "moments", S(Scale(0, T("t", 3))), InLp(4), "holds", "0*X = 0"),
    Case("lp-indep-product-t5", "moments", S(Mul(T("a", 5), T("b", 5))), InLp(4), "holds", "E|AB|^4 = E|A|^4 E|B|^4 < inf"),
    Case("lp-square-t5-L4", "moments", S(Mul(T("a", 5), T("a", 5))), InLp(4), "fails", "A^2 in L^4 iff A in L^8; 8>5"),
    Case("lp-square-t5-L2", "moments", S(Mul(T("a", 5), T("a", 5))), InLp(2), "holds", "A in L^4, 4<5"),
    Case("lp-square-t9-L4", "moments", S(Mul(T("a", 9), T("a", 9))), InLp(4), "holds", "A in L^8, 8<9"),
    Case("lp-square-t4-L2", "moments", S(Mul(T("a", 4), T("a", 4))), InLp(2), "fails", "A in L^4 needs 4<4"),
    Case("lp-cancel-t3", "moments", S(Add(T("a", 3), Scale(-1, T("a", 3)))), InLp(4), "holds", "A - A = 0"),
    Case("lp-indep-sum-t3", "moments", S(Add(T("a", 3), T("b", 3))), InLp(4), "fails", "independent sum keeps the t_3 tail"),
    Case("lp-gamma-L10", "moments", S(Draw("g", Gamma(F(1, 2)))), InLp(10), "holds", "Gamma has all moments"),
    Case("lp-bounded-times-normal", "moments", S(Mul(U("a"), N("z"))), InLp(4), "holds", "|AZ|<=|Z|"),
    Case("lp-lognormal", "moments", S(Exp(N("z"))), InLp(2), "holds", "E e^{2Z} = e^2"),
    Case("lp-exp-t", "moments", S(Exp(T("t", 5))), InLp(1), "fails", "E e^T = inf for Student-t"),
    Case("lp-clip-cauchy", "moments", S(Clip(T("t", 1), -1, 1)), InLp(4), "holds", "clipped to [-1,1]"),
    Case("lp-logistic-cauchy", "moments", S(Logistic(T("t", 1))), InLp(8), "holds", "in (0,1)"),
    Case("lp-hetero-t5", "moments", S(Mul(Exp(Scale(F(1, 2), Tanh(N("x")))), T("e", 5))), InLp(4), "holds",
         "bounded factor in [e^-1/2,e^1/2] times t_5"),
    Case("bd-normal", "moments", S(N("z")), Bounded(), "fails", "Gaussian is not essentially bounded"),
    Case("bd-t", "moments", S(T("t", 30)), Bounded(), "fails", "unbounded support"),
    Case("bd-gamma", "moments", S(Draw("g", Gamma(3))), Bounded(), "fails", "unbounded support"),
    Case("bd-uniform-times-normal", "moments", S(Mul(U("a"), N("z"))), Bounded(), "fails", "P(|AZ|>c)>0 for all c"),
    Case("bd-exp-tanh", "moments", S(Exp(Tanh(N("z")))), Bounded(), "holds", "in [e^-1, e]"),
    Case("bd-exp-normal", "moments", S(Exp(N("z"))), Bounded(), "fails", "lognormal unbounded"),
    Case("bd-cancel-normal", "moments", S(Add(N("z"), Scale(-1, N("z")))), Bounded(), "holds", "Z - Z = 0"),
    Case("bd-clip", "moments", S(Clip(N("z"), -1, 1)), Bounded(), "holds", "clip"),
    Case("bd-sum-bounded", "moments", S(Add(U("a"), Draw("b", Bernoulli(F(1, 2))))), Bounded(), "holds", "sum of bounded"),
    # ------------------------------------------------------------------ symmetry / independence
    Case("iid-exch", "structure", IID(100, N("z")), RowExchangeable(), "holds", "i.i.d. rows"),
    Case("iid-indep", "structure", IID(100, N("z")), ClusterIndep(40), "holds", "singleton clusters, 100>=40"),
    Case("iid-too-few", "structure", IID(30, N("z")), ClusterIndep(40), "fails", "only 30 clusters"),
    Case("coin-exch", "structure", ConstantBroadcast(10, 5, Bernoulli(F(1, 2))), RowExchangeable(), "holds", "all rows equal"),
    Case("coin-indep", "structure", ConstantBroadcast(10, 5, Bernoulli(F(1, 2))), ClusterIndep(2), "fails",
         "P(X11=1,X21=1)=1/2 != 1/4"),
    Case("coin-normal-indep", "structure", ConstantBroadcast(10, 5, Normal(0, 1)), ClusterIndep(2), "fails", "non-degenerate broadcast"),
    Case("coin-degenerate-indep", "structure", ConstantBroadcast(10, 5, Bernoulli(1)), ClusterIndep(2), "holds",
         "constant random variables are independent"),
    Case("coin-single-cluster", "structure", ConstantBroadcast(1, 5, Normal(0, 1)), ClusterIndep(1), "holds",
         "one cluster: mutual independence is vacuous"),
    Case("clustered-indep", "structure", Clustered(40, 10, "cluster", N("c"), N("r")), ClusterIndep(40), "holds",
         "disjoint coordinates per cluster"),
    Case("clustered-exch", "structure", Clustered(40, 10, "cluster", N("c"), N("r")), RowExchangeable(), "fails",
         "within-cluster rows correlated (ICC 1/2), across clusters not"),
    Case("clustered-m1-exch", "structure", Clustered(40, 1, "cluster", N("c"), N("r")), RowExchangeable(), "holds",
         "clusters of size one: i.i.d. rows"),
    Case("clustered-const-exch", "structure", Clustered(40, 10, "cluster", Const(0), N("r")), RowExchangeable(), "holds",
         "no cluster component: i.i.d. rows"),
    Case("clustered-conj", "structure", Clustered(40, 10, "cluster", N("c"), N("r")), Conj(ClusterIndep(40), RowExchangeable()), "fails",
         "second conjunct fails"),
    Case("iid-conj", "structure", IID(100, N("z")), Conj(ClusterIndep(40), RowExchangeable()), "holds", "both conjuncts"),
    Case("cl-lin-indep", "structure", _family_a(T5_STD), ClusterIndep(40), "holds", "cluster draws per cluster"),
    Case("cl-lin-too-few", "structure", _family_a(T5_STD, G=30), ClusterIndep(40), "fails", "30 clusters"),
    # ------------------------------------------------------------------ estimand
    Case("ols-linclust", "estimand", LinearClustered(40, 10, "cluster", 0, F(3, 2), N("x"), N("u"), N("e")),
         NamedTarget(OLS, F(3, 2)), "holds", "errors independent of x, zero mean"),
    Case("ols-linclust-wrong", "estimand", LinearClustered(40, 10, "cluster", 0, F(3, 2), N("x"), N("u"), N("e")),
         NamedTarget(OLS, 1), "fails", "slope is 3/2"),
    Case("ols-linclust-endog", "estimand", LinearClustered(40, 10, "cluster", 0, F(3, 2), N("x"), N("x"), N("e")),
         NamedTarget(OLS, F(3, 2)), "fails", "u = x: slope 5/2"),
    Case("ols-linclust-mean-u", "estimand", LinearClustered(40, 10, "cluster", 0, F(3, 2), N("x"), N("u", 1, 1), N("e")),
         NamedTarget(OLS, F(3, 2)), "holds", "a non-zero error mean only shifts the intercept"),
    Case("ols-linclust-within", "estimand", LinearClustered(40, 10, "within_cluster", 0, F(3, 2), N("x"), N("u"), N("e")),
         NamedTarget(OLS, F(3, 2)), "holds", "row-level x, errors still independent of x"),
    Case("ols-linclust-const-x", "estimand", LinearClustered(40, 10, "cluster", 0, F(3, 2), Const(1), N("u"), N("e")),
         NamedTarget(OLS, F(3, 2)), "fails", "Var(x)=0: slope undefined"),
    Case("ols-fam-a", "estimand", _family_a(T5_STD), A_CONTRACT, "holds",
         "random slope and multiplicative heteroskedasticity are mean-zero given x; t_5 noise in L^4"),
    Case("ols-fam-a-gamma", "estimand", _family_a(SqrtScale(F(1, 2), Add(Draw("e", Gamma(2)), Const(-2)))), A_CONTRACT, "holds",
         "centred Gamma noise"),
    Case("ols-fam-a-homosk", "estimand", _family_a(N("e"), het=False), A_CONTRACT, "holds", "Gaussian homoskedastic noise"),
    Case("ols-fam-a-endog", "estimand", _family_a(T5_STD, extra=N("w")), NamedTarget(OLS, F(3, 2)), "fails",
         "u contains w, part of x: slope 3/2 + sqrt(1/2)"),
    Case("ols-fam-a-symmetric", "estimand", _family_a(T5_STD, extra=Add(Mul(N("a"), N("a")), Const(-1))), NamedTarget(OLS, F(3, 2)), "holds",
         "Cov(x, a^2) = sqrt(1/2) E a^3 = 0 by symmetry, although a is shared with x"),
    Case("ols-fam-a-cubic", "estimand", _family_a(T5_STD, extra=Mul(N("w"), Mul(N("w"), N("w")))), NamedTarget(OLS, F(3, 2)), "fails",
         "Cov(x, w^3) = sqrt(1/2) E w^4 = 3 sqrt(1/2) != 0"),
    Case("ols-fam-a-indep-square", "estimand", _family_a(T5_STD, extra=Mul(N("z"), N("z"))), NamedTarget(OLS, F(3, 2)), "holds",
         "z^2 independent of x: covariance 0 (mean only shifts intercept)"),
    Case("lp-fam-a-t3", "estimand", _family_a(T("e", 3), het=False), DesignInLp(4), "fails", "u contains a t_3 term: not in L^4"),
    Case("lp-fam-a-t3-het", "estimand", _family_a(T("e", 3)), DesignInLp(4), "fails", "bounded multiplier times t_3: not in L^4"),
    Case("lp-fam-a-t5", "estimand", _family_a(T5_STD), DesignInLp(4), "holds", "all terms in L^4"),
    # ------------------------------------------------------------------ malformed
    Case("bad-sigma", "malformed", S(N("z", 0, -1)), InLp(2), "malformed", "sigma<0"),
    Case("bad-id-clash", "malformed", S(Add(N("z"), Draw("z", Uniform(0, 1)))), InLp(2), "malformed", "one id, two laws"),
    Case("bad-masked", "malformed", S(Scale(0, Draw("z", Uniform(1, 0)))), Bounded(), "malformed", "ill-formed subtree under scale 0"),
    Case("bad-clip", "malformed", S(Clip(N("z"), 1, -1)), Bounded(), "malformed", "a>b"),
    Case("bad-sizes", "malformed", ClusterLinear([], ["a"], 0, 1, N("a"), N("e")), ClusterIndep(1), "malformed", "no clusters"),
    # BEGIN t1sym
    # ------------------------------------------------------------------ Tier 1: symmetry about a centre
    Case("sym-laplace", "structure", S(_LAPLACE), Symmetric(0), "holds",
         "G1 - G2 with i.i.d. summands: swapping the draws maps X to -X; sqrt(1/2) scaling is odd"),
    Case("sym-laplace-shifted", "structure", S(_LAPLACE), Symmetric(F(1, 3)), "fails",
         "a law is symmetric about at most one centre; this one is symmetric about 0"),
    Case("sym-gamma-diff", "structure", S(SqrtScale(F(1, 2), Add(Draw("a", Gamma(1)), Scale(-1, Draw("b", Gamma(2)))))),
         Symmetric(0), "fails", "third cumulant of G(1) - G(2) is 2*1 - 2*2 = -2 != 0"),
    Case("sym-student-t", "structure", S(T("t", 3)), Symmetric(0), "holds", "t density is even"),
    Case("sym-student-t-shifted", "structure", S(T("t", 3)), Symmetric(1), "fails", "symmetric about 0 only"),
    Case("sym-normal-right", "structure", S(N("z", 1, 1)), Symmetric(1), "holds", "N(1,1) - 1 =_d 1 - N(1,1)"),
    Case("sym-normal-wrong", "structure", S(N("z", 1, 1)), Symmetric(0), "fails", "mean is 1; a symmetric law has centre = mean"),
    Case("sym-uniform", "structure", S(U("u", 0, 4)), Symmetric(2), "holds", "U[0,4] about its midpoint"),
    Case("sym-gamma", "structure", S(Draw("g", Gamma(2))), Symmetric(2), "fails", "Gamma(2) has skewness 2/sqrt(2) != 0"),
    Case("sym-bernoulli-half", "structure", S(Draw("b", Bernoulli(F(1, 2)))), Symmetric(F(1, 2)), "holds",
         "X and 1 - X have the same law"),
    Case("sym-bernoulli-third", "structure", S(Draw("b", Bernoulli(F(1, 3)))), Symmetric(F(1, 2)), "fails",
         "P(X=1)=1/3 but P(1-X=1)=2/3"),
    Case("sym-trunc-window", "structure", S(TN("x", -2, 2)), Symmetric(0), "holds", "even density on the symmetric window"),
    Case("sym-trunc-asym", "structure", S(TN("x", -1, 3)), Symmetric(0), "fails",
         "P(X > 2) > 0 while X >= -1 a.s., so X is not symmetric about 0"),
    Case("sym-scale", "structure", S(Scale(2, N("z", 1, 1))), Symmetric(2), "holds", "2 N(1,1) = N(2,4)"),
    Case("sym-indep-sum", "structure", S(Add(N("a", 1, 1), U("b", 0, 2))), Symmetric(2), "holds",
         "independent sum of laws symmetric about 1 and 1"),
    Case("sym-dependent-sum", "structure", S(Add(N("a"), N("a"))), Symmetric(0), "holds",
         "2Z with Z standard normal; same id so outside the independent-sum rule"),
    Case("sym-product-indep", "structure", S(Mul(N("a"), N("b"))), Symmetric(0), "holds",
         "sign flip of the first factor maps ab to -ab"),
    Case("sym-tanh-t", "structure", S(Tanh(T("t", 5))), Symmetric(0), "holds", "tanh is odd"),
    Case("sym-logistic-normal", "structure", S(Logistic(N("z"))), Symmetric(F(1, 2)), "holds",
         "sigmoid(-x) = 1 - sigmoid(x)"),
    Case("sym-clip-window", "structure", S(Clip(N("z"), -2, 2)), Symmetric(0), "holds", "odd clip about 0"),
    Case("sym-clip-asym", "structure", S(Clip(N("z"), -1, 2)), Symmetric(0), "fails",
         "P(clip = 2) = P(Z >= 2) > 0 while clip >= -1"),
    Case("sym-exp-normal", "structure", S(Exp(N("z"))), Symmetric(1), "fails", "lognormal is right-skewed"),
    Case("sym-iid-t", "structure", IID(50, T("t", 3)), Symmetric(0), "holds", "primary expression is the t draw"),
    # END t1sym
    # BEGIN t1pv
    # ------------------------------------------------------------------ Tier 1: Gaussian p-values
    Case("pv-independent", "structure", GaussianPValues(6, (0,) * 6, (1,) * 6, 0), NullsUniform(), "holds",
         "p = 1 - Phi(z), z ~ N(0,1) null: probability integral transform"),
    Case("pv-prds", "structure", GaussianPValues(6, (0, 0, 2, 0, 3, 0), (3, 3), F(1, 2)), NullsUniform(), "holds",
         "each marginal z_i ~ N(mu_i,1) (one-factor form), so null p_i ~ U[0,1] despite dependence"),
    Case("pv-negative-rho", "structure", GaussianPValues(6, (0, 0, 2, 0, 3, 0), (3, 3), F(-1, 4)), NullsUniform(), "holds",
         "1 + 2 rho = 1/2 >= 0 so the block is PSD; marginals are N(mu_i,1) (eigen form)"),
    Case("pv-negative-boundary", "structure", GaussianPValues(3, (0, 0, 0), (3,), F(-1, 2)), NullsUniform(), "holds",
         "1 + 2 rho = 0: singular but PSD; marginals still N(0,1)"),
    Case("pv-no-nulls", "structure", GaussianPValues(3, (1, 2, 3), (3,), F(1, 2)), NullsUniform(), "holds",
         "no mu_i = 0: the statement about null coordinates is vacuous"),
    Case("pv-not-pvalues", "structure", S(N("z")), NullsUniform(), "fails", "only gaussian_pvalues DGPs have null p-values"),
    Case("bad-pv-psd", "malformed", GaussianPValues(3, (0, 0, 0), (3,), F(-3, 5)), NullsUniform(), "malformed",
         "1 + 2 rho = -1/5 < 0: negative eigenvalue, not a covariance"),
    Case("bad-pv-rho", "malformed", GaussianPValues(3, (0, 0, 0), (3,), 1), NullsUniform(), "malformed", "rho = 1"),
    Case("bad-pv-length", "malformed", GaussianPValues(3, (0, 0), (3,), 0), NullsUniform(), "malformed", "len(mu) != m"),
    Case("bad-pv-blocks", "malformed", GaussianPValues(3, (0, 0, 0), (2, 2), 0), NullsUniform(), "malformed", "blocks do not sum to m"),
    # END t1pv
    # BEGIN t2prds
    # ------------------------------------------------------------------ Tier 2: PRDS of null p-values
    #   Semantics (DGPType.Model.DgpPrds): for every null i (mu_i = 0) and every increasing set D of
    #   p-value vectors, t -> P(p in D | p_i = t) has a nondecreasing version on [0, 1].
    #   Labels: for z = mu + (correlated Gaussian noise), P(p_j >= c | p_i = t) = P(z_j <= z_c | z_i = x(t))
    #   with x(t) decreasing in t; Gaussian regression gives z_j | z_i = x ~ N(mu_j + corr * x, 1 - corr^2).
    Case("prds-independent", "structure", GaussianPValues(6, (0,) * 6, (1,) * 6, 0), Prds(), "holds",
         "rho = 0: independent p-values; P(p in D | p_i = t) does not depend on t"),
    Case("prds-one-factor", "structure", GaussianPValues(6, (0, 0, 2, 0, 3, 0), (3, 3), F(1, 2)), Prds(), "holds",
         "one-factor form: z_j = mu_j + rho z_i + (independent of z_i) with rho >= 0, so the p-values of an increasing set rise with p_i"),
    Case("prds-strong-block", "structure", GaussianPValues(4, (0, 0, 1, 0), (4,), F(9, 10)), Prds(), "holds",
         "single block with rho = 9/10 >= 0: every z_j is a nondecreasing function of z_i plus independent noise"),
    Case("prds-no-nulls", "structure", GaussianPValues(3, (1, 2, 3), (3,), F(1, 2)), Prds(), "holds",
         "no mu_i = 0: the statement about null coordinates is vacuous"),
    Case("prds-negative-singletons", "structure", GaussianPValues(4, (0, 0, 1, 0), (1, 1, 1, 1), F(-1, 2)), Prds(), "holds",
         "rho < 0 but every block has size 1: the eigen form reduces to z_j = mu_j + e_j, i.e. independent p-values (outside the rho >= 0 rule)"),
    Case("prds-negative-no-nulls", "structure", GaussianPValues(3, (1, 2, 3), (3,), F(-1, 4)), Prds(), "holds",
         "rho < 0 but no mu_i = 0: the statement about null coordinates is vacuous"),
    Case("prds-negative-isolated-null", "structure", GaussianPValues(4, (0, 1, 1, 1), (1, 3), F(-1, 4)), Prds(), "holds",
         "rho < 0 but the only null is alone in its block: p_0 is independent of every other p-value, so P(p in D | p_0 = t) is constant in t (outside the rules)"),
    Case("prds-negative-pair", "structure", GaussianPValues(2, (0, 0), (2,), F(-1, 2)), Prds(), "fails",
         "corr(z_1, z_2) = -1/2: P(p_2 >= 1/2 | p_1 = t) = Phi(-rho x / sqrt(1 - rho^2)) with x = z_1 = Phi^{-1}(1 - t) is strictly decreasing in t for the increasing set {p_2 >= 1/2}"),
    Case("prds-negative-blocks", "structure", GaussianPValues(6, (0, 0, 2, 0, 3, 0), (3, 3), F(-1, 4)), Prds(), "fails",
         "null 0 shares a block with null 1 at corr -1/4: {p_1 >= 1/2} is increasing and P(p_1 >= 1/2 | p_0 = t) is strictly decreasing in t"),
    Case("prds-negative-alternative", "structure", GaussianPValues(3, (0, 1, F(1, 2)), (3,), F(-1, 2)), Prds(), "fails",
         "PRDS is dependence of every p_j on a null p_i: alternative j in the null's block with corr -1/2 gives P(p_j >= 1/2 | p_0 = t) strictly decreasing in t"),
    Case("prds-not-pvalues", "structure", S(N("z")), Prds(), "fails", "only gaussian_pvalues DGPs have a p-value vector"),
    Case("bad-prds-psd", "malformed", GaussianPValues(3, (0, 0, 0), (3,), F(-3, 5)), Prds(), "malformed",
         "1 + 2 rho = -1/5 < 0: negative eigenvalue, not a covariance"),
    # END t2prds
]


# BEGIN t1cat
# ---------------------------------------------------------------------------------------------
# Tier 1: categorical distribution, tabular bandit (overlap + IPW policy value).
#   Semantics (DGPType.Model): C ~ Categorical(q) on {0..C-1}; A | C=c ~ Categorical(mu[c]);
#   "policy_value" v  <=>  (exists eta>0 with mu[c][a] >= eta for all supported c)
#                          and E[pi(A|C)/mu(A|C) * m[C][A]] = v.
# ---------------------------------------------------------------------------------------------
from dgptype import Bandit, Categorical, Overlap  # noqa: E402

_PV = "policy_value"
_BQ = (F(1, 2), F(1, 2))
_BMU = ((F(1, 2), F(1, 2)), (F(1, 4), F(3, 4)))
_BPI = ((F(3, 4), F(1, 4)), (F(1, 2), F(1, 2)))
_BM = ((2, 4), (1, 3))
# Exact value: 1/2 (3/4*2 + 1/4*4) + 1/2 (1/2*1 + 1/2*3) = 1/2 * 5/2 + 1/2 * 2 = 9/4.
B22 = Bandit(1000, _BQ, _BMU, _BPI, _BM)
# Context 0 never plays action 1 under mu while pi plays it with probability 1/2.
B_ZERO = Bandit(1000, _BQ, ((F(1), F(0)), (F(1, 4), F(3, 4))), ((F(1, 2), F(1, 2)), (F(1, 2), F(1, 2))), _BM)
# Context 1 has probability 0, so its zero-propensity row is irrelevant: value = 3/4*2 + 1/4*4 = 5/2.
B_UNSUPP = Bandit(1000, (F(1), F(0)), ((F(1, 2), F(1, 2)), (F(0), F(1))),
                  ((F(3, 4), F(1, 4)), (F(1), F(0))), ((2, 4), (5, 7)))
CAT3 = Categorical((F(1, 4), F(1, 2), F(1, 4)))

CASES += [
    # ------------------------------------------------------------------ bandit: policy value
    Case("t1-bandit-pv-exact", "estimand", B22, NamedTarget(_PV, F(9, 4)), "holds",
         "overlap 1/4 and E[pi/mu m] = sum_c q_c sum_a mu pi/mu m = sum_c q_c sum_a pi m = 9/4"),
    Case("t1-bandit-pv-wrong", "estimand", B22, NamedTarget(_PV, 2), "fails",
         "the IPW expectation is 9/4, not 2"),
    Case("t1-bandit-pv-zero-prop", "estimand", B_ZERO, NamedTarget(_PV, F(5, 2)), "fails",
         "supported context 0 has mu(1|0)=0 < eta for every eta>0, so overlap fails; also E[ipw] = 3/2 != 5/2 = true value"),
    Case("t1-bandit-pv-unsupported-ctx", "estimand", B_UNSUPP, NamedTarget(_PV, F(5, 2)), "holds",
         "context 1 has q=0 so its zero propensity is irrelevant; overlap 1/2 on context 0; value 5/2"),
    Case("t1-bandit-pv-unsupported-wrong", "estimand", B_UNSUPP, NamedTarget(_PV, F(7, 2)), "fails",
         "value is 5/2 (context 1 carries no mass)"),
    # ------------------------------------------------------------------ bandit: overlap
    Case("t1-overlap-tight", "support", B22, Overlap(F(1, 4)), "holds", "min mu = 1/4 >= 1/4"),
    Case("t1-overlap-fails", "support", B22, Overlap(F(1, 3)), "fails", "mu(0|1) = 1/4 < 1/3 on a supported context"),
    Case("t1-overlap-zero-eta", "support", B22, Overlap(0), "fails", "overlap needs eta > 0"),
    Case("t1-overlap-zero-prop", "support", B_ZERO, Overlap(F(1, 100)), "fails", "mu(1|0) = 0 on a supported context"),
    Case("t1-overlap-unsupported-ctx", "support", B_UNSUPP, Overlap(F(1, 2)), "holds",
         "only supported contexts constrain overlap; context 0 has mu = 1/2"),
    Case("t1-overlap-unsupported-too-big", "support", B_UNSUPP, Overlap(F(3, 4)), "fails", "mu(0|0) = 1/2 < 3/4"),
    # ------------------------------------------------------------------ categorical
    Case("t1-cat-support", "support", S(Draw("k", CAT3)), HasSupport(0, 2), "holds", "values in {0,1,2}"),
    Case("t1-cat-support-top", "support", S(Draw("k", CAT3)), HasSupport(0, 1), "fails", "P(K=2) = 1/4 > 0"),
    Case("t1-cat-support-bottom", "support", S(Draw("k", CAT3)), HasSupport(1, 2), "fails", "P(K=0) = 1/4 > 0"),
    Case("t1-cat-zero-atom-top", "support", S(Draw("k", Categorical((F(1, 2), F(1, 2), F(0))))), HasSupport(0, 1), "holds",
         "atom 2 has probability 0: K in {0,1} a.s. (the checker's support interval is [0,K-1], so UNKNOWN is expected)"),
    Case("t1-cat-zero-atom-refute", "support", S(Draw("k", Categorical((F(1, 2), F(1, 2), F(0))))), HasSupport(1, 2), "fails",
         "P(K=0) = 1/2 > 0"),
    Case("t1-cat-sum-support", "support", S(Add(Draw("a", Categorical((F(1, 2), F(1, 2)))), Draw("b", Categorical((F(1, 2), F(1, 2)))))),
         HasSupport(0, 2), "holds", "sum of two {0,1} variables"),
    Case("t1-cat-bounded", "moments", S(Draw("k", CAT3)), Bounded(), "holds", "finitely many values"),
    Case("t1-cat-lp", "moments", S(Draw("k", CAT3)), InLp(8), "holds", "bounded, hence in every L^p"),
    Case("t1-cat-mean", "estimand", IID(10, Draw("k", CAT3)), NamedTarget("mean", 1), "holds",
         "E K = 0*1/4 + 1*1/2 + 2*1/4 = 1"),
    Case("t1-cat-mean-wrong", "estimand", IID(10, Draw("k", CAT3)), NamedTarget("mean", F(3, 2)), "fails", "E K = 1"),
    Case("t1-cat-exch", "structure", IID(10, Draw("k", CAT3)), RowExchangeable(), "holds", "i.i.d. rows"),
    # ------------------------------------------------------------------ malformed
    Case("t1-bad-cat-sum", "malformed", S(Draw("k", Categorical((F(1, 2), F(1, 4))))), Bounded(), "malformed", "probabilities sum to 3/4"),
    Case("t1-bad-cat-negative", "malformed", S(Draw("k", Categorical((F(3, 2), F(-1, 2))))), Bounded(), "malformed", "negative probability"),
    Case("t1-bad-cat-empty", "malformed", S(Draw("k", Categorical(()))), Bounded(), "malformed", "no categories"),
    Case("t1-bad-bandit-row", "malformed", Bandit(10, _BQ, ((F(1, 2), F(1, 4)), (F(1, 4), F(3, 4))), _BPI, _BM),
         Overlap(F(1, 8)), "malformed", "logging row 0 sums to 3/4"),
    Case("t1-bad-bandit-shape", "malformed", Bandit(10, _BQ, _BMU, _BPI, ((2, 4),)), NamedTarget(_PV, 1), "malformed",
         "reward table has one row for two contexts"),
]
# END t1cat

# BEGIN t1vec
# Tier 1 (t1vec): vector rows, Gaussian laws, equal law / equal scale. Labels are derived by hand; the
# comment on each case is its one-line mathematical justification. Cases the checker is expected to
# leave UNKNOWN (sound incompleteness) are marked "[incomplete]".
from dgptype import (  # noqa: E402
    Component,
    EqualLaw,
    EqualScale,
    Gaussian,
    IIDVec,
    JointlyGaussian,
    TwoSample,
)

_RHO_PAIR = [N("x"), Add(Scale(F(1, 2), N("x")), SqrtScale(F(3, 4), N("w")))]

CASES += [
    # -------------------------------------------------------------- vector rows (iid_vec)
    Case("vec-exch", "structure", IIDVec(100, _RHO_PAIR), RowExchangeable(), "holds",
         "rows are i.i.d. copies of the same vector"),
    Case("vec-indep", "structure", IIDVec(100, _RHO_PAIR), ClusterIndep(40), "holds",
         "100 independent singleton rows >= 40, components may be correlated inside a row"),
    Case("vec-indep-few", "structure", IIDVec(30, _RHO_PAIR), ClusterIndep(40), "fails",
         "only 30 rows [incomplete: checker does not refute small n for vector rows]"),
    Case("vec-comp-support", "support", IIDVec(50, [N("x"), U("u", -1, 1)]), Component(1, HasSupport(-1, 1)), "holds",
         "component 1 is Uniform(-1,1)"),
    Case("vec-comp-support-bad", "support", IIDVec(50, [N("x"), U("u", -1, 1)]), Component(0, HasSupport(-5, 5)), "fails",
         "component 0 is N(0,1): P(|Z|>5)>0"),
    Case("vec-comp-bounded", "moments", IIDVec(50, [N("x"), U("u", -1, 1)]), Component(0, Bounded()), "fails",
         "component 0 is Gaussian, unbounded"),
    Case("vec-comp-lp", "moments", IIDVec(50, [N("x"), T("t", 3)]), Component(1, InLp(2)), "holds",
         "t_3 has finite moments of order < 3"),
    # -------------------------------------------------------------- Gaussian / jointly Gaussian
    Case("gauss-affine", "structure", S(Add(N("a"), Scale(2, N("b", 1, 1)))), Gaussian(), "holds",
         "a + 2b with independent normals is N(2, 5)"),
    Case("gauss-const", "structure", S(Const(3)), Gaussian(), "holds",
         "degenerate Gaussian N(3, 0) (the semantics admits variance 0)"),
    Case("gauss-iid", "structure", IID(20, N("z", 1, 2)), Gaussian(), "holds", "row law N(1, 4)"),
    Case("gauss-clip", "structure", S(Clip(N("z"), -1, 1)), Gaussian(), "fails",
         "clip(Z,-1,1) is bounded and non-degenerate, but a non-degenerate Gaussian is unbounded [incomplete]"),
    Case("gauss-uniform", "structure", S(U("u", 0, 1)), Gaussian(), "fails", "Uniform(0,1) is bounded and non-degenerate"),
    Case("gauss-sum-uniform", "structure", S(Add(U("a"), U("b"))), Gaussian(), "fails",
         "triangular law on [-2,2]: bounded and non-degenerate"),
    Case("gauss-bernoulli", "structure", S(Draw("b", Bernoulli(F(1, 2)))), Gaussian(), "fails",
         "two-point law: bounded and non-degenerate"),
    Case("gauss-product", "structure", S(Mul(N("a"), N("b"))), Gaussian(), "fails",
         "ab has fourth moment 9 > 3 Var^2 = 3 [incomplete]"),
    Case("gauss-lognormal", "structure", S(Exp(N("z"))), Gaussian(), "fails",
         "e^Z > 0 a.s. but unbounded, so not Gaussian [incomplete]"),
    Case("jgauss-corr-pair", "structure", IIDVec(50, _RHO_PAIR), JointlyGaussian(), "holds",
         "(x, x/2 + sqrt(3)/2 w) is a linear image of an independent normal pair"),
    Case("jgauss-degenerate-pair", "structure", IIDVec(50, [N("x"), Scale(-2, N("x"))]), JointlyGaussian(), "holds",
         "rank-one linear image of one normal: every combination is Gaussian (possibly constant)"),
    Case("jgauss-with-uniform", "structure", IIDVec(50, [N("x"), U("u", -1, 1)]), JointlyGaussian(), "fails",
         "the combination (0, 1) is Uniform(-1,1), which is not Gaussian"),
    Case("jgauss-with-clip", "structure", IIDVec(50, [N("x"), Clip(N("y"), -1, 1)]), JointlyGaussian(), "fails",
         "component 1 is bounded and non-degenerate, so not Gaussian [incomplete]"),
    Case("jgauss-with-triangular", "structure", IIDVec(50, [N("x"), Scale(3, Add(U("a"), U("b")))]), JointlyGaussian(), "fails",
         "component 1 is a scaled triangular law: bounded and non-degenerate"),
    Case("jgauss-product", "structure", IIDVec(50, [N("x"), Mul(N("x"), N("y"))]), JointlyGaussian(), "fails",
         "x y has kurtosis 9, not Gaussian [incomplete]"),
    Case("jgauss-comp-gaussian", "structure", IIDVec(50, _RHO_PAIR), Component(1, Gaussian()), "holds",
         "marginal of a jointly Gaussian vector is N(0, 1/4 + 3/4)"),
    Case("jgauss-comp-uniform", "structure", IIDVec(50, [N("x"), U("u", -1, 1)]), Component(1, Gaussian()), "fails",
         "component 1 is Uniform(-1,1)"),
    # -------------------------------------------------------------- equal law / equal scale
    Case("eqlaw-renamed", "structure", TwoSample(50, 60, N("a"), N("b")), EqualLaw(), "holds",
         "N(0,1) arms with different draw IDs have the same law"),
    Case("eqlaw-renamed-sum", "structure", TwoSample(50, 60, Add(N("a"), U("c")), Add(N("b"), U("d"))), EqualLaw(), "holds",
         "renaming a->b, c->d maps one expression onto the other"),
    Case("eqlaw-mean-shift", "structure", TwoSample(50, 60, N("a"), N("b", 1, 1)), EqualLaw(), "fails",
         "means 0 and 1 differ"),
    Case("eqlaw-welch", "structure", TwoSample(50, 60, N("a", 0, 1), N("b", 0, 2)), EqualLaw(), "fails",
         "variances 1 and 4 differ (Welch setting)"),
    Case("eqlaw-sum-vs-scaled", "structure", TwoSample(50, 60, Add(N("a"), N("b")), SqrtScale(2, N("c"))), EqualLaw(), "holds",
         "a + b ~ N(0, 2) ~ sqrt(2) c [incomplete: no renaming relates them]"),
    Case("eqlaw-uniform-normal", "structure", TwoSample(50, 60, U("a", -3, 3), N("b")), EqualLaw(), "fails",
         "Uniform(-3,3) is bounded, N(0,1) is not [incomplete]"),
    Case("eqscale-mean-shift", "structure", TwoSample(50, 60, N("a", 0, 2), N("b", 3, 2)), EqualScale(), "holds",
         "both arms have variance 4"),
    Case("eqscale-sum", "structure", TwoSample(50, 60, Add(N("a"), N("b")), SqrtScale(2, N("c"))), EqualScale(), "holds",
         "Var(a + b) = 2 = Var(sqrt(2) c)"),
    Case("eqscale-welch", "structure", TwoSample(50, 60, N("a", 0, 1), N("b", 0, 2)), EqualScale(), "fails",
         "variances 1 and 4"),
    Case("eqscale-uniform", "structure", TwoSample(50, 60, U("a", -3, 3), SqrtScale(3, N("c"))), EqualScale(), "holds",
         "Var Uniform(-3,3) = 3 = Var(sqrt(3) c) [incomplete]"),
    Case("twosample-exch-renamed", "structure", TwoSample(50, 60, N("a"), N("b")), RowExchangeable(), "holds",
         "arms have equal law and all 110 observations are independent"),
    Case("twosample-exch-shift", "structure", TwoSample(50, 60, N("a"), N("b", 1, 1)), RowExchangeable(), "fails",
         "swapping an arm-1 and an arm-2 row changes the law [incomplete]"),
    Case("twosample-indep-general", "structure", TwoSample(50, 60, N("a"), U("b", 0, 1)), ClusterIndep(100), "holds",
         "110 independent rows >= 100; the arms need not share a law"),
    Case("twosample-indep-few", "structure", TwoSample(50, 60, N("a"), U("b", 0, 1)), ClusterIndep(120), "fails",
         "only 110 rows [incomplete]"),
    # -------------------------------------------------------------- malformed
    Case("bad-vec-empty", "malformed", IIDVec(5, []), RowExchangeable(), "malformed", "a vector row needs a component"),
    Case("bad-vec-clash", "malformed", IIDVec(5, [N("x"), U("x", 0, 1)]), JointlyGaussian(), "malformed",
         "id x declared with two laws in one row"),
]
# END t1vec

# BEGIN t2reg
# Tier 2 (t2reg): vector linear regression and the population estimands ols_coef / median_coef /
# huber_coef. Labels are derived by hand from the semantics (never from the checker):
#   ols_coef    holds iff x~=(1,x_1..x_K) and y are in L^2, the normal equations have a unique solution b,
#               and b_j = v;  with E[x~ u] = 0 the solution is b = (beta0 + E u, beta_1..beta_K).
#   median_coef holds iff x~ in L^1 and the sign-score equations have a unique solution with b_j = v;
#               for u independent of x and symmetric about c (positive density at c), b = (beta0 + c, beta).
#   huber_coef  same with psi_k; for u symmetric about c it has the same solution as the median.
#   j > K never holds; collinear designs (x~ affinely dependent) have no unique solution.
# [incomplete] marks a case where the checker is expected to answer UNKNOWN (sound incompleteness);
# T2REG_EXPECTED records the checker verdict expected for every case from its rules (rq1_rq2.py reports
# any difference); it is never used to derive a label.
from dgptype import HuberCoef, LinearVec, NamedCoef  # noqa: E402

T2REG_EXPECTED: dict[str, str] = {}
_CV, _UK, _RF, _IV = "CERTIFIED", "UNKNOWN", "REFUTED", "INVALID_INPUT"


def _t2(id_: str, cat: str, dgp: Any, contract: Any, label: str, why: str, exp: str) -> None:
    CASES.append(Case(id_, cat, dgp, contract, label, why))
    T2REG_EXPECTED[id_] = exp


def _lv(xs: Any, b0: Any, b: Any, u: Any, n: int = 200) -> LinearVec:
    return LinearVec(n, xs, b0, b, u)


def _ols(j: int, v: Any) -> NamedCoef:
    return NamedCoef("ols_coef", j, v)


def _med(j: int, v: Any) -> NamedCoef:
    return NamedCoef("median_coef", j, v)


def _hub(j: int, v: Any, k: Any = 1) -> HuberCoef:
    return HuberCoef(k, j, v)


_X, _E = N("x"), N("e")
_LAP = Add(Draw("la", Gamma(1)), Scale(-1, Draw("lb", Gamma(1))))  # Laplace(0,1): difference of two Exp(1)
_HET = Add(Const(1), Tanh(_X))  # 1 + tanh(x) in (0, 2): bounded positive scale
_Z1 = N("z1")
_Z2 = N("z2")
_CORR = [_Z1, Add(Scale(F(1, 2), _Z1), _Z2)]  # x2 = z1/2 + z2 is correlated with x1 = z1 (rho = 1/sqrt(5))

# ---------------------------------------------------------------- ols_coef: holds / fails by value
_t2("reg-ols-slope", "estimand", _lv([_X], 1, [2], _E), _ols(1, 2), "holds",
    "u = e is independent zero-mean N(0,1) noise, so E[x~ u] = 0 and b = (1, 2)", _CV)
_t2("reg-ols-intercept", "estimand", _lv([_X], 1, [2], _E), _ols(0, 1), "holds",
    "b_0 = beta0 + E u = 1", _CV)
_t2("reg-ols-slope-wrong", "estimand", _lv([_X], 1, [2], _E), _ols(1, 3), "fails",
    "the unique OLS slope is 2, not 3", _RF)
_t2("reg-ols-intercept-wrong", "estimand", _lv([_X], 1, [2], _E), _ols(0, 0), "fails",
    "the unique OLS intercept is 1, not 0", _RF)
_t2("reg-ols-intercept-noise-mean", "estimand", _lv([_X], 1, [2], N("e", 3, 1)), _ols(0, 4), "holds",
    "E u = 3 and u independent of x, so the intercept is beta0 + E u = 4 and the slope stays 2", _CV)
_t2("reg-ols-intercept-noise-mean-wrong", "estimand", _lv([_X], 1, [2], N("e", 3, 1)), _ols(0, 1), "fails",
    "the intercept absorbs E u = 3: it is 4, not beta0 = 1", _RF)
_t2("reg-ols-intercept-gamma-mean", "estimand",
    _lv([_X], 0, [1], Add(Draw("g", Gamma(2)), Const(-1))), _ols(0, 1), "holds",
    "u = Gamma(2) - 1 has mean 2 - 1 = 1 and is independent of x: intercept = 0 + 1", _CV)
_t2("reg-ols-intercept-gamma-mean-wrong", "estimand",
    _lv([_X], 0, [1], Add(Draw("g", Gamma(2)), Const(-1))), _ols(0, 0), "fails",
    "u has mean 1, so the intercept is 1, not 0", _RF)
_t2("reg-ols-slope-gamma-asym", "estimand",
    _lv([_X], 1, [2], Add(Draw("g", Gamma(2)), Const(-2))), _ols(1, 2), "holds",
    "skewed zero-mean L^2 noise independent of x: OLS does not need symmetry", _CV)
# heteroskedastic noise u = h(x) eps: Cov(x, u) = E[x h(x)] E[eps] = 0 and E u = 0
_t2("reg-ols-het-slope", "estimand", _lv([_X], 1, [2], Mul(_HET, _E)), _ols(1, 2), "holds",
    "u = (1+tanh x) eps: E[u|x] = 0, so E[x~ u] = 0 and the slope is 2 despite heteroskedasticity", _CV)
_t2("reg-ols-het-intercept", "estimand", _lv([_X], 1, [2], Mul(_HET, _E)), _ols(0, 1), "holds",
    "E u = E[h(x)] E[eps] = 0, so the intercept is beta0 = 1", _CV)
_t2("reg-ols-het-wrong", "estimand", _lv([_X], 1, [2], Mul(_HET, _E)), _ols(1, F(3, 2)), "fails",
    "the slope is 2, not 3/2", _RF)
_t2("reg-ols-het-quadratic-slope", "estimand",
    _lv([_X], 1, [2], Mul(Add(Const(1), Mul(_X, _X)), _E)), _ols(1, 2), "holds",
    "u = (1+x^2) eps is in L^2 (E(1+x^2)^2 = 6) and E[u|x] = 0", _CV)
_t2("reg-ols-two-corr-1", "estimand", _lv(_CORR, 0, [1, -2], _E), _ols(1, 1), "holds",
    "x1, x2 correlated but (1, z1, z1/2+z2) affinely independent and u independent: b = (0, 1, -2)", _CV)
_t2("reg-ols-two-corr-2", "estimand", _lv(_CORR, 0, [1, -2], _E), _ols(2, -2), "holds",
    "b_2 = beta_2 = -2 (the normal equations have the unique solution beta)", _CV)
_t2("reg-ols-two-corr-wrong", "estimand", _lv(_CORR, 0, [1, -2], _E), _ols(2, 2), "fails",
    "b_2 = -2, not 2", _RF)
_t2("reg-ols-uniform-regs", "estimand", _lv([U("a"), U("b", 0, 1)], F(1, 2), [3, -1], Scale(F(1, 2), _E)), _ols(2, -1),
    "holds", "independent bounded regressors, independent noise: b_2 = -1", _CV)
_t2("reg-ols-three-regs", "estimand", _lv([_Z1, Add(_Z1, _Z2), U("w")], 0, [1, 1, 1], _E), _ols(3, 1), "holds",
    "rows (1,0,0),(1,1,0) on (z1,z2) plus an independent uniform: affinely independent, b = beta", _CV)
# no unique solution: collinear designs
_t2("reg-ols-ident-regs", "estimand", _lv([_X, _X], 0, [1, 1], _E), _ols(1, 1), "fails",
    "x1 = x2: the normal equations are singular (only b_1 + b_2 = 2 is pinned), no unique solution", _RF)
_t2("reg-ols-double-regs", "estimand", _lv([_X, Scale(2, _X)], 0, [1, 1], _E), _ols(1, 1), "fails",
    "x2 = 2 x1: singular design, no unique solution [incomplete]", _UK)
_t2("reg-ols-const-regressor", "estimand", _lv([_X, Const(3)], 0, [1, 1], _E), _ols(1, 1), "fails",
    "x2 = 3 is collinear with the intercept column: no unique solution", _RF)
_t2("reg-ols-shifted-regs", "estimand", _lv([_X, Add(_X, Const(1))], 0, [1, 1], _E), _ols(2, 1), "fails",
    "x2 = x1 + 1 is an affine function of (1, x1): no unique solution [incomplete]", _UK)
_t2("reg-ols-exp-const-regressor", "estimand", _lv([Exp(Const(1))], 0, [1], _E), _ols(1, 1), "fails",
    "x = exp(1) is the constant e: collinear with the intercept, no unique solution [incomplete]", _UK)
_t2("reg-ols-j-gt-K", "estimand", _lv([_X], 1, [2], _E), _ols(2, 0), "fails",
    "there is no coefficient 2 when K = 1", _RF)
_t2("reg-ols-j-gt-K2", "estimand", _lv(_CORR, 0, [1, -2], _E), _ols(3, 0), "fails",
    "there is no coefficient 3 when K = 2", _RF)
# valid or false but outside the checker's rules
_t2("reg-ols-err-correlated-wrong", "estimand", _lv([_X], 1, [1], Add(_X, _E)), _ols(1, 1), "fails",
    "u = x + e: y = 1 + 2x + e, so the OLS slope is 2, not beta = 1 [incomplete]", _UK)
_t2("reg-ols-err-correlated-true", "estimand", _lv([_X], 1, [1], Add(_X, _E)), _ols(1, 2), "holds",
    "u = x + e: y = 1 + 2x + e, so the OLS slope is 2 [incomplete]", _UK)
_t2("reg-ols-quadratic-regs", "estimand", _lv([_X, Mul(_X, _X)], 1, [1, 2], _E), _ols(2, 2), "holds",
    "1, x, x^2 are affinely independent (x^2 is not affine in x), u independent: b = beta [incomplete]", _UK)
_t2("reg-ols-uncorrelated-dependent-error", "estimand",
    _lv([_X], 1, [2], Add(Mul(_X, _X), Const(-1))), _ols(1, 2), "holds",
    "u = x^2 - 1 has E u = 0 and E[x u] = E x^3 - E x = 0 by symmetry: b = (1, 2) [incomplete]", _UK)
_t2("reg-ols-heavy-error", "moments", _lv([_X], 1, [2], T("e", 1)), _ols(1, 2), "fails",
    "Cauchy noise: y is not in L^2, so the OLS estimand does not exist [incomplete]", _UK)
_t2("reg-ols-heavy-regressor", "moments", _lv([T("x", 2)], 1, [2], _E), _ols(1, 2), "fails",
    "t_2 regressor has infinite variance, so x is not in L^2 [incomplete]", _UK)

# ---------------------------------------------------------------- median_coef
_t2("reg-med-slope", "estimand", _lv([_X], 1, [2], _E), _med(1, 2), "holds",
    "u symmetric about 0 and independent of x: sign(y - x~'b) has mean zero given x at b = (1, 2)", _CV)
_t2("reg-med-intercept", "estimand", _lv([_X], 1, [2], _E), _med(0, 1), "holds", "b_0 = beta0 + 0 = 1", _CV)
_t2("reg-med-intercept-wrong", "estimand", _lv([_X], 1, [2], _E), _med(0, 2), "fails", "b_0 = 1, not 2", _RF)
_t2("reg-med-slope-wrong", "estimand", _lv([_X], 1, [2], _E), _med(1, 3), "fails", "b_1 = 2, not 3", _RF)
_t2("reg-med-laplace", "estimand", _lv([_X], 1, [2], _LAP), _med(1, 2), "holds",
    "Laplace noise (Exp - Exp') is symmetric about 0 with density 1/2 at 0: b = (1, 2)", _CV)
_t2("reg-med-cauchy", "estimand", _lv([_X], 1, [2], T("e", 1)), _med(1, 2), "holds",
    "Cauchy noise is symmetric about 0 with positive density; the median estimand needs no moment of u", _CV)
_t2("reg-med-cauchy-intercept", "estimand", _lv([_X], 1, [2], T("e", 1)), _med(0, 1), "holds",
    "centre 0: b_0 = beta0 = 1", _CV)
_t2("reg-med-shifted-centre", "estimand", _lv([_X], 1, [2], N("e", 3, 1)), _med(0, 4), "holds",
    "u ~ N(3, 1) is symmetric about c = 3, so b_0 = beta0 + c = 4", _CV)
_t2("reg-med-shifted-centre-wrong", "estimand", _lv([_X], 1, [2], N("e", 3, 1)), _med(0, 1), "fails",
    "the intercept absorbs the centre 3: it is 4, not 1", _RF)
_t2("reg-med-uniform-centre", "estimand", _lv([_X], 1, [2], U("e", 0, 2)), _med(0, 2), "holds",
    "Uniform(0,2) is symmetric about c = 1 with positive density there: b_0 = 1 + 1 = 2", _CV)
_t2("reg-med-two-corr", "estimand", _lv(_CORR, 0, [1, -2], T("e", 3)), _med(2, -2), "holds",
    "correlated normal regressors (affinely independent), t_3 noise symmetric about 0: b = beta", _CV)
_t2("reg-med-two-corr-wrong", "estimand", _lv(_CORR, 0, [1, -2], T("e", 3)), _med(1, 2), "fails",
    "b_1 = 1, not 2", _RF)
_t2("reg-med-heavy-regressor", "estimand", _lv([T("x", F(3, 2))], 1, [2], _E), _med(1, 2), "holds",
    "t_{3/2} regressor is in L^1 (not L^2), which is all the median estimand needs; noise independent symmetric", _CV)
_t2("reg-med-nonl1-regressor", "moments", _lv([T("x", 1)], 1, [2], _E), _med(1, 2), "fails",
    "Cauchy regressor is not in L^1, so E[x~ sign(.)] is not defined [incomplete]", _UK)
_t2("reg-med-het", "estimand", _lv([_X], 1, [2], Mul(_HET, _E)), _med(1, 2), "holds",
    "med(y|x) = 1 + 2x since h(x) eps is symmetric about 0 given x [incomplete: u shares draws with x]", _UK)
_t2("reg-med-het-wrong", "estimand", _lv([_X], 1, [2], Mul(_HET, _E)), _med(1, 3), "fails",
    "med(y|x) = 1 + 2x, so the slope is 2 [incomplete: u shares draws with x]", _UK)
_t2("reg-med-asym-slope", "estimand", _lv([_X], 1, [2], Draw("g", Gamma(2))), _med(1, 2), "holds",
    "u independent of x: med(y|x) = 1 + med(u) + 2x, so the slope is 2 even for skewed u [incomplete]", _UK)
_t2("reg-med-asym-intercept-mean", "estimand", _lv([_X], 1, [2], Draw("g", Gamma(2))), _med(0, 3), "fails",
    "b_0 = 1 + med Gamma(2) = 1 + 1.678 (root of 1 - e^-m (1+m) = 1/2), not 1 + mean = 3 [incomplete]", _UK)
_t2("reg-med-asym-intercept-beta0", "estimand", _lv([_X], 1, [2], Draw("g", Gamma(2))), _med(0, 1), "fails",
    "b_0 = 1 + med Gamma(2) > 1 since Gamma(2) > 0 a.s. [incomplete]", _UK)
_t2("reg-med-err-correlated-wrong", "estimand", _lv([_X], 1, [1], Add(_X, _E)), _med(1, 1), "fails",
    "u = x + e: med(y|x) = 1 + 2x, so the slope is 2 [incomplete]", _UK)
_t2("reg-med-err-correlated-true", "estimand", _lv([_X], 1, [1], Add(_X, _E)), _med(1, 2), "holds",
    "u = x + e: med(y|x) = 1 + 2x, so the slope is 2 [incomplete]", _UK)
_t2("reg-med-ident-regs", "estimand", _lv([_X, _X], 0, [1, 1], _E), _med(1, 1), "fails",
    "x1 = x2: the sign-score equations only pin b_1 + b_2, no unique solution", _RF)
_t2("reg-med-const-regressor", "estimand", _lv([_X, Const(3)], 0, [1, 1], _E), _med(1, 1), "fails",
    "x2 = 3 is collinear with the intercept: no unique solution", _RF)
_t2("reg-med-j-gt-K", "estimand", _lv([_X], 1, [2], _E), _med(2, 0), "fails", "there is no coefficient 2 when K = 1", _RF)

# ---------------------------------------------------------------- huber_coef
_t2("reg-hub-slope", "estimand", _lv([_X], 1, [2], _E), _hub(1, 2), "holds",
    "psi_1(u) has mean 0 given x for symmetric u, so b = (1, 2)", _CV)
_t2("reg-hub-intercept", "estimand", _lv([_X], 1, [2], _E), _hub(0, 1), "holds", "b_0 = beta0 + 0 = 1", _CV)
_t2("reg-hub-slope-wrong", "estimand", _lv([_X], 1, [2], _E), _hub(1, 1), "fails", "b_1 = 2, not 1", _RF)
_t2("reg-hub-laplace", "estimand", _lv([_X], 1, [2], _LAP), _hub(1, 2, F(3, 2)), "holds",
    "Laplace noise is symmetric about 0 with positive mass near 0 (k = 3/2): b = (1, 2)", _CV)
_t2("reg-hub-cauchy", "estimand", _lv([_X], 1, [2], T("e", 1)), _hub(1, 2), "holds",
    "psi_k is bounded, so no moment of the symmetric Cauchy noise is needed", _CV)
_t2("reg-hub-shifted-centre", "estimand", _lv([_X], 1, [2], N("e", 3, 1)), _hub(0, 4), "holds",
    "u symmetric about 3: psi_1(u - 3) has mean 0, so b_0 = 1 + 3 = 4", _CV)
_t2("reg-hub-shifted-centre-wrong", "estimand", _lv([_X], 1, [2], N("e", 3, 1)), _hub(0, 3), "fails",
    "b_0 = 4, not 3", _RF)
_t2("reg-hub-uniform", "estimand", _lv([_X], 0, [1], U("e")), _hub(0, 0, F(1, 2)), "holds",
    "Uniform(-1,1) symmetric about 0; with k = 1/2, E psi(u) = 0 only at the centre: b_0 = 0", _CV)
_t2("reg-hub-two-corr", "estimand", _lv(_CORR, 0, [1, -2], T("e", 3)), _hub(2, -2, F(1, 2)), "holds",
    "affinely independent correlated regressors, symmetric t_3 noise: b = beta", _CV)
_t2("reg-hub-two-corr-wrong", "estimand", _lv(_CORR, 0, [1, -2], T("e", 3)), _hub(2, -1), "fails",
    "b_2 = -2, not -1", _RF)
_t2("reg-hub-het", "estimand", _lv([_X], 1, [2], Mul(_HET, _E)), _hub(1, 2), "holds",
    "psi_k(h(x) eps) is odd in eps given x, so its conditional mean is 0 at b = (1, 2) [incomplete]", _UK)
_t2("reg-hub-asym-slope", "estimand", _lv([_X], 1, [2], Draw("g", Gamma(2))), _hub(1, 2), "holds",
    "u independent of x: E[x psi(u - t + 2(x - x'))] solved at b_1 = 2 for any law of u [incomplete]", _UK)
_t2("reg-hub-asym-intercept", "estimand", _lv([_X], 1, [2], Draw("g", Gamma(2))), _hub(0, 1), "fails",
    "at b_0 = 1 the residual is u > 0 a.s., so E psi_1(u) > 0 and the score is not 0 [incomplete]", _UK)
_t2("reg-hub-err-correlated", "estimand", _lv([_X], 1, [1], Add(_X, _E)), _hub(1, 2), "holds",
    "u = x + e: y = 1 + 2x + e with e symmetric independent, so b_1 = 2 [incomplete]", _UK)
_t2("reg-hub-ident-regs", "estimand", _lv([_X, _X], 0, [1, 1], _E), _hub(2, 1), "fails",
    "x1 = x2: the Huber score equations are singular, no unique solution", _RF)
_t2("reg-hub-j-gt-K", "estimand", _lv([_X], 1, [2], _E), _hub(5, 0), "fails", "there is no coefficient 5 when K = 1", _RF)

# ---------------------------------------------------------------- structure on vector regression rows
_t2("reg-exch", "structure", _lv([_X], 1, [2], _E, 100), RowExchangeable(), "holds", "rows are i.i.d. copies", _CV)
_t2("reg-indep", "structure", _lv([_X], 1, [2], Mul(_HET, _E), 100), ClusterIndep(40), "holds",
    "100 independent singleton rows >= 40 (u may depend on x within a row)", _CV)
_t2("reg-indep-few", "structure", _lv([_X], 1, [2], _E, 30), ClusterIndep(40), "fails",
    "only 30 independent rows [incomplete: not refuted for vector rows]", _UK)

# ---------------------------------------------------------------- non-degeneracy of Exp/Tanh/Logistic of a draw
_t2("reg-exp-slope", "estimand", ClusterLinear([1] * 100, [], 0, 1, Exp(N("x")), N("e")), NamedTarget(OLS, 1), "holds",
    "x = e^Z is non-degenerate (so the OLS slope is defined) and u independent zero-mean: slope = beta1 = 1", _CV)
_t2("reg-exp-slope-wrong", "estimand", ClusterLinear([1] * 100, [], 0, 1, Exp(N("x")), N("e")),
    NamedTarget(OLS, 2), "fails", "the slope is beta1 = 1, not 2 [incomplete: the checker leaves this wrong ClusterLinear slope claim UNKNOWN]", _UK)
_t2("reg-tanh-slope", "estimand", ClusterLinear([1] * 100, [], 0, 1, Tanh(N("x")), N("e")), NamedTarget(OLS, 1), "holds",
    "tanh(Z) is non-degenerate and bounded; u independent zero-mean", _CV)
_t2("reg-logistic-slope", "estimand", ClusterLinear([1] * 100, [], 0, 1, Logistic(N("x")), N("e")),
    NamedTarget(OLS, 1), "holds", "sigmoid(Z) is non-degenerate and bounded; u independent zero-mean", _CV)

# ---------------------------------------------------------------- malformed
_t2("reg-bad-n", "malformed", _lv([_X], 1, [2], _E, 0), _ols(1, 2), "malformed", "n = 0", _IV)
_t2("reg-bad-no-regressors", "malformed", _lv([], 1, [], _E), _ols(0, 1), "malformed", "K = 0 regressors", _IV)
_t2("reg-bad-beta-length", "malformed", _lv([_X], 1, [2, 3], _E), _ols(1, 2), "malformed", "len(beta) = 2 != K = 1", _IV)
_t2("reg-bad-expr", "malformed", _lv([_X], 1, [2], Draw("e", Normal(0, 0))), _med(1, 2), "malformed",
    "Normal with sigma = 0 is ill-formed", _IV)
_t2("reg-bad-regressor-expr", "malformed", _lv([Draw("x", Gamma(0))], 1, [2], _E), _hub(1, 2), "malformed",
    "Gamma with shape 0 is ill-formed", _IV)
_t2("reg-bad-id-clash", "malformed", _lv([_X], 1, [2], U("x", 0, 1)), _ols(1, 2), "malformed",
    "id x declared with two laws in one row", _IV)
_t2("reg-bad-huber-k0", "malformed", _lv([_X], 1, [2], _E), _hub(1, 2, 0), "malformed", "Huber threshold k = 0", _IV)
_t2("reg-bad-huber-kneg", "malformed", _lv([_X], 1, [2], _E), _hub(1, 2, -1), "malformed", "Huber threshold k = -1", _IV)
# END t2reg
# BEGIN t2glm
# Tier 2 (t2glm): population GLM coefficients (binomial-logit, Poisson-log, NB2-log). The contract
# NamedCoef("glm_coef", j, v) says: all score integrands x~ w(eta_b) (y - mu(eta_b)) are integrable under
# the row law, the population score equation has a unique root b*, and b*_j = v (j = 0 intercept). For a
# correctly specified GLM, b* is the data-generating beta (the score at beta is E[x~ w (E[y|x] - mu)] = 0)
# and uniqueness follows from strict monotonicity of mu plus affine independence of (1, x_1, ..., x_K).
# Labels are derived by hand; "[incomplete]" marks a valid label the checker leaves UNKNOWN (soundly).
from dgptype import GlmFamily, GlmVec, NamedCoef  # noqa: E402, F811  (each tier section imports what it uses)

_BL = GlmFamily("binomial_logit")
_PL = GlmFamily("poisson_log")
_NB = GlmFamily("nb2_log", 2)
_GC = "glm_coef"
_Z = Draw("z", Bernoulli(F(1, 2)))

CASES += [
    # -------------------------------------------------------------- binomial / logit
    Case("glm-bin-slope", "estimand", GlmVec(500, _BL, [U("x", -1, 1)], F(1, 2), [-1]), NamedCoef(_GC, 1, -1), "holds",
         "y|x ~ Bernoulli(sigmoid(1/2 - x)) is the true conditional mean, so the logit score vanishes at (1/2, -1); "
         "x is bounded and non-degenerate so (1, x) are affinely independent and the root is unique"),
    Case("glm-bin-intercept", "estimand", GlmVec(500, _BL, [U("x", -1, 1)], F(1, 2), [-1]), NamedCoef(_GC, 0, F(1, 2)), "holds",
         "same unique root (1/2, -1); component 0 is the intercept 1/2"),
    Case("glm-bin-wrong", "estimand", GlmVec(500, _BL, [U("x", -1, 1)], F(1, 2), [-1]), NamedCoef(_GC, 1, 1), "fails",
         "the unique root has slope -1, not +1"),
    Case("glm-bin-two-regressors", "estimand",
         GlmVec(500, _BL, [U("x", -1, 1), _Z], 0, [1, F(-1, 2)]), NamedCoef(_GC, 2, F(-1, 2)), "holds",
         "independent bounded uniform and Bernoulli regressors are affinely independent; the root is (0, 1, -1/2)"),
    Case("glm-bin-two-wrong", "estimand",
         GlmVec(500, _BL, [U("x", -1, 1), _Z], 0, [1, F(-1, 2)]), NamedCoef(_GC, 1, F(1, 2)), "fails",
         "the unique root has coefficient 1 on x, not 1/2"),
    # -------------------------------------------------------------- Poisson / log
    Case("glm-pois-slope", "estimand",
         GlmVec(500, _PL, [U("x", 0, 1), _Z], F(1, 2), [F(1, 2), F(-1, 2)]), NamedCoef(_GC, 1, F(1, 2)), "holds",
         "E[y|x] = exp(eta) so the Poisson score vanishes at beta; bounded independent non-degenerate regressors give a unique root"),
    Case("glm-pois-intercept", "estimand",
         GlmVec(500, _PL, [U("x", 0, 1), _Z], F(1, 2), [F(1, 2), F(-1, 2)]), NamedCoef(_GC, 0, F(1, 2)), "holds",
         "intercept component of the unique root (1/2, 1/2, -1/2)"),
    Case("glm-pois-wrong", "estimand",
         GlmVec(500, _PL, [U("x", 0, 1), _Z], F(1, 2), [F(1, 2), F(-1, 2)]), NamedCoef(_GC, 2, F(1, 2)), "fails",
         "the unique root has coefficient -1/2 on z"),
    # -------------------------------------------------------------- NB2 / log (known dispersion theta = 2)
    Case("glm-nb2-slope", "estimand", GlmVec(500, _NB, [U("x", -1, 1)], 1, [F(1, 2)]), NamedCoef(_GC, 1, F(1, 2)), "holds",
         "NB2 with E[y|x] = exp(1 + x/2): the NB2 score x/(1+mu/theta)(y-mu) vanishes at beta; unique by strict monotonicity of exp"),
    Case("glm-nb2-wrong-intercept", "estimand", GlmVec(500, _NB, [U("x", -1, 1)], 1, [F(1, 2)]), NamedCoef(_GC, 0, 0), "fails",
         "the unique root has intercept 1, not 0"),
    # -------------------------------------------------------------- valid but outside the checker's rule
    Case("glm-bin-normal-regressor", "estimand", GlmVec(500, _BL, [N("x")], 0, [F(1, 2)]), NamedCoef(_GC, 1, F(1, 2)), "holds",
         "[incomplete] normal x is unbounded, but the score integrands x w (y - mu) are integrable (|y-mu| <= 1, E|x| < inf) "
         "and the root beta is unique"),
    Case("glm-pois-normal-regressor", "estimand", GlmVec(500, _PL, [N("x")], 0, [F(1, 4)]), NamedCoef(_GC, 1, F(1, 4)), "holds",
         "[incomplete] exp(x/4) has every moment for normal x, so all Poisson score integrands are integrable; root beta unique"),
    Case("glm-pois-normal-wrong", "estimand", GlmVec(500, _PL, [N("x")], 0, [F(1, 4)]), NamedCoef(_GC, 1, 1), "fails",
         "[incomplete] the unique root has slope 1/4, not 1"),
    # -------------------------------------------------------------- degenerate / collinear designs
    Case("glm-bin-collinear", "estimand",
         GlmVec(500, _BL, [U("x", -1, 1), Scale(2, U("x", -1, 1))], F(1, 2), [F(1, 2), F(1, 4)]), NamedCoef(_GC, 1, F(1, 2)), "fails",
         "[incomplete] x2 = 2 x1 a.s., so eta_b depends only on b1 + 2 b2 and the score roots form a line: no unique root"),
    Case("glm-bin-constant-regressor", "estimand",
         GlmVec(500, _BL, [Const(1)], F(1, 2), [F(1, 2)]), NamedCoef(_GC, 1, F(1, 2)), "fails",
         "[incomplete] the regressor equals the intercept column, so only b0 + b1 is identified: no unique root"),
    Case("glm-coef-out-of-range", "estimand", GlmVec(500, _BL, [U("x", -1, 1)], F(1, 2), [-1]), NamedCoef(_GC, 3, 0), "fails",
         "[incomplete] there is no coefficient with index 3 (only the intercept and one slope)"),
    Case("glm-coef-other-name", "estimand", GlmVec(500, _BL, [U("x", -1, 1)], F(1, 2), [-1]), NamedCoef("ols_coef", 1, -1), "fails",
         "[incomplete] the estimand ols_coef is not defined for a GLM DGP"),
    # -------------------------------------------------------------- malformed
    Case("bad-glm-beta-length", "malformed", GlmVec(500, _BL, [U("x", -1, 1)], 0, [1, 2]), NamedCoef(_GC, 1, 1), "malformed",
         "two slopes for one regressor"),
    Case("bad-glm-n0", "malformed", GlmVec(0, _PL, [U("x", 0, 1)], 0, [1]), NamedCoef(_GC, 1, 1), "malformed",
         "a GLM sample needs n >= 1"),
    Case("bad-glm-no-regressors", "malformed", GlmVec(500, _PL, [], 0, []), NamedCoef(_GC, 0, 0), "malformed",
         "a GLM needs at least one regressor"),
    Case("bad-glm-theta", "malformed", GlmVec(500, GlmFamily("nb2_log", 0), [U("x", 0, 1)], 0, [1]), NamedCoef(_GC, 1, 1), "malformed",
         "NB2 dispersion theta must be positive"),
]
# END t2glm

# BEGIN condindep
from dgptype import ClusterCondIndep, CondIndep, Gamma as _Gamma, Ind, IndepCensoring, MeanIndep, SurvivalCox  # noqa: E402

_X = N("x")
_U0 = U("u0", 0, 1)
_W = Ind(Add(Logistic(_X), Scale(-1, _U0)), 0)                 # W | X ~ Bernoulli(sigmoid(X))
_Y0, _Y1 = Add(_X, N("e0")), Add(Scale(2, _X), N("e1"))
_V = N("v")                                                    # unobserved confounder
_Q = IID(500, _X)
_H = Exp(Scale(F(1, 2), Logistic(_X)))                         # bounded positive h(x)
_T = Ind(Add(Logistic(_X), Scale(-1, U("ut", 0, 1))), 0)       # treatment for mediation
_X1 = U("x1", -1, 1)
_COX = lambda c: SurvivalCox(200, [_X1], 0, [F(1, 2)], c)     # noqa: E731

CASES += [
    # -------------------------------------------------------------- conditional independence
    Case("ci-unconfounded", "structure", _Q, CondIndep([_W], [_Y0, _Y1], [_X]), "holds",
         "W = 1{sigma(X) > U} and (Y0, Y1) = (X + e0, 2X + e1): given X they are functions of the "
         "independent draws u0 and (e0, e1)"),
    Case("ci-confounded", "structure", _Q,
         CondIndep([Ind(Add(Logistic(Add(_X, _V)), Scale(-1, _U0)), 0)], [Add(_Y1, _V)], [_X]), "fails",
         "given X, treatment and Y1 both increase in the unobserved v: P(W=1 | X, Y1) increases in Y1"),
    Case("ci-value-not-draws", "structure", _Q,
         CondIndep([Ind(Add(Logistic(N("x1n")), Scale(-1, _U0)), 0)], [Add(N("x1n"), N("e1"))],
                   [Add(N("x1n"), N("x2n"))]), "fails",
         "given X = x1 + x2, x1 | X ~ N(X/2, 1/2) is still random and drives both sides"),
    Case("ci-random-effect", "structure", _Q, CondIndep([Add(N("a"), N("e0"))], [Add(N("a"), N("e1"))], [N("a")]),
         "holds", "two observations sharing the random intercept a are independent given a"),
    Case("ci-random-effect-marginal", "structure", _Q,
         CondIndep([Add(N("a"), N("e0"))], [Add(N("a"), N("e1"))], []), "fails",
         "unconditionally Cov(a + e0, a + e1) = Var(a) = 1 != 0"),
    Case("ci-collider", "structure", _Q, CondIndep([N("p")], [N("r")], [Add(N("p"), N("r"))]), "fails",
         "explaining away: p and r are independent, but given p + r = s, r = s - p"),
    Case("ci-self", "structure", _Q, CondIndep([N("e0")], [N("e0")], [_X]), "fails",
         "e0 is independent of X, so e0 ⊥ e0 | X would make the non-degenerate e0 a.s. constant"),
    Case("ci-self-vector", "structure", _Q, CondIndep([_W, N("e0")], [_Y1, N("e0")], [_X]), "fails",
         "the component e0 occurs on both sides and is independent of X"),
    Case("ci-mar", "structure", _Q, CondIndep([_W], [_Y0], [_X]), "holds",
         "missing at random: the missingness indicator 1{sigma(X) > U} depends on X and fresh noise only"),
    Case("ci-mnar", "structure", _Q,
         CondIndep([Ind(Add(Logistic(_Y0), Scale(-1, _U0)), 0)], [_Y0], [_X]), "fails",
         "missing not at random: the indicator depends on Y0 = X + e0, i.e. on e0 given X"),
    Case("ci-instrument", "structure", _Q, CondIndep([Add(_X, N("z0"))], [_V], [_X]), "holds",
         "instrument Z = X + z0 and confounder v use disjoint fresh draws given X"),
    Case("ci-instrument-invalid", "structure", _Q, CondIndep([Add(N("z0"), _V)], [_V], [_X]), "fails",
         "the instrument contains the confounder v: Cov(Z, v | X) = 1"),
    Case("ci-mediation", "structure", _Q,
         CondIndep([Add(_T, Add(_X, N("m0")))], [Add(Const(1), Add(_X, N("y0")))], [_T, _X]), "holds",
         "sequential ignorability: mediator noise m0 and outcome noise y0 are independent given (T, X)"),
    Case("ci-mediation-violated", "structure", _Q,
         CondIndep([Add(_T, Add(_X, Add(N("m0"), N("w"))))], [Add(Const(1), Add(_X, Add(N("y0"), N("w"))))],
                   [_T, _X]), "fails",
         "mediator and outcome share the noise w: covariance 1 given (T, X)"),
    # -------------------------------------------------------------- non-informative censoring
    Case("cox-censoring-indep", "structure", _COX(Draw("c", _Gamma(2))), IndepCensoring(), "holds",
         "C ~ Gamma(2) independent of everything; C >= 0; |eta| = |x1/2| <= 1/2"),
    Case("cox-censoring-covariate", "structure",
         _COX(Add(Draw("c", _Gamma(2)), Scale(F(1, 2), Add(_X1, Const(1))))), IndepCensoring(), "holds",
         "C = c + (x1 + 1)/2 depends on X but given X only on c, independent of the event-time noise"),
    Case("cox-censoring-partial", "structure",
         SurvivalCox(200, [Add(U("xa", -1, 1), U("xb", -1, 1))], 0, [F(1, 2)],
                     Add(Draw("c", _Gamma(2)), Add(U("xa", -1, 1), Const(1)))), IndepCensoring(), "holds",
         "[incomplete] C reads xa, part of X = xa + xb; T depends on X and fresh noise only, so C ⊥ T | X "
         "still holds, but conditioning on X's value does not expose xa"),
    Case("cox-censoring-unbounded", "structure", SurvivalCox(200, [N("z1")], 0, [1], Draw("c", _Gamma(2))),
         IndepCensoring(), "fails", "the log-hazard eta = z1 is unbounded"),
    # -------------------------------------------------------------- mean independence
    Case("mi-heteroskedastic", "structure", _Q, MeanIndep(Mul(_H, N("e0")), [_X], 0), "holds",
         "E[h(X) e0 | X] = h(X) E[e0] = 0 with h bounded and e0 independent of X"),
    Case("mi-heteroskedastic-wrong", "structure", _Q, MeanIndep(Mul(_H, N("e0")), [_X], 1), "fails",
         "the conditional mean is 0, not 1"),
    Case("mi-affine", "structure", _Q,
         MeanIndep(Add(Scale(2, Mul(N("e0"), _H)), Add(N("e1"), Const(3))), [_X], 3), "holds",
         "E[2 e0 h(X) + e1 + 3 | X] = 0 + 0 + 3"),
    Case("mi-uncorrelated-only", "structure", _Q, MeanIndep(Add(Mul(_X, _X), Const(-1)), [_X], 0), "fails",
         "x^2 - 1 is uncorrelated with x (E[x^3] = 0) but E[x^2 - 1 | x] = x^2 - 1 is not constant"),
    Case("mi-noise-mean-one", "structure", _Q, MeanIndep(Mul(_H, Add(N("e0"), Const(1))), [_X], 0), "fails",
         "E[h(X)(e0 + 1) | X] = h(X) > 0"),
    Case("mi-t2-noise", "structure", _Q, MeanIndep(Mul(_H, T("t", 2)), [_X], 0), "holds",
         "t_2 has mean 0 and is integrable (2 > 1); h bounded"),
    Case("mi-cauchy-noise", "structure", _Q, MeanIndep(Mul(_H, T("t", 1)), [_X], 0), "fails",
         "a Cauchy factor makes h(X) t non-integrable, so the conditional expectation contract fails"),
    Case("mi-independent-term", "structure", _Q, MeanIndep(Add(N("e1"), Const(2)), [_X], 2), "holds",
         "e1 + 2 is independent of X with mean 2"),
    # -------------------------------------------------------------- rows within a cluster
    Case("cci-random-intercept", "structure", Clustered(20, 5, "cluster", N("a"), N("e")),
         ClusterCondIndep([N("a")]), "holds",
         "x_gj = a_g + e_gj: given a_g the rows are functions of their own e_gj"),
    Case("cci-random-intercept-marginal", "structure", Clustered(20, 5, "cluster", N("a"), N("e")),
         ClusterCondIndep([]), "fails", "rows of a cluster share a_g: Cov(x_g1, x_g2) = Var(a) = 1"),
    Case("cci-scaled-effect", "structure", Clustered(20, 5, "cluster", Scale(2, N("a")), N("e")),
         ClusterCondIndep([Scale(2, N("a"))]), "holds", "conditioning on 2a_g is conditioning on a_g"),
    Case("cci-random-slope", "structure",
         ClusterLinear([5] * 10, ["a", "b"], 1, 2, N("x"), Add(N("a"), Add(Mul(N("b"), N("x")), N("e")))),
         ClusterCondIndep([N("a"), N("b")]), "holds",
         "given intercept a_g and slope b_g, row j reads only its own x_gj, e_gj"),
    Case("cci-random-slope-intercept-only", "structure",
         ClusterLinear([5] * 10, ["a", "b"], 1, 2, N("x"), Add(N("a"), Add(Mul(N("b"), N("x")), N("e")))),
         ClusterCondIndep([N("a")]), "fails",
         "given a_g the rows still share b_g: E[y_1 y_2 | a, x] - E[y_1|a,x]E[y_2|a,x] = x_1 x_2 Var(b) != 0"),
    Case("cci-cluster-regressor", "structure",
         LinearClustered(10, 4, "cluster", 0, 1, N("x"), N("u"), N("e")),
         ClusterCondIndep([N("x"), N("u")]), "holds",
         "cluster-level x_g and u_g conditioned on; rows differ only by e_gj"),
    Case("cci-cluster-regressor-unconditioned", "structure",
         LinearClustered(10, 4, "cluster", 0, 1, N("x"), N("u"), N("e")),
         ClusterCondIndep([N("u")]), "fails", "every row of a cluster has the same non-degenerate x_g"),
    Case("cci-iid", "structure", IID(50, N("x")), ClusterCondIndep([]), "holds",
         "i.i.d. rows (clusters of size 1) share no draw"),
    Case("cci-broadcast-given-coin", "structure", ConstantBroadcast(5, 4, Bernoulli(F(1, 2))),
         ClusterCondIndep([Draw("coin", Bernoulli(F(1, 2)))]), "holds",
         "given the coin every row is constant, and constants are independent"),
    Case("cci-broadcast-marginal", "structure", ConstantBroadcast(5, 4, Bernoulli(F(1, 2))),
         ClusterCondIndep([]), "fails", "all rows equal the fair coin: P(R1 = R2 = 1) = 1/2 != 1/4"),
    # -------------------------------------------------------------- malformed
    Case("bad-ci-inconsistent-id", "malformed", _Q, CondIndep([_W], [_Y0], [U("x", 0, 1)]), "malformed",
         "the contract binds ID x to Uniform(0,1) while the DGP binds it to N(0,1)"),
    Case("bad-mi-sigma", "malformed", _Q, MeanIndep(N("z", 0, -1), [_X], 0), "malformed",
         "a normal with sigma = -1"),
    Case("bad-cox-reserved-id", "malformed", _COX(Add(Draw("cox.t", _Gamma(1)), Draw("c", _Gamma(2)))),
         IndepCensoring(), "malformed", "cox.t is the reserved event-time draw"),
]
# END condindep

# BEGIN props
from dgptype import (  # noqa: E402
    Bernoulli as _Bern,
    Clip as _Clip,
    Correlated,
    FullRankDesign,
    Gamma as _Gam,
    Ind as _Ind,
    LinearVec as _LV,
    Lipschitz,
    NoAtoms,
    NonDegenerate,
    Sin as _Sin,
    StudentT as _T,
    SubGaussian,
    Dependent,
    Abs as _Abs,
    Tanh as _Tanh,
    Center,
)

_S = ScalarDGP
_XP = N("x")
_COIN = Draw("b", _Bern(F(1, 2)))
_LVQ = lambda xs: _LV(100, xs, 0, tuple(1 for _ in xs), N("e"))  # noqa: E731

CASES += [
    # -------------------------------------------------------------- non-degeneracy
    Case("nd-normal", "structure", _S(_XP), NonDegenerate(), "holds", "N(0, 1) is not a point mass"),
    Case("nd-indicator", "structure", _S(_Ind(_XP, 0)), NonDegenerate(), "holds",
         "1{X > 0} ~ Bernoulli(1/2)"),
    Case("nd-const", "structure", _S(Add(Const(1), Const(2))), NonDegenerate(), "fails", "the constant 3"),
    Case("nd-cancel", "structure", _S(Add(_XP, Scale(-1, _XP))), NonDegenerate(), "fails",
         "X - X = 0 a.s."),
    # -------------------------------------------------------------- correlation (instrument relevance)
    Case("cor-iv-relevant", "structure", _S(N("z")), Correlated(N("z"), Add(Scale(F(1, 2), N("z")), N("v"))),
         "holds", "Cov(Z, Z/2 + V) = 1/2"),
    Case("cor-nonlinear", "structure", _S(N("z")), Correlated(Exp(N("z")), N("z")), "holds",
         "Cov(e^Z, Z) = E[Z e^Z] = e^(1/2) > 0 (Stein's identity)"),
    Case("cor-iv-irrelevant", "structure", _S(N("z")), Correlated(N("z"), Add(N("w"), N("v"))), "fails",
         "Z and W + V are independent, so uncorrelated"),
    Case("cor-orthogonal", "structure", _S(N("z")), Correlated(Add(N("z"), N("v")), Add(N("z"), Scale(-1, N("v")))),
         "fails", "Cov(Z + V, Z - V) = Var Z - Var V = 0"),
    # -------------------------------------------------------------- full-rank design
    Case("fr-indep", "structure", _LVQ((N("x1"), U("x2", 0, 1))), FullRankDesign(), "holds",
         "independent non-degenerate regressors are affinely independent"),
    Case("fr-duplicate", "structure", _LVQ((N("x1"), N("x1"))), FullRankDesign(), "fails",
         "x1 - x1 = 0: the same regressor twice"),
    Case("fr-constant", "structure", _LVQ((N("x1"), Const(2))), FullRankDesign(), "fails",
         "the regressor 2 is collinear with the intercept"),
    Case("fr-hidden", "structure", _LVQ((N("x1"), Scale(2, N("x1")))), FullRankDesign(), "fails",
         "2 x1 - x2 = 0"),
    # -------------------------------------------------------------- sub-Gaussian tails
    Case("sg-normal", "moments", _S(N("x", 0, 2)), SubGaussian(4), "holds",
         "N(0, 4): E exp(t X) = exp(4 t^2 / 2)"),
    Case("sg-normal-small", "moments", _S(N("x", 0, 2)), SubGaussian(3), "fails",
         "a proxy is at least the variance 4"),
    Case("sg-uniform", "moments", _S(U("u", -1, 1)), SubGaussian(1), "holds", "Hoeffding: (1 - (-1))^2 / 4"),
    Case("sg-uniform-tight", "moments", _S(U("u", -1, 1)), SubGaussian(F(1, 3)), "holds",
         "U[-1, 1] is strictly sub-Gaussian: its optimal proxy is its variance 1/3"),
    Case("sg-sum", "moments", _S(Add(_XP, U("u", -1, 1))), SubGaussian(2), "holds",
         "independent proxies 1 + 1 add"),
    Case("sg-logistic", "moments", _S(Logistic(_XP)), SubGaussian(F(1, 4)), "holds",
         "sigma(X) in [0, 1]: Hoeffding proxy 1/4"),
    Case("sg-t", "moments", _S(Draw("t", _T(5))), SubGaussian(100), "fails",
         "t_5 has no exponential moments"),
    Case("sg-gamma", "moments", _S(Draw("g", _Gam(2))), SubGaussian(100), "fails",
         "E exp(t G) = infinity for t >= 1"),
    # -------------------------------------------------------------- no atoms
    Case("na-normal", "structure", _S(_XP), NoAtoms(), "holds", "N(0, 1) has a density"),
    Case("na-noise-plus-coin", "structure", _S(Add(_XP, _COIN)), NoAtoms(), "holds",
         "an independent continuous summand removes the atoms of the coin"),
    Case("na-product", "structure", _S(Mul(_XP, N("z"))), NoAtoms(), "holds",
         "P(XZ = c) = E[P(X = c / Z | Z)] = 0 and P(Z = 0) = 0"),
    Case("na-coin", "structure", _S(_COIN), NoAtoms(), "fails", "P(B = 1) = 1/2"),
    Case("na-indicator", "structure", _S(_Ind(_XP, 0)), NoAtoms(), "fails", "P(1{X > 0} = 1) = 1/2"),
    Case("na-clip", "structure", _S(_Clip(_XP, -1, 1)), NoAtoms(), "fails", "P(clip(X) = 1) = P(X >= 1) > 0"),
    Case("na-cancel", "structure", _S(Add(_XP, Scale(-1, _XP))), NoAtoms(), "fails", "X - X = 0 a.s."),
    # -------------------------------------------------------------- Lipschitz regression functions
    Case("lip-sigmoid-sin", "structure", _S(_XP), Lipschitz(Add(Logistic(_XP), _Sin(_XP)), [_XP], F(5, 4)),
         "holds", "|sigma'| <= 1/4 and |sin'| <= 1"),
    Case("lip-two-inputs", "structure", _S(N("x1")),
         Lipschitz(Add(Scale(-2, N("x1")), _Tanh(N("x2"))), [N("x1"), N("x2")], 3), "holds",
         "|2 dx1| + |d tanh x2| <= 3 max |dx_i|"),
    Case("lip-slope", "structure", _S(_XP), Lipschitz(Scale(2, _XP), [_XP], 1), "fails", "slope 2 > 1"),
    Case("lip-noise", "structure", _S(_XP), Lipschitz(Add(_XP, N("e")), [_XP], 10), "fails",
         "X + e is not a function of X"),
    Case("lip-exp", "structure", _S(_XP), Lipschitz(Exp(_XP), [_XP], 100), "fails",
         "exp is not Lipschitz on R"),
    # -------------------------------------------------------------- dependence (negated CondIndep)
    Case("dep-shared-affine", "structure", _S(N("z")), Dependent([Add(N("z"), N("v"))], [N("z")]), "holds",
         "Cov(Z + V, Z) = 1"),
    Case("dep-shared-nonlinear", "structure", _S(N("z")), Dependent([Exp(N("z"))], [Exp(N("z"))]), "holds",
         "a non-degenerate variable is not independent of itself"),
    Case("dep-confounding", "structure", _Q,
         Dependent([Add(_X, Add(N("v"), N("ut")))], [Add(_X, Add(N("v"), N("e1")))], [_X]), "holds",
         "given X, treatment score and outcome share the confounder v: conditional covariance 1"),
    Case("dep-random-effect", "structure", _Q, Dependent([Add(N("a"), N("e0"))], [Add(N("a"), N("e1"))]),
         "holds", "two observations sharing a random intercept: Cov = Var(a) = 1"),
    Case("dep-square", "structure", _Q, Dependent([_X], [Mul(_X, _X)]), "holds",
         "P(|X| < 1, X^2 > 1) = 0 != P(|X| < 1) P(X^2 > 1)"),
    Case("dep-independent", "structure", _S(N("z")), Dependent([N("z")], [N("v")]), "fails",
         "distinct draws are independent"),
    Case("dep-given-effect", "structure", _Q,
         Dependent([Add(N("a"), N("e0"))], [Add(N("a"), N("e1"))], [N("a")]), "fails",
         "given the random intercept the observations are independent"),
    Case("dep-sign-abs", "structure", _Q, Dependent([_Ind(_X, 0)], [_Abs(_X)]), "fails",
         "for symmetric X, sign(X) and |X| are independent"),
    # -------------------------------------------------------------- malformed contract expressions
    Case("bad-contract-center", "malformed", _S(_XP), CondIndep([Center(_Abs(Draw("c", _T(1))))], [_XP]),
         "malformed", "Center(|t_1|) inside a contract: E|t_1| = inf"),
    Case("bad-contract-center-corr", "malformed", _S(_XP), Correlated(Add(_XP, Center(_Abs(Draw("c", _T(1))))), _XP),
         "malformed", "undefined centring inside Correlated"),
    Case("bad-contract-id-clash", "malformed", _S(_XP), Correlated(Draw("x", Uniform(0, 1)), _XP),
         "malformed", "contract declares x with another law than the DGP"),
    Case("bad-contract-cox-id", "malformed",
         SurvivalCox(100, [Draw("z", Uniform(0, 1))], 0, [1], Draw("cc", Uniform(0, 1))),
         CondIndep([N("cox.t")], [Draw("z", Uniform(0, 1))]),
         "malformed", "reserved event-time draw cox.t ~ Gamma(1) named with a normal law"),
]
# END props
