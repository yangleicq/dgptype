"""Python front end for the Lean 4-verified statistical assumption checker (`dgptype-check`)."""

from __future__ import annotations

import enum
import json
import operator
import os
import subprocess
from collections.abc import Iterable
from dataclasses import dataclass
from fractions import Fraction
from pathlib import Path
from typing import Any

import numpy as np

RatLike = int | float | str | Fraction


def _nat_json(x: int) -> int:
    """Normalize sizes and indices without treating booleans as 0 or 1."""
    if isinstance(x, (bool, np.bool_)):
        raise TypeError("bool is not a size or index")
    return operator.index(x)


def _rat(x: RatLike) -> Fraction:
    """Exact rational of a parameter; NumPy integers are not rounded through float."""
    if isinstance(x, bool):
        raise TypeError("bool is not a rational number")
    if isinstance(x, (Fraction, int, str)):
        return Fraction(x)
    if isinstance(x, np.integer):
        return Fraction(int(x))
    return Fraction(repr(float(x)))


def _rat_json(x: RatLike) -> dict[str, int]:
    """Convert any numeric value to an exact canonical {num, den} rational dict."""
    f = _rat(x)
    return {"num": f.numerator, "den": f.denominator}


class Verdict(str, enum.Enum):  # noqa: UP042  (StrEnum would change str(Verdict.X) from "Verdict.X" to "X")
    CERTIFIED = "CERTIFIED"
    UNKNOWN = "UNKNOWN"
    REFUTED = "REFUTED"
    INVALID_INPUT = "INVALID_INPUT"


# --------------------------------------------------------------------------- Distributions
@dataclass(frozen=True)
class Normal:
    mu: RatLike = 0
    sigma: RatLike = 1

    def to_json(self) -> dict[str, Any]:
        return {"kind": "normal", "mu": _rat_json(self.mu), "sigma": _rat_json(self.sigma)}


@dataclass(frozen=True)
class TruncNormal:
    mu: RatLike = 0
    sigma: RatLike = 1
    a: RatLike = -2
    b: RatLike = 2

    def to_json(self) -> dict[str, Any]:
        return {
            "kind": "trunc_normal",
            "mu": _rat_json(self.mu),
            "sigma": _rat_json(self.sigma),
            "a": _rat_json(self.a),
            "b": _rat_json(self.b),
        }


@dataclass(frozen=True)
class StudentT:
    nu: RatLike

    def to_json(self) -> dict[str, Any]:
        return {"kind": "student_t", "nu": _rat_json(self.nu)}


@dataclass(frozen=True)
class Uniform:
    a: RatLike = 0
    b: RatLike = 1

    def to_json(self) -> dict[str, Any]:
        return {"kind": "uniform", "a": _rat_json(self.a), "b": _rat_json(self.b)}


@dataclass(frozen=True)
class Bernoulli:
    p: RatLike = Fraction(1, 2)

    def to_json(self) -> dict[str, Any]:
        return {"kind": "bernoulli", "p": _rat_json(self.p)}


@dataclass(frozen=True)
class Gamma:
    """Gamma with shape `k` and rate 1 (`Gamma(1)` is Exp(1))."""

    k: RatLike

    def to_json(self) -> dict[str, Any]:
        return {"kind": "gamma", "k": _rat_json(self.k)}


Dist = Normal | TruncNormal | StudentT | Uniform | Bernoulli | Gamma


# --------------------------------------------------------------------------- Expressions
@dataclass(frozen=True)
class Draw:
    id: str
    dist: Dist

    def to_json(self) -> dict[str, Any]:
        return {"kind": "draw", "id": self.id, "dist": self.dist.to_json()}


@dataclass(frozen=True)
class Const:
    c: RatLike

    def to_json(self) -> dict[str, Any]:
        return {"kind": "const", "c": _rat_json(self.c)}


@dataclass(frozen=True)
class Add:
    e1: Expr
    e2: Expr

    def to_json(self) -> dict[str, Any]:
        return {"kind": "add", "e1": self.e1.to_json(), "e2": self.e2.to_json()}


@dataclass(frozen=True)
class Scale:
    c: RatLike
    e: Expr

    def to_json(self) -> dict[str, Any]:
        return {"kind": "scale", "c": _rat_json(self.c), "e": self.e.to_json()}


@dataclass(frozen=True)
class Mul:
    e1: Expr
    e2: Expr

    def to_json(self) -> dict[str, Any]:
        return {"kind": "mul", "e1": self.e1.to_json(), "e2": self.e2.to_json()}


@dataclass(frozen=True)
class Logistic:
    e: Expr

    def to_json(self) -> dict[str, Any]:
        return {"kind": "logistic", "e": self.e.to_json()}


@dataclass(frozen=True)
class Clip:
    e: Expr
    a: RatLike
    b: RatLike

    def to_json(self) -> dict[str, Any]:
        return {"kind": "clip", "e": self.e.to_json(), "a": _rat_json(self.a), "b": _rat_json(self.b)}


@dataclass(frozen=True)
class Tanh:
    e: Expr

    def to_json(self) -> dict[str, Any]:
        return {"kind": "tanh", "e": self.e.to_json()}


@dataclass(frozen=True)
class Exp:
    e: Expr

    def to_json(self) -> dict[str, Any]:
        return {"kind": "exp", "e": self.e.to_json()}


@dataclass(frozen=True)
class SqrtScale:
    """`sqrt(c) * e` for `c >= 0` (exact irrational scales such as sqrt(rho))."""

    c: RatLike
    e: Expr

    def to_json(self) -> dict[str, Any]:
        return {"kind": "sqrt_scale", "c": _rat_json(self.c), "e": self.e.to_json()}


@dataclass(frozen=True)
class Abs:
    """Absolute value `|e|`."""

    e: Expr

    def to_json(self) -> dict[str, Any]:
        return {"kind": "abs", "e": self.e.to_json()}


@dataclass(frozen=True)
class Ncdf:
    """Standard normal CDF `Phi(e)`."""

    e: Expr

    def to_json(self) -> dict[str, Any]:
        return {"kind": "ncdf", "e": self.e.to_json()}


@dataclass(frozen=True)
class Sin:
    """Sine `sin(e)`."""

    e: Expr

    def to_json(self) -> dict[str, Any]:
        return {"kind": "sin", "e": self.e.to_json()}


@dataclass(frozen=True)
class Ind:
    """Indicator `1{e > c}`."""

    e: Expr
    c: RatLike

    def to_json(self) -> dict[str, Any]:
        return {"kind": "ind", "e": self.e.to_json(), "c": _rat_json(self.c)}


@dataclass(frozen=True)
class Center:
    """Mean-centring `e - E[e]`."""

    e: Expr

    def to_json(self) -> dict[str, Any]:
        return {"kind": "center", "e": self.e.to_json()}


Expr = Draw | Const | Add | Scale | Mul | Logistic | Clip | Tanh | Exp | SqrtScale | Abs | Ncdf | Sin | Ind | Center


# --------------------------------------------------------------------------- DGPs
@dataclass(frozen=True)
class ScalarDGP:
    expr: Expr

    def to_json(self) -> dict[str, Any]:
        return {"kind": "scalar", "expr": self.expr.to_json()}


@dataclass(frozen=True)
class IID:
    n: int
    expr: Expr

    def to_json(self) -> dict[str, Any]:
        return {"kind": "iid", "n": _nat_json(self.n), "expr": self.expr.to_json()}


@dataclass(frozen=True)
class Clustered:
    G: int
    m: int
    x_level: str
    e_cluster: Expr
    e_row: Expr

    def to_json(self) -> dict[str, Any]:
        return {
            "kind": "clustered",
            "G": _nat_json(self.G),
            "m": _nat_json(self.m),
            "x_level": self.x_level,
            "e_cluster": self.e_cluster.to_json(),
            "e_row": self.e_row.to_json(),
        }


@dataclass(frozen=True)
class ConstantBroadcast:
    G: int
    m: int
    dist: Dist

    def to_json(self) -> dict[str, Any]:
        return {
            "kind": "constant_broadcast",
            "G": _nat_json(self.G),
            "m": _nat_json(self.m),
            "dist": self.dist.to_json(),
        }


@dataclass(frozen=True)
class LinearClustered:
    G: int
    m: int
    x_level: str
    beta0: RatLike
    beta1: RatLike
    e_x: Expr
    e_u: Expr
    e_e: Expr

    def to_json(self) -> dict[str, Any]:
        return {
            "kind": "linear_clustered",
            "G": _nat_json(self.G),
            "m": _nat_json(self.m),
            "x_level": self.x_level,
            "beta0": _rat_json(self.beta0),
            "beta1": _rat_json(self.beta1),
            "e_x": self.e_x.to_json(),
            "e_u": self.e_u.to_json(),
            "e_e": self.e_e.to_json(),
        }


@dataclass(frozen=True)
class PropensityModel:
    e_x: Expr
    e_prop: Expr

    def to_json(self) -> dict[str, Any]:
        return {"kind": "propensity_model", "e_x": self.e_x.to_json(), "e_prop": self.e_prop.to_json()}


@dataclass(frozen=True)
class ClusterLinear:
    """`y = beta0 + beta1 x + u` with one entry of `sizes` per cluster.

    Draw IDs in `cluster_ids` are drawn once per cluster; all other IDs once per row.
    """

    sizes: tuple[int, ...] | list[int]
    cluster_ids: tuple[str, ...] | list[str]
    beta0: RatLike
    beta1: RatLike
    x: Expr
    u: Expr

    def to_json(self) -> dict[str, Any]:
        return {
            "kind": "cluster_linear",
            "sizes": [_nat_json(g) for g in self.sizes],
            "cluster_ids": list(self.cluster_ids),
            "beta0": _rat_json(self.beta0),
            "beta1": _rat_json(self.beta1),
            "x": self.x.to_json(),
            "u": self.u.to_json(),
        }


@dataclass(frozen=True)
class PotentialOutcomes:
    """Observational potential-outcomes study over `n` i.i.d. units.

    Covariate `e_x`, propensity score `e_prop`, control potential outcome `e_y0`,
    and treated potential outcome `e_y1` (with `W | X ~ Bernoulli(e_prop)`).
    """

    n: int
    e_x: Expr
    e_prop: Expr
    e_y0: Expr
    e_y1: Expr

    def to_json(self) -> dict[str, Any]:
        return {
            "kind": "potential_outcomes",
            "n": _nat_json(self.n),
            "e_x": self.e_x.to_json(),
            "e_prop": self.e_prop.to_json(),
            "e_y0": self.e_y0.to_json(),
            "e_y1": self.e_y1.to_json(),
        }


@dataclass(frozen=True)
class TwoSample:
    """Two-sample design (Family b): `n1` i.i.d. draws from `e1` and `n2` from `e2`."""

    n1: int
    n2: int
    e1: Expr
    e2: Expr

    def to_json(self) -> dict[str, Any]:
        return {
            "kind": "two_sample",
            "n1": _nat_json(self.n1),
            "n2": _nat_json(self.n2),
            "e1": self.e1.to_json(),
            "e2": self.e2.to_json(),
        }


@dataclass(frozen=True)
class GLM:
    """Generalized linear model (Family c): `n` i.i.d. rows with covariate `e_x`,
    linear predictor `e_eta`, and slope `beta1`."""

    n: int
    e_x: Expr
    e_eta: Expr
    beta1: RatLike

    def to_json(self) -> dict[str, Any]:
        return {
            "kind": "glm",
            "n": _nat_json(self.n),
            "e_x": self.e_x.to_json(),
            "e_eta": self.e_eta.to_json(),
            "beta1": _rat_json(self.beta1),
        }


@dataclass(frozen=True)
class BanditOPE:
    """Contextual-bandit OPE (Family d): `n` i.i.d. rounds with logging propensity
    `e_prop` and target reward `e_reward`."""

    n: int
    e_prop: Expr
    e_reward: Expr

    def to_json(self) -> dict[str, Any]:
        return {
            "kind": "bandit_ope",
            "n": _nat_json(self.n),
            "e_prop": self.e_prop.to_json(),
            "e_reward": self.e_reward.to_json(),
        }


DGP = (
    ScalarDGP
    | IID
    | Clustered
    | ConstantBroadcast
    | LinearClustered
    | PropensityModel
    | ClusterLinear
    | PotentialOutcomes
    | TwoSample
    | GLM
    | BanditOPE
)

@dataclass(frozen=True)
class GaussianPValues:
    """``m`` one-sided Gaussian p-values ``p_i = 1 - Phi(z_i)`` with ``z_i ~ N(mu_i, 1)``,
    ``corr(z_i, z_j) = rho`` inside each of the consecutive blocks ``block_sizes`` and independent
    across blocks. ``rho in [0, 1)``, or ``rho < 0`` with ``1 + (b - 1) rho >= 0`` for every block
    size ``b`` (otherwise the covariance is not PSD and the checker answers ``INVALID_INPUT``).
    ``mu_i = 0`` marks a true null."""

    m: int
    mu: tuple[RatLike, ...]
    block_sizes: tuple[int, ...]
    rho: RatLike

    def to_json(self) -> dict[str, Any]:
        return {
            "kind": "gaussian_pvalues",
            "m": _nat_json(self.m),
            "mu": [_rat_json(x) for x in self.mu],
            "block_sizes": [_nat_json(b) for b in self.block_sizes],
            "rho": _rat_json(self.rho),
        }


DGP = DGP | GaussianPValues


@dataclass(frozen=True)
class IIDVec:
    """`n` i.i.d. rows, each a vector `(e_0, ..., e_{k-1})` of expressions over shared draw IDs
    (components may share draws within a row, e.g. correlated coordinates)."""

    n: int
    exprs: tuple[Expr, ...]

    def __post_init__(self) -> None:
        object.__setattr__(self, "exprs", tuple(self.exprs))

    def to_json(self) -> dict[str, Any]:
        return {"kind": "iid_vec", "n": _nat_json(self.n), "exprs": [e.to_json() for e in self.exprs]}


DGP = DGP | IIDVec

@dataclass(frozen=True)
class GlmFamily:
    """GLM response family: ``binomial_logit`` (Bernoulli, ``mu = sigmoid(eta)``), ``poisson_log``
    (``mu = exp(eta)``) or ``nb2_log`` (negative binomial type 2 with known dispersion ``theta > 0``,
    ``mu = exp(eta)``, ``Var(y|x) = mu + mu^2/theta``)."""

    kind: str
    theta: RatLike | None = None

    def to_json(self) -> dict[str, Any]:
        if self.kind == "nb2_log":
            if self.theta is None:
                raise ValueError("nb2_log needs theta")
            return {"kind": "nb2_log", "theta": _rat_json(self.theta)}
        return {"kind": self.kind}


@dataclass(frozen=True)
class GlmVec:
    """``n`` i.i.d. GLM rows ``(x_1, ..., x_K, y)``: ``x_k`` is the value of ``xs[k-1]`` and, given
    the regressors, ``y`` has the ``family`` law with linear predictor
    ``eta = beta0 + sum_k beta[k-1] x_k``."""

    n: int
    family: GlmFamily
    xs: tuple[Expr, ...]
    beta0: RatLike
    beta: tuple[RatLike, ...]

    def __post_init__(self) -> None:
        object.__setattr__(self, "xs", tuple(self.xs))
        object.__setattr__(self, "beta", tuple(self.beta))

    def to_json(self) -> dict[str, Any]:
        return {
            "kind": "glm_vec",
            "n": _nat_json(self.n),
            "family": self.family.to_json(),
            "xs": [e.to_json() for e in self.xs],
            "beta0": _rat_json(self.beta0),
            "beta": [_rat_json(b) for b in self.beta],
        }


DGP = DGP | GlmVec


@dataclass(frozen=True)
class LinearVec:
    """``n`` i.i.d. rows of a vector linear regression ``y = beta0 + sum_k beta[k-1] x_k + u``
    with regressors ``xs = (x_1, ..., x_K)``. ``u`` may share draw IDs with the regressors
    (heteroskedastic noise ``h(x) * eps`` is ``Mul(h(x), eps)``)."""

    n: int
    xs: tuple[Expr, ...]
    beta0: RatLike
    beta: tuple[RatLike, ...]
    u: Expr

    def __post_init__(self) -> None:
        object.__setattr__(self, "xs", tuple(self.xs))
        object.__setattr__(self, "beta", tuple(self.beta))

    def to_json(self) -> dict[str, Any]:
        return {
            "kind": "linear_vec",
            "n": _nat_json(self.n),
            "xs": [e.to_json() for e in self.xs],
            "beta0": _rat_json(self.beta0),
            "beta": [_rat_json(b) for b in self.beta],
            "u": self.u.to_json(),
        }


DGP = DGP | LinearVec


# --------------------------------------------------------------------------- Contracts
@dataclass(frozen=True)
class HasSupport:
    lo: RatLike
    hi: RatLike

    def to_json(self) -> dict[str, Any]:
        return {"kind": "has_support", "lo": _rat_json(self.lo), "hi": _rat_json(self.hi)}


@dataclass(frozen=True)
class InLp:
    p: RatLike

    def to_json(self) -> dict[str, Any]:
        return {"kind": "in_lp", "p": _rat_json(self.p)}


@dataclass(frozen=True)
class Bounded:
    def to_json(self) -> dict[str, Any]:
        return {"kind": "bounded"}


@dataclass(frozen=True)
class RowExchangeable:
    def to_json(self) -> dict[str, Any]:
        return {"kind": "row_exchangeable"}


@dataclass(frozen=True)
class ClusterIndep:
    min_G: int

    def to_json(self) -> dict[str, Any]:
        return {"kind": "cluster_indep", "min_G": _nat_json(self.min_G)}


@dataclass(frozen=True)
class NamedTarget:
    name: str
    val: RatLike

    def to_json(self) -> dict[str, Any]:
        return {"kind": "named_target", "name": self.name, "val": _rat_json(self.val)}


@dataclass(frozen=True)
class Conj:
    c1: Contract
    c2: Contract

    def to_json(self) -> dict[str, Any]:
        return {"kind": "conj", "c1": self.c1.to_json(), "c2": self.c2.to_json()}


@dataclass(frozen=True)
class DesignInLp:
    """Regressor and composite error of a `ClusterLinear` design both lie in L^p."""

    p: RatLike

    def to_json(self) -> dict[str, Any]:
        return {"kind": "design_in_lp", "p": _rat_json(self.p)}


Contract = HasSupport | InLp | Bounded | RowExchangeable | ClusterIndep | NamedTarget | Conj | DesignInLp

@dataclass(frozen=True)
class Symmetric:
    """The law of the DGP's primary expression is symmetric about ``center``:
    ``e - center =_d center - e``."""

    center: RatLike

    def to_json(self) -> dict[str, Any]:
        return {"kind": "symmetric", "center": _rat_json(self.center)}


Contract = Contract | Symmetric

@dataclass(frozen=True)
class NullsUniform:
    """Every null (``mu_i = 0``) p-value of a ``GaussianPValues`` DGP is ``U[0, 1]``."""

    def to_json(self) -> dict[str, Any]:
        return {"kind": "nulls_uniform"}


Contract = Contract | NullsUniform

@dataclass(frozen=True)
class Prds:
    """PRDS of the null one-sided p-values ``p_i = 1 - Phi(z_i)`` of a ``GaussianPValues`` DGP:
    for every null ``i`` (``mu_i = 0``) and every measurable increasing set ``D`` of p-value
    vectors, ``t -> P(p in D | p_i = t)`` has a nondecreasing version on ``[0, 1]`` (strong
    Benjamini-Yekutieli form; Lean ``DGPType.Model.DgpPrds``)."""

    def to_json(self) -> dict[str, Any]:
        return {"kind": "prds"}


Contract = Contract | Prds


# --------------------------------------------------------------------------- Tier 1: categorical / bandit
def _rat_list(xs: Any) -> list[dict[str, int]]:
    return [_rat_json(x) for x in xs]


def _rat_table(rows: Any) -> list[list[dict[str, int]]]:
    return [_rat_list(r) for r in rows]


@dataclass(frozen=True)
class Categorical:
    """Categorical law on the values ``0, 1, ..., K-1`` with ``P(X = i) = probs[i]``.

    Well-formed iff ``probs`` is non-empty, non-negative and sums to exactly 1.
    """

    probs: tuple[RatLike, ...]

    def to_json(self) -> dict[str, Any]:
        return {"kind": "categorical", "probs": _rat_list(self.probs)}


@dataclass(frozen=True)
class Bandit:
    """Tabular contextual bandit (Tier 1): ``n`` i.i.d. rounds, ``C = len(context_probs)``
    contexts, ``K`` actions.

    * ``context_probs[c] = P(C = c)`` (a probability vector);
    * ``logging[c][a] = mu(a | c)`` and ``target[c][a] = pi(a | c)`` (probability vectors per context);
    * ``reward_means[c][a] = E[reward | C = c, A = a]``.

    The Lean semantics of ``NamedTarget("policy_value", v)`` is the overlap condition together with
    ``E[pi(A|C)/mu(A|C) * m(C, A)] = v`` for ``C ~ Categorical(context_probs)`` and
    ``A | C = c ~ Categorical(logging[c])``.
    """

    n: int
    context_probs: tuple[RatLike, ...]
    logging: tuple[tuple[RatLike, ...], ...]
    target: tuple[tuple[RatLike, ...], ...]
    reward_means: tuple[tuple[RatLike, ...], ...]

    def to_json(self) -> dict[str, Any]:
        return {
            "kind": "bandit",
            "n": _nat_json(self.n),
            "context_probs": _rat_list(self.context_probs),
            "logging": _rat_table(self.logging),
            "target": _rat_table(self.target),
            "reward_means": _rat_table(self.reward_means),
        }


@dataclass(frozen=True)
class Overlap:
    """``eta``-overlap of the logging policy of a ``Bandit``: ``eta > 0`` and
    ``logging[c][a] >= eta`` for every supported context ``c`` and every action ``a``."""

    eta: RatLike

    def to_json(self) -> dict[str, Any]:
        return {"kind": "overlap", "eta": _rat_json(self.eta)}


Dist = Dist | Categorical
DGP = DGP | Bandit
Contract = Contract | Overlap


@dataclass(frozen=True)
class Component:
    """Component `j` (0-based) of an `IIDVec` row satisfies `contract`."""

    j: int
    contract: Contract

    def to_json(self) -> dict[str, Any]:
        return {"kind": "component", "j": _nat_json(self.j), "contract": self.contract.to_json()}


@dataclass(frozen=True)
class Gaussian:
    """The (primary) row expression has a Gaussian law (possibly degenerate)."""

    def to_json(self) -> dict[str, Any]:
        return {"kind": "gaussian"}


@dataclass(frozen=True)
class JointlyGaussian:
    """Every linear combination of the `IIDVec` components is Gaussian."""

    def to_json(self) -> dict[str, Any]:
        return {"kind": "jointly_gaussian"}


@dataclass(frozen=True)
class EqualLaw:
    """The two arms of a `TwoSample` have the same law."""

    def to_json(self) -> dict[str, Any]:
        return {"kind": "equal_law"}


@dataclass(frozen=True)
class EqualScale:
    """The two arms of a `TwoSample` are in L^2 with equal variance."""

    def to_json(self) -> dict[str, Any]:
        return {"kind": "equal_scale"}


Contract = Contract | Component | Gaussian | JointlyGaussian | EqualLaw | EqualScale

@dataclass(frozen=True)
class NamedCoef:
    """Coefficient ``j`` (0 = intercept, ``k >= 1`` = regressor ``k``) of the named population
    estimand (``"ols_coef"``, ``"median_coef"``, ``"glm_coef"``) of a vector-regression DGP is ``val``."""

    name: str
    j: int
    val: RatLike

    def to_json(self) -> dict[str, Any]:
        return {"kind": "named_coef", "name": self.name, "j": _nat_json(self.j), "val": _rat_json(self.val)}


Contract = Contract | NamedCoef


@dataclass(frozen=True)
class HuberCoef:
    """Coefficient ``j`` of the population Huber regression with threshold ``k > 0``
    (``psi_k(t) = max(-k, min(k, t))``) of a ``LinearVec`` DGP is ``val``."""

    k: RatLike
    j: int
    val: RatLike

    def to_json(self) -> dict[str, Any]:
        return {"kind": "huber_coef", "k": _rat_json(self.k), "j": _nat_json(self.j), "val": _rat_json(self.val)}


Contract = Contract | HuberCoef


@dataclass(frozen=True)
class AR1:
    """First-order autoregressive time series ``X_t = phi * X_{t-1} + eps_t``."""

    n: int
    phi: RatLike
    eps: Expr

    def to_json(self) -> dict[str, Any]:
        return {"kind": "ar1", "n": _nat_json(self.n), "phi": _rat_json(self.phi), "eps": self.eps.to_json()}


@dataclass(frozen=True)
class SurvivalCox:
    """Right-censored Cox proportional-hazards survival design."""

    n: int
    xs: list[Expr] | tuple[Expr, ...]
    beta0: RatLike
    beta: list[RatLike] | tuple[RatLike, ...]
    e_censor: Expr

    def to_json(self) -> dict[str, Any]:
        return {
            "kind": "survival_cox",
            "n": _nat_json(self.n),
            "xs": [e.to_json() for e in self.xs],
            "beta0": _rat_json(self.beta0),
            "beta": [_rat_json(b) for b in self.beta],
            "e_censor": self.e_censor.to_json(),
        }


@dataclass(frozen=True)
class MultinomialLogit:
    """Multinomial logistic model with baseline ``eta_0 = 0`` and ``K - 1`` linear predictors."""

    n: int
    xs: list[Expr] | tuple[Expr, ...]
    etas: list[Expr] | tuple[Expr, ...]

    def to_json(self) -> dict[str, Any]:
        return {
            "kind": "multinomial_logit",
            "n": _nat_json(self.n),
            "xs": [e.to_json() for e in self.xs],
            "etas": [e.to_json() for e in self.etas],
        }


@dataclass(frozen=True)
class WeightedCovShift:
    """Covariate-shift conformal design with training covariates ``e_x`` and likelihood ratio ``e_w``."""

    n: int
    e_x: Expr
    e_w: Expr

    def to_json(self) -> dict[str, Any]:
        return {
            "kind": "weighted_cov_shift",
            "n": _nat_json(self.n),
            "e_x": self.e_x.to_json(),
            "e_w": self.e_w.to_json(),
        }


@dataclass(frozen=True)
class Stationary:
    """Causal ``L^2``-stationarity of an AR(1) time series (``|phi| < 1`` and ``eps in L^2``)."""

    def to_json(self) -> dict[str, Any]:
        return {"kind": "stationary"}


@dataclass(frozen=True)
class IndepCensoring:
    """Non-informative censoring ``C ⊥ T | X`` in a Cox PH design (event time
    ``T = E exp(-eta)`` with ``E ~ Exp(1)`` under the reserved draw ID ``cox.t``), ``C >= 0`` a.s.,
    and a uniformly bounded log-hazard."""

    def to_json(self) -> dict[str, Any]:
        return {"kind": "indep_censoring"}


@dataclass(frozen=True)
class WeightedExchangeable:
    """Positive integrable likelihood-ratio weight ``w(X) > 0, w in L^1``."""

    def to_json(self) -> dict[str, Any]:
        return {"kind": "weighted_exchangeable"}


DGP = DGP | AR1 | SurvivalCox | MultinomialLogit | WeightedCovShift
Contract = Contract | Stationary | IndepCensoring | WeightedExchangeable


@dataclass(frozen=True)
class CondIndep:
    """Conditional independence ``A ⊥ B | C`` of the vectors of row expressions ``a``, ``b``
    given ``c`` (Lean ``DGPType.Model.ExprCondIndep``: Mathlib's ``CondIndepFun`` for the joint
    law of ``(C, A, B)``). IDs mean the same variables as in the DGP."""

    a: list[Expr] | tuple[Expr, ...]
    b: list[Expr] | tuple[Expr, ...]
    c: list[Expr] | tuple[Expr, ...] = ()

    def to_json(self) -> dict[str, Any]:
        return {
            "kind": "cond_indep",
            "as": [e.to_json() for e in self.a],
            "bs": [e.to_json() for e in self.b],
            "cs": [e.to_json() for e in self.c],
        }


@dataclass(frozen=True)
class MeanIndep:
    """Mean independence ``E[e | C] = m`` a.s. for the vector ``C`` of the values of ``c``
    (Lean ``DGPType.Model.ExprMeanIndep``: Mathlib's conditional expectation). With ``m = 0``
    and ``c = [x]`` this is the regression exogeneity condition ``E[u | x] = 0``."""

    e: Expr
    c: list[Expr] | tuple[Expr, ...]
    m: RatLike = 0

    def to_json(self) -> dict[str, Any]:
        return {
            "kind": "mean_indep",
            "e": self.e.to_json(),
            "cs": [x.to_json() for x in self.c],
            "m": _rat_json(self.m),
        }


@dataclass(frozen=True)
class ClusterCondIndep:
    """Within every cluster, the rows ``(x, y)`` are mutually conditionally independent given the
    values of the cluster-level expressions ``c`` (Lean ``DGPType.Model.DgpClusterCondIndep``:
    Mathlib's ``iCondIndepFun`` for the joint law of the values of ``c`` and the rows). ``c``
    should read only draws shared within a cluster, e.g. a random intercept."""

    c: list[Expr] | tuple[Expr, ...]

    def to_json(self) -> dict[str, Any]:
        return {"kind": "cluster_cond_indep", "cs": [x.to_json() for x in self.c]}


@dataclass(frozen=True)
class NonDegenerate:
    """The primary expression is non-degenerate: its law is not a point mass."""

    def to_json(self) -> dict[str, Any]:
        return {"kind": "non_degenerate"}


@dataclass(frozen=True)
class Correlated:
    """``a, b ∈ L²`` and ``Cov(a, b) ≠ 0`` (e.g. instrument relevance ``Cov(Z, X) ≠ 0``)."""

    a: Expr
    b: Expr

    def to_json(self) -> dict[str, Any]:
        return {"kind": "correlated", "a": self.a.to_json(), "b": self.b.to_json()}


@dataclass(frozen=True)
class FullRankDesign:
    """The regressors ``1, x_1, ..., x_K`` of a ``LinearVec``/``GlmVec`` design are affinely
    independent a.s. (no non-trivial affine combination is a.s. constant)."""

    def to_json(self) -> dict[str, Any]:
        return {"kind": "full_rank_design"}


@dataclass(frozen=True)
class SubGaussian:
    """``e - E[e]`` is sub-Gaussian with variance proxy ``c``: ``E[exp(t(e - E e))] ≤ exp(c t² / 2)``
    for all ``t`` (Lean ``HasSubgaussianMGF``)."""

    c: RatLike

    def to_json(self) -> dict[str, Any]:
        return {"kind": "sub_gaussian", "c": _rat_json(self.c)}


@dataclass(frozen=True)
class NoAtoms:
    """The law of the primary expression has no atoms: ``P(e = c) = 0`` for every ``c`` (no ties)."""

    def to_json(self) -> dict[str, Any]:
        return {"kind": "no_atoms"}


@dataclass(frozen=True)
class Lipschitz:
    """``e`` is an ``L``-Lipschitz function of the values of ``xs`` for the sup norm:
    ``|e(ω) - e(ω')| ≤ L · max_i |x_i(ω) - x_i(ω')|``."""

    e: Expr
    xs: list[Expr] | tuple[Expr, ...]
    L: RatLike

    def to_json(self) -> dict[str, Any]:
        return {"kind": "lipschitz", "e": self.e.to_json(), "xs": [x.to_json() for x in self.xs],
                "L": _rat_json(self.L)}


@dataclass(frozen=True)
class Dependent:
    """``A`` and ``B`` are *not* conditionally independent given ``C`` (the negation of
    ``CondIndep``): e.g. confounding is present, or rows sharing a random effect are dependent."""

    a: list[Expr] | tuple[Expr, ...]
    b: list[Expr] | tuple[Expr, ...]
    c: list[Expr] | tuple[Expr, ...] = ()

    def to_json(self) -> dict[str, Any]:
        return {
            "kind": "dependent",
            "as": [e.to_json() for e in self.a],
            "bs": [e.to_json() for e in self.b],
            "cs": [e.to_json() for e in self.c],
        }


Contract = (Contract | CondIndep | MeanIndep | ClusterCondIndep | NonDegenerate | Correlated
            | FullRankDesign | SubGaussian | NoAtoms | Lipschitz | Dependent)


# --------------------------------------------------------------------------- Lean binary bridge
_BUNDLED_BIN = Path(__file__).resolve().parent / "bin" / "dgptype-check"
_PARENTS = Path(__file__).resolve().parents
_SOURCE_BIN = (
    (_PARENTS[3] if len(_PARENTS) > 3 else _PARENTS[-1]) / "lean" / ".lake" / "build" / "bin" / "dgptype-check"
)


def _find_binary() -> Path:
    """Locate `dgptype-check`: the `DGPTYPE_CHECK` environment variable, then the binary bundled in a
    platform wheel, then the binary built by `lake build` in a source checkout."""
    env = os.environ.get("DGPTYPE_CHECK")
    if env:
        return Path(env)
    return _BUNDLED_BIN if _BUNDLED_BIN.is_file() else _SOURCE_BIN


DEFAULT_BIN = _find_binary()


def _not_found_error(binary: Path) -> FileNotFoundError:
    return FileNotFoundError(
        f"dgptype-check not found at {binary}. Install a platform wheel, which bundles the binary, "
        "run `lake build` in lean/ of a source checkout, or set DGPTYPE_CHECK to the binary's path."
    )


def check(dgp: DGP, contract: Contract, *, binary: str | Path | None = None) -> Verdict:
    """Invoke the Lean 4-verified executable checker on a canonical JSON AST."""
    bin_path = _find_binary() if binary is None else Path(binary)
    payload = json.dumps({"dgp": dgp.to_json(), "contract": contract.to_json()})
    try:
        proc = subprocess.run([str(bin_path)], input=payload, text=True, capture_output=True, check=False)
    except FileNotFoundError:
        raise _not_found_error(bin_path) from None
    if proc.returncode != 0:
        raise RuntimeError(f"dgptype-check failed (exit {proc.returncode}): {proc.stdout} {proc.stderr}")
    resp = json.loads(proc.stdout)
    return Verdict(resp["verdict"])


def check_batch(
    queries: Iterable[tuple[DGP, Contract]], *, binary: str | Path | None = None
) -> list[Verdict]:
    """Check multiple ``(dgp, contract)`` pairs in a single ``dgptype-check --batch`` invocation."""
    items = list(queries)
    if not items:
        return []
    bin_path = _find_binary() if binary is None else Path(binary)
    payload = "\n".join(
        json.dumps({"dgp": dgp.to_json(), "contract": contract.to_json()}, separators=(",", ":"))
        for dgp, contract in items
    ) + "\n"
    try:
        proc = subprocess.run(
            [str(bin_path), "--batch"], input=payload, text=True, capture_output=True, check=False
        )
    except FileNotFoundError:
        raise _not_found_error(bin_path) from None
    if proc.returncode != 0:
        raise RuntimeError(f"dgptype-check --batch failed (exit {proc.returncode}): {proc.stdout} {proc.stderr}")
    lines = [line for line in proc.stdout.splitlines() if line.strip()]
    if len(lines) != len(items):
        raise RuntimeError(
            f"dgptype-check --batch returned {len(lines)} lines for {len(items)} queries"
        )
    return [Verdict(json.loads(line)["verdict"]) for line in lines]


# sample.py imports the AST classes above, so it is imported last.
from .sample import (  # noqa: E402
    Sample,
    sample,
    sample_glm,
    sample_linear_vec,
    sample_two_sample,
    sample_vec,
)

__all__ = [
    "AR1", "Abs", "Add", "Bandit", "BanditOPE", "Bernoulli", "Bounded", "Categorical", "Center", "Clip",
    "ClusterCondIndep", "ClusterIndep", "ClusterLinear", "Clustered", "Component", "CondIndep", "Conj", "Const",
    "ConstantBroadcast", "Contract", "Correlated", "DEFAULT_BIN", "DGP", "Dependent", "DesignInLp", "Dist", "Draw",
    "EqualLaw", "EqualScale", "Exp", "Expr", "FullRankDesign", "GLM", "Gamma", "Gaussian", "GaussianPValues",
    "GlmFamily", "GlmVec", "HasSupport", "HuberCoef", "IID", "IIDVec", "InLp", "Ind", "IndepCensoring",
    "JointlyGaussian", "LinearClustered", "LinearVec", "Lipschitz", "Logistic", "MeanIndep", "Mul",
    "MultinomialLogit", "NamedCoef", "NamedTarget", "Ncdf", "NoAtoms", "NonDegenerate", "Normal", "NullsUniform",
    "Overlap", "PotentialOutcomes", "Prds", "PropensityModel", "RatLike", "RowExchangeable", "Sample", "ScalarDGP",
    "Scale", "Sin", "SqrtScale", "Stationary", "StudentT", "SubGaussian", "SurvivalCox", "Symmetric", "Tanh",
    "TruncNormal", "TwoSample", "Uniform", "Verdict", "WeightedCovShift", "WeightedExchangeable", "check",
    "check_batch", "sample", "sample_glm", "sample_linear_vec", "sample_two_sample", "sample_vec",
]
