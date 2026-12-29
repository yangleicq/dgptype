"""NumPy/SciPy sampler for the canonical AST.

Draws arrays from the same model as the Lean denotation `DGPType.Model`:

* A draw is identified by its key ``(id, dist)``. Every occurrence of a key in one row reads the
  same value, and distinct keys are independent.
* For row designs Lean compiles ``DGP.design`` into the draw vectors and formulas used here.
  ``Sampling.compile_joint_law`` covers ideal execution, not this numerical backend.
* Invalid ASTs (the cases where ``check`` answers ``INVALID_INPUT``) raise ``ValueError``.

Floating-point sampling is outside the Lean theorem; ``tests/test_sample.py`` checks this module
statistically against the exact laws.
"""

from __future__ import annotations

import json
import math
import subprocess
from collections.abc import Callable
from dataclasses import dataclass
from fractions import Fraction
from functools import lru_cache
from pathlib import Path
from typing import Any

import numpy as np
from scipy import special, stats

from . import DGP as DGPType
from . import (
    GLM,
    IID,
    Abs,
    Add,
    Bandit,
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
    GaussianPValues,
    GlmVec,
    IIDVec,
    Ind,
    LinearClustered,
    LinearVec,
    Logistic,
    Mul,
    Ncdf,
    Normal,
    PotentialOutcomes,
    PropensityModel,
    RatLike,
    ScalarDGP,
    Scale,
    Sin,
    SqrtScale,
    StudentT,
    Tanh,
    TruncNormal,
    TwoSample,
    Uniform,
    _find_binary,
    _nat_json,
    _not_found_error,
)
from . import Dist as DistType
from . import Expr as ExprType

_Key = tuple[str, str]


def _q(x: RatLike) -> Fraction:
    """Exact rational of a parameter, as serialised to Lean by ``_rat_json``."""
    if isinstance(x, bool):
        raise TypeError("bool is not a rational number")
    if isinstance(x, (Fraction, int, str)):
        return Fraction(x)
    return Fraction(repr(float(x)))


def _f(x: RatLike) -> float:
    return float(_q(x))


def _canon(d: DistType) -> str:
    """Canonical form of a distribution (equal iff the Lean `Dist` values are equal)."""
    return json.dumps(d.to_json(), sort_keys=True)


# --------------------------------------------------------------------------- validation
def _check_dist(d: DistType) -> None:
    match d:
        case Normal(_, sigma):
            ok = _q(sigma) > 0
        case TruncNormal(_, sigma, a, b):
            ok = _q(sigma) > 0 and _q(a) < _q(b)
        case StudentT(nu):
            ok = _q(nu) > 0
        case Uniform(a, b):
            ok = _q(a) < _q(b)
        case Bernoulli(p):
            ok = 0 <= _q(p) <= 1
        case Gamma(k):
            ok = _q(k) > 0
        case Categorical(probs):
            ps = [_q(p) for p in probs]
            ok = len(ps) > 0 and all(p >= 0 for p in ps) and sum(ps) == 1
        case _:
            raise TypeError(f"not a distribution: {d!r}")
    if not ok:
        raise ValueError(f"ill-formed distribution {d!r}")


def _decls(e: ExprType) -> list[tuple[str, DistType]]:
    """Draw declarations of an expression (``Expr.drawDecls``), checking well-formedness."""
    match e:
        case Draw(id_, d):
            _check_dist(d)
            return [(id_, d)]
        case Const(_):
            return []
        case Add(e1, e2) | Mul(e1, e2):
            return _decls(e1) + _decls(e2)
        case Scale(_, e1) | Logistic(e1) | Tanh(e1) | Exp(e1) | Abs(e1) | Ncdf(e1) | Sin(e1) | Ind(e1, _) | Center(e1):
            return _decls(e1)
        case Clip(e1, a, b):
            if _q(a) > _q(b):
                raise ValueError(f"Clip bounds a={a} > b={b}")
            return _decls(e1)
        case SqrtScale(c, e1):
            if _q(c) < 0:
                raise ValueError(f"SqrtScale constant c={c} < 0")
            return _decls(e1)
        case _:
            raise TypeError(f"not an expression: {e!r}")


def _ids(e: ExprType) -> list[str]:
    return [id_ for id_, _ in _decls(e)]


def _check_consistent(decls: list[tuple[str, DistType]]) -> None:
    seen: dict[str, str] = {}
    for id_, d in decls:
        c = _canon(d)
        if seen.setdefault(id_, c) != c:
            raise ValueError(f"draw id {id_!r} is declared with two different distributions")


# --------------------------------------------------------------------------- primitives
def _draw(d: DistType, rng: np.random.Generator, size: int) -> np.ndarray:
    match d:
        case Normal(mu, sigma):
            return rng.normal(_f(mu), _f(sigma), size)
        case TruncNormal(mu, sigma, a, b):
            m, s = _f(mu), _f(sigma)
            return stats.truncnorm.rvs((_f(a) - m) / s, (_f(b) - m) / s, loc=m, scale=s, size=size,
                                       random_state=rng)
        case StudentT(nu):
            return rng.standard_t(_f(nu), size)
        case Uniform(a, b):
            return rng.uniform(_f(a), _f(b), size)
        case Bernoulli(p):
            return (rng.random(size) < _f(p)).astype(float)
        case Gamma(k):
            return rng.gamma(_f(k), 1.0, size)
        case Categorical(probs):
            p = np.array([_f(x) for x in probs])
            return rng.choice(len(p), size=size, p=p / p.sum()).astype(float)
    raise TypeError(f"not a distribution: {d!r}")


# --------------------------------------------------------------------------- exact means & evaluation
_Lookup = Callable[[str, DistType], np.ndarray]


def _exact_dist_mean(d: DistType) -> float | None:
    """Exact closed-form population mean of a primitive distribution, or ``None`` if undefined."""
    match d:
        case Normal(mu, _):
            return _f(mu)
        case TruncNormal(mu, sigma, a, b):
            m, s = _f(mu), _f(sigma)
            return float(stats.truncnorm.mean((_f(a) - m) / s, (_f(b) - m) / s, loc=m, scale=s))
        case StudentT(nu):
            return 0.0 if _q(nu) > 1 else None
        case Uniform(a, b):
            return float((_q(a) + _q(b)) / 2)
        case Bernoulli(p):
            return _f(p)
        case Gamma(k):
            return _f(k)
        case Categorical(probs):
            return float(sum(i * _q(p) for i, p in enumerate(probs)))
    return None


def _affine_normal_terms(e: ExprType) -> tuple[float, dict[str, tuple[float, float, float]]] | None:
    """If ``e`` is an affine combination of Normal draws, return ``(shift, {id: (coef, mu, sigma)})``."""
    match e:
        case Const(c):
            return _f(c), {}
        case Draw(id_, Normal(mu, sigma)):
            return 0.0, {id_: (1.0, _f(mu), _f(sigma))}
        case Add(e1, e2):
            r1, r2 = _affine_normal_terms(e1), _affine_normal_terms(e2)
            if r1 is None or r2 is None:
                return None
            c1, t1 = r1
            c2, t2 = r2
            merged = dict(t1)
            for id_, (a, mu, sig) in t2.items():
                if id_ in merged:
                    a0, mu0, sig0 = merged[id_]
                    merged[id_] = (a0 + a, mu0, sig0)
                else:
                    merged[id_] = (a, mu, sig)
            return c1 + c2, merged
        case Scale(c, e1):
            r1 = _affine_normal_terms(e1)
            if r1 is None:
                return None
            k = _f(c)
            return k * r1[0], {id_: (k * a, mu, sig) for id_, (a, mu, sig) in r1[1].items()}
        case SqrtScale(c, e1):
            r1 = _affine_normal_terms(e1)
            if r1 is None:
                return None
            k = math.sqrt(_f(c))
            return k * r1[0], {id_: (k * a, mu, sig) for id_, (a, mu, sig) in r1[1].items()}
        case Center(e1):
            r1 = _affine_normal_terms(e1)
            if r1 is None:
                return None
            mean = r1[0] + sum(a * mu for a, mu, _ in r1[1].values())
            return r1[0] - mean, dict(r1[1])
    return None


def exact_mean(e: ExprType) -> float | None:
    """Exact closed-form population mean of ``e`` when supported, else ``None``."""
    match e:
        case Const(c):
            return _f(c)
        case Draw(_, d):
            return _exact_dist_mean(d)
        case Add(e1, e2):
            m1, m2 = exact_mean(e1), exact_mean(e2)
            return None if (m1 is None or m2 is None) else m1 + m2
        case Scale(c, e1):
            m1 = exact_mean(e1)
            return None if m1 is None else _f(c) * m1
        case SqrtScale(c, e1):
            m1 = exact_mean(e1)
            return None if m1 is None else math.sqrt(_f(c)) * m1
        case Mul(e1, e2):
            if not set(_ids(e1)).isdisjoint(set(_ids(e2))):
                return None
            m1, m2 = exact_mean(e1), exact_mean(e2)
            return None if (m1 is None or m2 is None) else m1 * m2
        case Exp(e1):
            aff = _affine_normal_terms(e1)
            if aff is None:
                return None
            c0, terms = aff
            m = c0 + sum(a * mu for a, mu, _ in terms.values())
            v = sum((a * sig) ** 2 for a, _, sig in terms.values())
            return math.exp(m + 0.5 * v)
        case Center(e1):
            return 0.0 if exact_mean(e1) is not None else None
    return None


def _eval(e: ExprType, look: _Lookup, *, allow_approx_center: bool = False) -> np.ndarray:
    match e:
        case Draw(id_, d):
            return look(id_, d)
        case Const(c):
            return np.asarray(_f(c))
        case Add(e1, e2):
            return _eval(e1, look, allow_approx_center=allow_approx_center) + _eval(
                e2, look, allow_approx_center=allow_approx_center
            )
        case Scale(c, e1):
            return _f(c) * _eval(e1, look, allow_approx_center=allow_approx_center)
        case Mul(e1, e2):
            return _eval(e1, look, allow_approx_center=allow_approx_center) * _eval(
                e2, look, allow_approx_center=allow_approx_center
            )
        case Logistic(e1):
            return special.expit(_eval(e1, look, allow_approx_center=allow_approx_center))
        case Clip(e1, a, b):
            return np.maximum(_f(a), np.minimum(_f(b), _eval(e1, look, allow_approx_center=allow_approx_center)))
        case Tanh(e1):
            return np.tanh(_eval(e1, look, allow_approx_center=allow_approx_center))
        case Exp(e1):
            return np.exp(_eval(e1, look, allow_approx_center=allow_approx_center))
        case SqrtScale(c, e1):
            return math.sqrt(_f(c)) * _eval(e1, look, allow_approx_center=allow_approx_center)
        case Abs(e1):
            return np.abs(_eval(e1, look, allow_approx_center=allow_approx_center))
        case Ncdf(e1):
            return special.ndtr(_eval(e1, look, allow_approx_center=allow_approx_center))
        case Sin(e1):
            return np.sin(_eval(e1, look, allow_approx_center=allow_approx_center))
        case Ind(e1, c):
            return (_eval(e1, look, allow_approx_center=allow_approx_center) > _f(c)).astype(float)
        case Center(e1):
            pop_mean = exact_mean(e1)
            if pop_mean is None:
                if not allow_approx_center:
                    raise NotImplementedError(
                        f"Center({e1!r}) has no exact closed-form mean in the sampler; "
                        "pass allow_approx_center=True for approximate Monte Carlo centering"
                    )
                mc_rng = np.random.default_rng(0x5EED_C3E7)
                mc_cache: dict[_Key, np.ndarray] = {}

                def mc_look(id_: str, d: DistType) -> np.ndarray:
                    key = (id_, _canon(d))
                    if key not in mc_cache:
                        mc_cache[key] = _draw(d, mc_rng, 200_000)
                    return mc_cache[key]

                pop_mean = float(np.mean(_eval(e1, mc_look, allow_approx_center=True)))
            return _eval(e1, look, allow_approx_center=allow_approx_center) - pop_mean
    raise TypeError(f"not an expression: {e!r}")


@dataclass(frozen=True)
class Sample:
    """One dataset: row ``i`` lies in cluster ``cluster[i]`` and has observables ``(x[i], y[i])``.

    ``y`` is ``0`` for designs without a response (``IID``, ``Clustered``, ``ConstantBroadcast``,
    ``ScalarDGP``); for ``PropensityModel`` it is the propensity ``e_prop``.
    """

    cluster: np.ndarray
    x: np.ndarray
    y: np.ndarray


@dataclass(frozen=True)
class _Plan:
    groups: int
    sizes: list[int]
    draws: list[tuple[Draw, str]]
    x: ExprType
    y: ExprType


_DISTRIBUTIONS = {
    "normal": Normal, "trunc_normal": TruncNormal, "student_t": StudentT,
    "uniform": Uniform, "bernoulli": Bernoulli, "gamma": Gamma, "categorical": Categorical,
}
_OPERATIONS = {
    "const": Const, "add": Add, "scale": Scale, "mul": Mul, "logistic": Logistic, "clip": Clip,
    "tanh": Tanh, "exp": Exp, "sqrt_scale": SqrtScale, "abs": Abs, "ncdf": Ncdf, "sin": Sin,
    "ind": Ind, "center": Center,
}


@lru_cache(maxsize=256)
def _compile_plan(binary: Path, payload: str) -> _Plan:
    """Cache instructions, never samples. Serialized keys track mutable size/ID lists."""
    try:
        proc = subprocess.run([str(binary), "--sample-plan"], input=payload, text=True, capture_output=True)
    except FileNotFoundError:
        raise _not_found_error(binary) from None
    if proc.returncode == 1:
        raise ValueError(proc.stderr.strip())
    if proc.returncode:
        raise RuntimeError(f"dgptype-check --sample-plan failed (exit {proc.returncode}): {proc.stderr}")
    plan = json.loads(proc.stdout)
    bindings = {}
    draws = []
    for name, (kind, *params), op in plan["draws"]:
        draw = Draw(name, _DISTRIBUTIONS[kind](*params))
        bindings[name] = draw
        draws.append((draw, op))

    def expr(node: list[Any]) -> ExprType:
        kind, *args = node
        if kind == "draw":
            return bindings[args[0]]
        # A generator would consume a second stack frame per AST level.
        values = []
        for a in args:
            values.append(expr(a) if isinstance(a, list) else Fraction(a))
        return _OPERATIONS[kind](*values)

    return _Plan(plan["groups"], plan["sizes"], draws, expr(plan["x"]), expr(plan["y"]))


def _diagnose_invalid_plan(q: DGPType) -> None:
    """Recover Python-level details only after the plan compiler rejects a design."""
    if isinstance(q, (IID, PotentialOutcomes, GLM, BanditOPE)):
        if q.n < 1:
            raise ValueError(f"{type(q).__name__} needs n >= 1")
    elif isinstance(q, (Clustered, ConstantBroadcast, LinearClustered)):
        if q.G < 1 or q.m < 1:
            raise ValueError(f"{type(q).__name__} needs G, m >= 1")
        if isinstance(q, ConstantBroadcast):
            _check_dist(q.dist)
    elif isinstance(q, ClusterLinear) and (not len(q.sizes) or min(q.sizes) < 1):
        raise ValueError("ClusterLinear needs a non-empty list of sizes >= 1")
    _check_consistent([d for e in vars(q).values() if isinstance(e, ExprType) for d in _decls(e)])


def sample(
    q: DGPType,
    rng: np.random.Generator,
    n: int | None = None,
    *,
    allow_approx_center: bool = False,
) -> Sample:
    """Draw one dataset from ``q``.

    Row designs (``IID``, ``Clustered``, ``ConstantBroadcast``, ``LinearClustered``,
    ``ClusterLinear``, ``PotentialOutcomes``, ``GLM``, ``BanditOPE``) fix their own size. ``GLM``
    has rows ``(e_x, e_eta)`` and ``BanditOPE`` rows ``(e_prop, e_reward)``, as in ``DGP.design``.
    ``ScalarDGP`` and ``PropensityModel`` describe a single
    observation and need ``n`` independent copies.

    ``Center(e)`` subtracts the exact closed-form population mean via ``exact_mean(e)``; if ``e``
    has no exact closed-form mean in the sampler, ``NotImplementedError`` is raised unless
    ``allow_approx_center=True`` is explicitly passed.
    """
    if isinstance(q, Bandit):
        if n is not None:
            raise ValueError("Bandit fixes its own size; do not pass n")
        return sample_bandit(q, rng)
    if isinstance(q, (ScalarDGP, PropensityModel)):
        if n is not None:
            n = _nat_json(n)
        if n is None or n < 1:
            raise ValueError(f"{type(q).__name__} has no row design; pass n >= 1 independent copies")
        exprs = [q.expr] if isinstance(q, ScalarDGP) else [q.e_x, q.e_prop]
        rows = _rows(exprs, n, rng, allow_approx_center=allow_approx_center)
        return Sample(np.arange(n), rows[:, 0], np.zeros(n) if isinstance(q, ScalarDGP) else rows[:, 1])
    if n is not None:
        raise ValueError(f"{type(q).__name__} fixes its own size; do not pass n")
    if not isinstance(q, (IID, Clustered, ConstantBroadcast, LinearClustered, ClusterLinear,
                          PotentialOutcomes, GLM, BanditOPE)):
        raise TypeError(f"not a DGP: {q!r}")

    payload = json.dumps(q.to_json(), separators=(",", ":"))
    try:
        plan = _compile_plan(_find_binary(), payload)
    except ValueError:
        _diagnose_invalid_plan(q)
        raise
    repeats = plan.sizes[0] if len(plan.sizes) == 1 else plan.sizes
    cl = np.repeat(np.arange(plan.groups), repeats)
    vectors = {}
    for draw, op in plan.draws:
        if op == "direct":
            values = _draw(draw.dist, rng, cl.size)
        elif op == "gather":
            values = _draw(draw.dist, rng, plan.groups)[cl]
        elif op == "broadcast":
            values = np.broadcast_to(_draw(draw.dist, rng, 1), cl.shape)
        else:
            raise ValueError(f"unknown sampling instruction: {op}")
        vectors[draw.id] = values

    def look(id_: str, _: DistType) -> np.ndarray:
        return vectors[id_]

    def output(e: ExprType) -> np.ndarray:
        values = _eval(e, look, allow_approx_center=allow_approx_center)
        return np.broadcast_to(values, cl.shape).astype(float)

    return Sample(cl, output(plan.x), output(plan.y))


# --------------------------------------------------------------------------- tabular bandit
@dataclass(frozen=True)
class BanditSample:
    """``n`` i.i.d. rounds of a tabular ``Bandit`` (mirrors ``banditIpw`` in ``Model/Basic.lean``).

    ``reward`` is the conditional mean ``m[C][A]`` (no reward noise is simulated: the Lean target
    is the IPW expectation of ``m``); ``logging_propensity = mu(A|C)``, ``target_prob = pi(A|C)``
    and ``ipw = pi(A|C) / mu(A|C) * m[C][A]`` (``0`` where ``mu(A|C) = 0``).
    """

    context: np.ndarray
    action: np.ndarray
    logging_propensity: np.ndarray
    target_prob: np.ndarray
    reward: np.ndarray
    ipw: np.ndarray


def _bandit_tables(
    q: Bandit,
) -> tuple[list[Fraction], list[list[Fraction]], list[list[Fraction]], list[list[Fraction]]]:
    """Validate ``q`` exactly as ``Bandit.wf`` (Checker.lean) and return exact tables."""
    if _nat_json(q.n) < 1:
        raise ValueError("Bandit needs n >= 1")

    def vec(xs: object) -> list[Fraction]:
        v = [_q(x) for x in xs]  # type: ignore[attr-defined]
        return v

    def prob_vec(v: list[Fraction]) -> bool:
        return len(v) > 0 and all(p >= 0 for p in v) and sum(v) == 1

    pc = vec(q.context_probs)
    mu = [vec(r) for r in q.logging]
    pi = [vec(r) for r in q.target]
    m = [vec(r) for r in q.reward_means]
    C = len(pc)
    if not prob_vec(pc):
        raise ValueError("context_probs is not a probability vector")
    if not (len(mu) == len(pi) == len(m) == C):
        raise ValueError("logging/target/reward_means need one row per context")
    K = len(mu[0])
    if not all(len(r) == K for r in mu + pi + m):
        raise ValueError("all rows must have K entries")
    if not all(prob_vec(r) for r in mu + pi):
        raise ValueError("logging/target rows must be probability vectors")
    return pc, mu, pi, m


def bandit_policy_value(q: Bandit) -> Fraction:
    """Exact ``sum_c q_c sum_a pi[c][a] m[c][a]`` (the value the checker certifies)."""
    pc, _, pi, m = _bandit_tables(q)
    # _bandit_tables checks that pi[c] and m[c] have one entry per action
    return sum((pc[c] * sum(p * r for p, r in zip(pi[c], m[c], strict=True)) for c in range(len(pc))), Fraction(0))


def sample_bandit(q: Bandit, rng: np.random.Generator) -> BanditSample:
    """Draw ``q.n`` rounds: context ``C ~ Categorical(context_probs)``, action ``A | C=c ~
    Categorical(logging[c])`` (an independent coordinate per context, as in the Lean model)."""
    pc, mu, pi, m = _bandit_tables(q)
    n, K = q.n, len(mu[0])
    ctx = rng.choice(len(pc), size=n, p=np.array([float(p) for p in pc]))
    mu_a = np.array([[float(x) for x in r] for r in mu])
    pi_a = np.array([[float(x) for x in r] for r in pi])
    m_a = np.array([[float(x) for x in r] for r in m])
    u = rng.random(n)
    cum = np.cumsum(mu_a, axis=1)
    act = np.minimum((u[:, None] >= cum[ctx]).sum(axis=1), K - 1)
    lp, tp, rw = mu_a[ctx, act], pi_a[ctx, act], m_a[ctx, act]
    ipw = np.divide(tp, lp, out=np.zeros(n), where=lp > 0) * rw
    return BanditSample(ctx, act, lp, tp, rw, ipw)
def _pv_validate(q: GaussianPValues) -> list[int]:
    """``pvValid`` of the Lean checker (``DGP.valid`` of ``gaussianPValues``)."""
    rho = _q(q.rho)
    sizes = [_nat_json(b) for b in q.block_sizes]
    m = _nat_json(q.m)
    if m < 1:
        raise ValueError(f"GaussianPValues: m={q.m} must be >= 1")
    if len(q.mu) != m:
        raise ValueError(f"GaussianPValues: len(mu)={len(q.mu)} != m={q.m}")
    if any(b < 1 for b in sizes) or sum(sizes) != m:
        raise ValueError("GaussianPValues: block sizes must be >= 1 and sum to m")
    if not rho < 1:
        raise ValueError("GaussianPValues: rho must be < 1")
    if not rho >= 0 and not (rho > -1 and all(1 + (b - 1) * rho >= 0 for b in sizes)):
        raise ValueError("GaussianPValues: the block correlation matrix is not positive semi-definite")
    return sizes


def sample_pvalues(q: GaussianPValues, rng: np.random.Generator, reps: int) -> np.ndarray:
    """``reps`` independent replicates of the p-value vector of ``q``, shape ``(reps, m)``.

    Mirrors the Lean denotation (``pvZ`` / ``pvP`` in ``Checker.lean``): ``p_i = 1 - Phi(z_i)`` with
    ``z_i = mu_i + sqrt(rho) f_b + sqrt(1 - rho) e_i`` for ``rho >= 0`` and
    ``z_i = mu_i + sqrt(1 - rho) e_i + (sqrt(1 + (b - 1) rho) - sqrt(1 - rho)) mean_block(e)`` for ``rho < 0``.
    """
    reps = _nat_json(reps)
    sizes = _pv_validate(q)
    rho = _f(q.rho)
    e = rng.standard_normal((reps, q.m))
    z = np.empty((reps, q.m))
    start = 0
    for b in sizes:
        blk = e[:, start:start + b]
        if rho >= 0:
            f = rng.standard_normal((reps, 1))
            z[:, start:start + b] = math.sqrt(rho) * f + math.sqrt(1 - rho) * blk
        else:
            z[:, start:start + b] = (math.sqrt(1 - rho) * blk
                                     + (math.sqrt(1 + (b - 1) * rho) - math.sqrt(1 - rho))
                                     * blk.mean(axis=1, keepdims=True))
        start += b
    z += np.asarray([_f(x) for x in q.mu])
    return special.ndtr(-z)  # 1 - Phi(z), numerically stable in the upper tail
def _rows(
    exprs: list[ExprType],
    n: int,
    rng: np.random.Generator,
    *,
    allow_approx_center: bool = False,
) -> np.ndarray:
    """`n` i.i.d. rows; draws with the same ``(id, dist)`` are shared within a row."""
    _check_consistent([d for e in exprs for d in _decls(e)])
    cache: dict[_Key, np.ndarray] = {}

    def look(id_: str, d: DistType) -> np.ndarray:
        key = (id_, _canon(d))
        if key not in cache:
            cache[key] = _draw(d, rng, n)
        return cache[key]

    return np.column_stack(
        [np.broadcast_to(_eval(e, look, allow_approx_center=allow_approx_center), (n,)).astype(float) for e in exprs]
    )


def sample_vec(
    q: IIDVec,
    rng: np.random.Generator,
    *,
    allow_approx_center: bool = False,
) -> np.ndarray:
    """Draw one dataset from ``IIDVec``: an ``(n, k)`` array whose row ``i`` is the vector
    ``(e_0, ..., e_{k-1})`` evaluated on row-``i`` draws (rows are independent)."""
    n = _nat_json(q.n)
    if n < 1 or not q.exprs:
        raise ValueError("IIDVec needs n >= 1 and at least one component expression")
    return _rows(list(q.exprs), n, rng, allow_approx_center=allow_approx_center)


def sample_two_sample(
    q: TwoSample,
    rng: np.random.Generator,
    *,
    allow_approx_center: bool = False,
) -> tuple[np.ndarray, np.ndarray]:
    """Draw one dataset from ``TwoSample``: arm-1 values (length ``n1``) and arm-2 values (``n2``)."""
    n1, n2 = _nat_json(q.n1), _nat_json(q.n2)
    if n1 < 1 or n2 < 1:
        raise ValueError("TwoSample needs n1, n2 >= 1")
    _check_consistent(_decls(q.e1) + _decls(q.e2))  # the checker validates both arms together
    return (
        _rows([q.e1], n1, rng, allow_approx_center=allow_approx_center)[:, 0],
        _rows([q.e2], n2, rng, allow_approx_center=allow_approx_center)[:, 0],
    )
def sample_linear_vec(
    q: LinearVec,
    rng: np.random.Generator,
    *,
    allow_approx_center: bool = False,
) -> tuple[np.ndarray, np.ndarray]:
    """Draw one dataset from ``LinearVec``: ``X`` of shape ``(n, K)`` (row ``i`` is
    ``(x_1, ..., x_K)`` on row-``i`` draws) and ``y = beta0 + X beta + u`` of shape ``(n,)``.
    The regressors and ``u`` of a row share draws by ``(id, dist)`` exactly as in ``sample_vec``."""
    k = len(q.xs)
    n = _nat_json(q.n)
    if n < 1 or k < 1 or len(q.beta) != k:
        raise ValueError("LinearVec needs n >= 1, K >= 1 regressors and len(beta) == K")
    rows = _rows(list(q.xs) + [q.u], n, rng, allow_approx_center=allow_approx_center)
    x, u = rows[:, :k], rows[:, k]
    return x, _f(q.beta0) + x @ np.asarray([_f(b) for b in q.beta]) + u
def sample_glm(
    q: GlmVec,
    rng: np.random.Generator,
    *,
    allow_approx_center: bool = False,
) -> tuple[np.ndarray, np.ndarray]:
    """Draw one dataset from ``GlmVec``: an ``(n, K)`` regressor matrix and a length-``n`` response.

    Given the regressors, ``eta = beta0 + X @ beta`` and ``y`` is Bernoulli(sigmoid(eta)),
    Poisson(exp(eta)) or NB2(exp(eta), theta) (a Poisson-Gamma mixture: ``y | g ~ Poisson(exp(eta) g)``
    with ``g ~ Gamma(theta, rate theta)``, drawn as ``negative_binomial(theta, theta / (theta + mu))``)."""
    fam = q.family
    n = _nat_json(q.n)
    if n < 1 or not q.xs or len(q.beta) != len(q.xs):
        raise ValueError("GlmVec needs n >= 1, at least one regressor and one coefficient per regressor")
    if fam.kind not in ("binomial_logit", "poisson_log", "nb2_log"):
        raise ValueError(f"unknown GLM family {fam.kind!r}")
    if fam.kind == "nb2_log" and (fam.theta is None or _f(fam.theta) <= 0):
        raise ValueError("nb2_log needs theta > 0")
    x = _rows(list(q.xs), n, rng, allow_approx_center=allow_approx_center)
    eta = _f(q.beta0) + x @ np.asarray([_f(b) for b in q.beta])
    if fam.kind == "binomial_logit":
        y = rng.binomial(1, special.expit(eta)).astype(float)
    elif fam.kind == "poisson_log":
        y = rng.poisson(np.exp(eta)).astype(float)
    else:
        theta = _f(fam.theta)  # type: ignore[arg-type]
        mu = np.exp(eta)
        y = rng.negative_binomial(theta, theta / (theta + mu)).astype(float)
    return x, y
