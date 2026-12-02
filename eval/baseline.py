"""Local-primitives-only baselines for RQ2.

Both baselines see each primitive draw in isolation: its parameter validity, its support, which
L^p spaces it lies in and whether it is bounded. Neither propagates information through the
expression tree, tracks draw IDs, or reasons about the joint structure of a design.

* ``tags``  - the per-primitive metadata approach: a composite expression inherits a property
  when every primitive in it has the property and loses it when one primitive lacks it. Designs
  are ranked on the chain i.i.d. <= exchangeable <= cluster-independent, and a named target is
  the declared coefficient. Simple, but neither certification nor refutation is sound.
* ``local`` - the sound restriction of the same information: it decides a contract only when the
  primary expression is a single primitive (or the design guarantees the structure by its
  constructor) and answers UNKNOWN for every composite.
"""

from __future__ import annotations

from fractions import Fraction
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
# BEGIN t1cat
from dgptype import Bandit, Categorical
# END t1cat

C, U, R, I = "CERTIFIED", "UNKNOWN", "REFUTED", "INVALID_INPUT"
INF = float("inf")


def _q(x: Any) -> Fraction:
    return x if isinstance(x, Fraction) else Fraction(x)


# --------------------------------------------------------------------------- primitive facts
def dist_ok(d: Any) -> bool:
    match d:
        case Normal(_, s):
            return _q(s) > 0
        case TruncNormal(_, s, a, b):
            return _q(s) > 0 and _q(a) < _q(b)
        case StudentT(nu):
            return _q(nu) > 0
        case Uniform(a, b):
            return _q(a) < _q(b)
        case Bernoulli(p):
            return 0 <= _q(p) <= 1
        case Gamma(k):
            return _q(k) > 0
        # BEGIN t1cat
        case Categorical(probs):
            ps = [_q(p) for p in probs]
            return len(ps) > 0 and all(p >= 0 for p in ps) and sum(ps) == 1
        # END t1cat
    raise TypeError(d)


def dist_support(d: Any) -> tuple[float, float]:
    match d:
        case TruncNormal(_, _, a, b) | Uniform(a, b):
            return float(a), float(b)
        case Bernoulli(p):
            p = _q(p)
            return (0.0 if p < 1 else 1.0), (1.0 if p > 0 else 0.0)
        case Gamma(_):
            return 0.0, INF
        # BEGIN t1cat
        case Categorical(probs):
            pos = [i for i, p in enumerate(probs) if _q(p) > 0]
            return (float(min(pos)), float(max(pos))) if pos else (0.0, 0.0)
        # END t1cat
    return -INF, INF


def dist_in_lp(d: Any, p: Fraction) -> bool:
    return _q(d.nu) > p if isinstance(d, StudentT) else True


def dist_bounded(d: Any) -> bool:
    # BEGIN t1cat
    if isinstance(d, Categorical):
        return True
    # END t1cat
    return isinstance(d, (TruncNormal, Uniform, Bernoulli))


def leaves(e: Any) -> list[Any]:
    """Primitive draws and constants of an expression, in order."""
    match e:
        case Draw() | Const():
            return [e]
        case Add(e1, e2) | Mul(e1, e2):
            return leaves(e1) + leaves(e2)
        case Scale(_, e1) | SqrtScale(_, e1) | Logistic(e1) | Tanh(e1) | Exp(e1) | Clip(e1, _, _):
            return leaves(e1)
    raise TypeError(e)


def local_params_ok(e: Any) -> bool:
    """Per-node parameter checks (no draw-ID consistency: that needs the whole tree)."""
    match e:
        case Draw(_, d):
            return dist_ok(d)
        case Const():
            return True
        case Add(e1, e2) | Mul(e1, e2):
            return local_params_ok(e1) and local_params_ok(e2)
        case SqrtScale(c, e1):
            return _q(c) >= 0 and local_params_ok(e1)
        case Clip(e1, a, b):
            return _q(a) <= _q(b) and local_params_ok(e1)
        case Scale(_, e1) | Logistic(e1) | Tanh(e1) | Exp(e1):
            return local_params_ok(e1)
    raise TypeError(e)


def leaf_verdict(leaf: Any, c: Any) -> str:
    if isinstance(leaf, Const):
        v = float(leaf.c)
        if isinstance(c, HasSupport):
            return C if float(c.lo) <= v <= float(c.hi) else R
        return C
    d = leaf.dist
    match c:
        case HasSupport(lo, hi):
            a, b = dist_support(d)
            return C if float(lo) <= a and b <= float(hi) else R
        case InLp(p):
            return C if dist_in_lp(d, _q(p)) else R
        case Bounded():
            return C if dist_bounded(d) else R
    raise TypeError(c)


# --------------------------------------------------------------------------- designs
def primary(q: Any) -> Any | None:
    match q:
        case ScalarDGP(e) | IID(_, e):
            return e
        case PropensityModel(_, e):
            return e
    return None


def exprs(q: Any) -> list[Any]:
    match q:
        case ScalarDGP(e) | IID(_, e):
            return [e]
        case PropensityModel(a, b) | Clustered(_, _, _, a, b):
            return [a, b]
        case ConstantBroadcast(_, _, d):
            return [Draw("coin", d)]
        case LinearClustered(_, _, _, _, _, a, b, c):
            return [a, b, c]
        case ClusterLinear(_, _, _, _, x, u):
            return [x, u]
    raise TypeError(q)


def n_clusters(q: Any) -> int | None:
    match q:
        case IID(n, _):
            return n
        case Clustered(G=G) | ConstantBroadcast(G=G) | LinearClustered(G=G):
            return G
        case ClusterLinear(sizes=sizes):
            return len(sizes)
    return None


def _and(vs: list[str]) -> str:
    if all(v == C for v in vs):
        return C
    return R if R in vs else U


def _conj(v1: str, v2: str) -> str:
    if v1 == C and v2 == C:
        return C
    return R if R in (v1, v2) else U

# BEGIN t1sym
from dgptype import GaussianPValues, NullsUniform, Symmetric  # noqa: E402  (Tier 1: t1sym, t1pv)
# BEGIN t2prds
from dgptype import Prds  # noqa: E402  (Tier 2: t2prds)
# END t2prds


def _sym_center(e: Any) -> Fraction | None:
    """Centre of symmetry of a single primitive (``None`` when it is not symmetric)."""
    if isinstance(e, Const):
        return _q(e.c)
    match e.dist:
        case Normal(mu, _):
            return _q(mu)
        case TruncNormal(mu, _, a, b):
            return _q(mu) if _q(a) + _q(b) == 2 * _q(mu) else None
        case StudentT():
            return Fraction(0)
        case Uniform(a, b):
            return (_q(a) + _q(b)) / 2
        case Bernoulli(p):
            return Fraction(1, 2) if _q(p) == Fraction(1, 2) else None
    return None


def _sym_local(q: Any, c: Any) -> str:
    """Sound local rule: only a single primitive is decided."""
    e = primary(q)
    if isinstance(e, (Draw, Const)):
        ctr = _sym_center(e)
        return U if ctr is None else (C if ctr == _q(c.center) else R)
    return U


def _sym_tags(q: Any, c: Any) -> str:
    """Tag conjunction: every primitive symmetric about the claimed centre."""
    e = primary(q)
    if e is None:
        return U
    ctrs = [_sym_center(leaf) for leaf in leaves(e)]
    return C if all(x == _q(c.center) for x in ctrs) else U
# END t1sym


# BEGIN t1pv
def _pv_baseline(q: GaussianPValues) -> str:
    """Neither baseline reasons about joint Gaussian p-value structure; both only flag a malformed spec."""
    from dgptype.sample import _pv_validate

    try:
        _pv_validate(q)
    except ValueError:
        return I
    return U
# END t1pv


# BEGIN t1vec
_T1VEC_DGPS = {"IIDVec", "TwoSample"}
_T1VEC_CONTRACTS = {"Component", "Gaussian", "JointlyGaussian", "EqualLaw", "EqualScale"}
# BEGIN t2glm
_T1VEC_DGPS = _T1VEC_DGPS | {"GlmVec"}  # Tier 2 GLM rows: no local-primitive claim either
_T1VEC_CONTRACTS = _T1VEC_CONTRACTS | {"NamedCoef"}
# END t2glm


def _is_t1vec(q: Any, c: Any) -> bool:
    """Tier 1 vector/Gaussian/equal-law features are outside the local-primitive baselines
    (no per-primitive facts apply): both baselines make no claim (UNKNOWN)."""
    return type(q).__name__ in _T1VEC_DGPS or type(c).__name__ in _T1VEC_CONTRACTS


# END t1vec


# BEGIN t2reg
def _is_t2reg(q: Any, c: Any) -> bool:
    """Vector regression DGPs and coefficient contracts are outside the local-primitive baselines
    (identification needs the joint design): both baselines make no claim (UNKNOWN)."""
    return type(q).__name__ == "LinearVec" or type(c).__name__ in {"NamedCoef", "HuberCoef"}


# END t2reg


# BEGIN condindep
from dataclasses import fields, is_dataclass  # noqa: E402

from dgptype import ClusterCondIndep, CondIndep, IndepCensoring, MeanIndep  # noqa: E402


def _draw_ids(e: Any) -> set[str]:
    if isinstance(e, Draw):
        return {e.id}
    if is_dataclass(e):
        return set().union(*(_draw_ids(getattr(e, f.name)) for f in fields(e)))
    if isinstance(e, (list, tuple)):
        return set().union(*(_draw_ids(x) for x in e))
    return set()


def _dependence_baseline(c: Any, *, naive: bool) -> str | None:
    """Conditional and mean independence, within-cluster conditional independence, and Cox
    censoring have no per-primitive tag. The naive tag reads conditional independence as "the two
    sides share no draw ID", ignoring the conditioning (unsound for colliders); local checking
    makes no claim."""
    if isinstance(c, CondIndep):
        return C if naive and not (_draw_ids(c.a) & _draw_ids(c.b)) else U
    if isinstance(c, (MeanIndep, IndepCensoring, ClusterCondIndep)):
        return U
    return None
# END condindep


# BEGIN props
from dgptype import (  # noqa: E402
    Correlated,
    Dependent,
    FullRankDesign,
    Lipschitz,
    NoAtoms,
    NonDegenerate,
    SubGaussian,
)

_CONTINUOUS = (Normal, TruncNormal, StudentT, Uniform, Gamma)


def _prims(e: Any) -> list[Any]:
    """Draws and constants of any expression (generic traversal)."""
    if isinstance(e, (Draw, Const)):
        return [e]
    if is_dataclass(e):
        return [p for f in fields(e) for p in _prims(getattr(e, f.name))]
    if isinstance(e, (list, tuple)):
        return [p for x in e for p in _prims(x)]
    return []


def _subg_proxy(d: Any) -> Fraction | None:
    if isinstance(d, Normal):
        return _q(d.sigma) ** 2
    if dist_bounded(d):
        lo, hi = dist_support(d)
        return (Fraction(hi) - Fraction(lo)) ** 2 / 4
    return None


def _nondeg(d: Any) -> bool:
    if isinstance(d, Bernoulli):
        return 0 < _q(d.p) < 1
    if isinstance(d, Categorical):
        return sum(1 for p in d.probs if _q(p) > 0) >= 2
    return dist_ok(d)


def _local_subg(p: Any, c: Fraction) -> str:
    """Sound single-primitive sub-Gaussian check (Hoeffding is not tight, so it never refutes)."""
    if isinstance(p, Const):
        return C if c >= 0 else R
    d = p.dist
    if isinstance(d, Normal):
        return C if _q(d.sigma) ** 2 <= c else R
    if isinstance(d, (StudentT, Gamma)):
        return R
    prox = _subg_proxy(d)
    return C if prox is not None and prox <= c else U


def _props_baseline(q: Any, c: Any, *, naive: bool) -> str | None:
    """Per-primitive versions of the distributional contracts. Tags: a composite has the property
    iff every primitive has it (unsound: X - X, clipping, proxies ignored, hidden collinearity);
    local: decided only for a single primitive. Correlation and Lipschitz constants have no
    per-primitive tag."""
    if isinstance(c, (Correlated, Lipschitz)):
        return U
    if isinstance(c, Dependent):
        # naive tag: dependent iff the two sides share a draw ID (ignores conditioning)
        return (C if _draw_ids(c.a) & _draw_ids(c.b) else R) if naive else U
    if isinstance(c, FullRankDesign):
        xs = getattr(q, "xs", None)
        if not naive or xs is None:
            return U
        nd = all(isinstance(p, Draw) and dist_ok(p.dist) for x in xs for p in _prims(x))
        return C if nd else R
    if not isinstance(c, (NonDegenerate, NoAtoms, SubGaussian)):
        return None
    e = primary(q)
    if e is None:
        return U
    prims = _prims(e)
    if not naive and not (len(prims) == 1 and prims[0] is e):
        return U
    if not naive:
        p = prims[0]
        if isinstance(c, NonDegenerate):
            return C if isinstance(p, Draw) and _nondeg(p.dist) else R
        if isinstance(c, NoAtoms):
            return C if isinstance(p, Draw) and isinstance(p.dist, _CONTINUOUS) else R
        return _local_subg(p, _q(c.c))
    draws = [p.dist for p in prims if isinstance(p, Draw)]
    has_const = any(isinstance(p, Const) for p in prims)
    if isinstance(c, NonDegenerate):
        ok = not has_const and all(dist_ok(d) for d in draws)
    elif isinstance(c, NoAtoms):
        ok = not has_const and all(isinstance(d, _CONTINUOUS) for d in draws)
    else:
        ok = all(_subg_proxy(d) is not None for d in draws)
    return C if ok else R
# END props


def tags(q: Any, c: Any) -> str:
    """Per-primitive tag conjunction (unsound in both directions)."""
    # BEGIN condindep
    if (v := _dependence_baseline(c, naive=True)) is not None:
        return v
    # BEGIN props
    if (v := _props_baseline(q, c, naive=True)) is not None:
        return v
    # END props
    # END condindep
    # BEGIN t1cat
    if isinstance(q, Bandit):
        return U  # no per-primitive tag exists for a tabular bandit
    # END t1cat
    # BEGIN t1pv
    if isinstance(q, GaussianPValues):
        return _pv_baseline(q)
    # END t1pv
    # BEGIN t1vec
    if _is_t1vec(q, c):
        return U
    # END t1vec
    # BEGIN t2reg
    if _is_t2reg(q, c):
        return U
    # END t2reg
    if not all(local_params_ok(e) for e in exprs(q)):
        return I
    match c:
        case Conj(c1, c2):
            return _conj(tags(q, c1), tags(q, c2))
        case HasSupport() | InLp() | Bounded():
            e = primary(q)
            return U if e is None else _and([leaf_verdict(leaf, c) for leaf in leaves(e)])
        case DesignInLp(p):
            if not isinstance(q, ClusterLinear):
                return U
            return _and([leaf_verdict(leaf, InLp(p)) for leaf in leaves(q.x) + leaves(q.u)])
        case RowExchangeable():
            return C if isinstance(q, (IID, ConstantBroadcast)) else U
        case ClusterIndep(min_G):
            G = n_clusters(q)
            return U if G is None else (C if G >= min_G else R)
        # BEGIN t1sym
        case Symmetric():
            return _sym_tags(q, c)
        # END t1sym
        # BEGIN t1pv
        case NullsUniform():
            return U
        # END t1pv
        # BEGIN t2prds
        case Prds():
            return U
        # END t2prds
        case NamedTarget(name, val):
            if name != "ols_slope" or not isinstance(q, (LinearClustered, ClusterLinear)):
                return U
            return C if _q(val) == _q(q.beta1) else R
    raise TypeError(c)


def local(q: Any, c: Any) -> str:
    """Sound local checking: decide only single-primitive expressions and constructor structure."""
    # BEGIN condindep
    if (v := _dependence_baseline(c, naive=False)) is not None:
        return v
    # BEGIN props
    if (v := _props_baseline(q, c, naive=False)) is not None:
        return v
    # END props
    # END condindep
    # BEGIN t1cat
    if isinstance(q, Bandit):
        return U  # nothing local to decide: overlap and policy value need the whole table
    # END t1cat
    # BEGIN t1pv
    if isinstance(q, GaussianPValues):
        return _pv_baseline(q)
    # END t1pv
    # BEGIN t1vec
    if _is_t1vec(q, c):
        return U
    # END t1vec
    # BEGIN t2reg
    if _is_t2reg(q, c):
        return U
    # END t2reg
    if not all(local_params_ok(e) for e in exprs(q)):
        return I
    match c:
        case Conj(c1, c2):
            return _conj(local(q, c1), local(q, c2))
        case HasSupport() | InLp() | Bounded():
            e = primary(q)
            if isinstance(e, Draw) or isinstance(e, Const):
                return leaf_verdict(e, c)
            return U
        case DesignInLp(p):
            if isinstance(q, ClusterLinear) and all(isinstance(e, (Draw, Const)) for e in (q.x, q.u)):
                vs = [leaf_verdict(e, InLp(p)) for e in (q.x, q.u)]
                return _and(vs)
            return U
        case RowExchangeable():
            return C if isinstance(q, (IID, ConstantBroadcast)) else U
        case ClusterIndep(min_G):
            if isinstance(q, (IID, Clustered, LinearClustered, ClusterLinear)) and n_clusters(q) >= min_G:
                return C
            return U
        case NamedTarget():
            return U
        # BEGIN t1sym
        case Symmetric():
            return _sym_local(q, c)
        # END t1sym
        # BEGIN t1pv
        case NullsUniform():
            return U
        # END t1pv
        # BEGIN t2prds
        case Prds():
            return U
        # END t2prds
    raise TypeError(c)
