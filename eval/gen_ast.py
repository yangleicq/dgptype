"""Deterministic random generator of valid `dgptype` ASTs with an exact target node count.

Node count = number of Dist + Expr + DGP nodes (a `Draw` is 2 nodes: the draw and its Dist;
contracts and the `sizes`/`cluster_ids` lists are not counted).  `make(family, n_nodes, seed)`
returns `(dgp, contract)` with `count_nodes(dgp) == n_nodes` exactly (n_nodes >= 10).

Families
  scalar   random sum/product trees of independent draws (all six distributions, all ten
           expression kinds) wrapped in `ScalarDGP`; contract by `seed % 3`:
           InLp(4) | HasSupport(-5, 5) | Bounded.
  cluster  `ClusterLinear` designs whose error `u` is a long left-nested sum of random-intercept,
           random-slope and heteroskedastic terms; contract
           Conj(ClusterIndep(10), Conj(NamedTarget(ols_slope, beta1), DesignInLp(4))).
  nested   adversarial left-deep chains (depth ~ n_nodes/2) of Mul(e, Const | bounded draw), Scale,
           SqrtScale and Add(e, fresh draw) over an *unbounded/heavy-tailed* core (StudentT(3) for
           InLp(4), Normal for Bounded), i.e. the checker must fail at the bottom of every level;
           this exposes exponential re-checking in nested Mul/Scale.  1 in 5 seeds has a benign core.
  chain    deep chains (nesting depth ~ n_nodes) of Scale / SqrtScale / Add-with-leaf /
           Logistic / Tanh / Clip / Exp / Mul-with-Bernoulli over a single draw;
           contract by `seed % 3` as for `scalar`.

Roughly 25% of ASTs carry a "fault" (a leaf that violates the contract's hypothesis, so the verdict
is UNKNOWN/REFUTED) and ~5% carry a draw-ID type clash (verdict INVALID_INPUT); the rest are
CERTIFIED by construction.  All randomness comes from `random.Random(f"{family}|{n}|{seed}")`.
"""

from __future__ import annotations

import dataclasses
import random
import sys
from fractions import Fraction as F

from dgptype import (
    IID,
    Add,
    Bernoulli,
    Bounded,
    Clip,
    ClusterIndep,
    ClusterLinear,
    Conj,
    Const,
    DesignInLp,
    Draw,
    Exp,
    Gamma,
    HasSupport,
    InLp,
    Logistic,
    Mul,
    NamedTarget,
    Normal,
    ScalarDGP,
    Scale,
    SqrtScale,
    StudentT,
    Tanh,
    TruncNormal,
    Uniform,
)

FAMILIES = ("scalar", "cluster", "chain", "nested")
_DIST_T = (Normal, TruncNormal, StudentT, Uniform, Bernoulli, Gamma)
_EXPR_T = (Draw, Const, Add, Scale, Mul, Logistic, Clip, Tanh, Exp, SqrtScale)
_DGP_T = (ScalarDGP, ClusterLinear, IID)
_NODE_T = _DIST_T + _EXPR_T + _DGP_T


def count_nodes(obj) -> int:
    """Number of Dist/Expr/DGP nodes in an AST (iterative; safe for very deep chains)."""
    n, stack = 0, [obj]
    while stack:
        o = stack.pop()
        if isinstance(o, _NODE_T):
            n += 1
            for f in dataclasses.fields(o):
                stack.append(getattr(o, f.name))
    return n


def depth(obj) -> int:
    """Maximum nesting depth of Expr/Dist nodes (iterative)."""
    best, stack = 0, [(obj, 1)]
    while stack:
        o, d = stack.pop()
        if isinstance(o, _NODE_T):
            best = max(best, d)
            for f in dataclasses.fields(o):
                stack.append((getattr(o, f.name), d + 1))
    return best


class _Ctx:
    def __init__(self, rng: random.Random):
        self.rng = rng
        self.k = 0

    def new_id(self, prefix: str) -> str:
        self.k += 1
        return f"{prefix}{self.k}"

    def pick(self, seq):
        return seq[self.rng.randrange(len(seq))]

    def weighted(self, items):
        tot = sum(w for _, w in items)
        x = self.rng.random() * tot
        for it, w in items:
            x -= w
            if x < 0:
                return it
        return items[-1][0]

    def dist(self, bounded: bool):
        kind = self.pick(("trunc", "uniform", "bern") if bounded else
                         ("normal", "trunc", "student", "uniform", "bern", "gamma"))
        if kind == "normal":
            return Normal(self.pick((0, 0, F(1, 2), -1)), self.pick((F(1, 2), 1, F(3, 2), 2)))
        if kind == "trunc":
            b = self.pick((1, 2, 3))
            return TruncNormal(0, self.pick((F(1, 2), 1, 2)), -b, b)
        if kind == "student":
            return StudentT(self.pick((5, 6, 8, 10)))
        if kind == "uniform":
            a = self.pick((-3, -2, -1, 0))
            return Uniform(a, a + self.pick((1, 2, 3)))
        if kind == "bern":
            return Bernoulli(self.pick((F(1, 4), F(1, 3), F(1, 2), F(3, 4))))
        return Gamma(self.pick((F(1, 2), 1, 2, 3)))

    def zero_mean_dist(self):
        kind = self.pick(("normal", "trunc", "uniform", "student"))
        if kind == "normal":
            return Normal(0, self.pick((F(1, 2), 1, F(3, 2))))
        if kind == "trunc":
            b = self.pick((1, 2, 3))
            return TruncNormal(0, self.pick((F(1, 2), 1, 2)), -b, b)
        if kind == "uniform":
            b = self.pick((1, 2, 3))
            return Uniform(-b, b)
        return StudentT(self.pick((5, 6, 8)))

    def draw(self, bounded: bool, prefix: str = "d") -> Draw:
        return Draw(self.new_id(prefix), self.dist(bounded))

    def const(self):
        return self.pick((0, 1, -1, 2, F(1, 2), F(-3, 2)))

    def coef(self):
        return self.pick((F(1, 2), F(-1, 2), F(3, 2), -1, 2, F(1, 3)))


# --------------------------------------------------------------------------- scalar trees
def _gen(c: _Ctx, b: int, bounded: bool):
    """Random Expr with exactly `b` nodes.  `bounded=True` guarantees checkBounded certifies it,
    except below Logistic/Tanh/Clip/Exp wrappers, whose argument may be unbounded."""
    r = c.rng
    if b == 1:
        return Const(c.const())
    if b == 2:
        return c.draw(bounded) if r.random() < 0.9 else Scale(c.coef(), Const(c.const()))
    op = c.weighted((("add", 38), ("mul", 20), ("scale", 8), ("sqrt", 3),
                     ("logistic", 6), ("tanh", 6), ("clip", 6), ("exp", 3)))
    cb = bounded and r.random() < 0.7  # child mode below a bounded wrapper
    if op in ("add", "mul"):
        total = b - 1
        lo = 2 if total >= 4 else 1
        left = r.randint(lo, total - lo)
        l, rt = _gen(c, left, bounded), _gen(c, total - left, bounded)
        return Add(l, rt) if op == "add" else Mul(l, rt)
    if op == "scale":
        return Scale(c.coef(), _gen(c, b - 1, bounded))
    if op == "sqrt":
        return SqrtScale(c.pick((F(1, 4), F(1, 2), 2, 3)), _gen(c, b - 1, bounded))
    if op == "tanh":
        return Tanh(_gen(c, b - 1, cb))
    if op == "clip":
        lim = c.pick((1, 3, 5))
        return Clip(_gen(c, b - 1, cb), -lim, lim)
    if op == "exp":  # exp is only applied to a tanh so that the exact 3^ceil bound stays small
        return Exp(Tanh(_gen(c, b - 2, cb))) if b >= 3 else Exp(Const(0))
    # logistic: clip a large argument so sigmoidLo/Hi (3^ceil|x|) stays tractable
    if b - 1 > 3:
        return Logistic(Clip(_gen(c, b - 2, cb), -6, 6))
    return Logistic(_gen(c, b - 1, cb))


# --------------------------------------------------------------------------- faults
def _children(e):
    if isinstance(e, (Add, Mul)):
        return (("e1", e.e1, 0), ("e2", e.e2, 0))
    if isinstance(e, (Scale, SqrtScale)):
        return (("e", e.e, 1),)
    if isinstance(e, (Logistic, Clip, Tanh, Exp)):
        return (("e", e.e, 0),)
    return ()


def _is_mul_like(e) -> int:
    return 1 if isinstance(e, (Mul, Scale, SqrtScale)) else 0


def _draws(e) -> list[tuple[Draw, int]]:
    """Preorder list of (Draw, number of Mul/Scale/SqrtScale ancestors)."""
    out, stack = [], [(e, 0)]
    while stack:
        x, a = stack.pop()
        if isinstance(x, Draw):
            out.append((x, a))
            continue
        for _, ch, _w in reversed(_children(x)):
            stack.append((ch, a + _is_mul_like(x)))
    return out


def _rebuild(e, repl: dict[int, Draw], counter: list[int]):
    """Rebuild `e`, replacing the draws whose preorder index is a key of `repl`."""
    if isinstance(e, Draw):
        i = counter[0]
        counter[0] += 1
        return repl.get(i, e)
    if isinstance(e, Const):
        return e
    kw = {name: _rebuild(ch, repl, counter) for name, ch, _ in _children(e)}
    return dataclasses.replace(e, **kw)


def _apply_draw_edits(e, edits: dict[int, Draw]):
    return _rebuild(e, edits, [0])


def _fault_scalar(c: _Ctx, expr, mode: str, allow_invalid: bool):
    """Inject a contract-violating leaf (`unknown`) or a draw-ID type clash (`invalid`)."""
    ds = _draws(expr)
    if not ds:
        return expr
    if mode == "invalid":
        if len(ds) < 2:
            return expr
        i, j = c.rng.sample(range(len(ds)), 2)
        a = ds[i][0]
        other = Normal(7, 1) if a.dist != Normal(7, 1) else Normal(8, 1)
        return _apply_draw_edits(expr, {j: Draw(a.id, other)})
    eligible = [i for i, (_, anc) in enumerate(ds) if anc <= 3]
    i = c.pick(eligible) if eligible else 0
    old = ds[i][0]
    new = Draw(old.id, StudentT(3) if mode == "lp" else Normal(0, 1))
    return _apply_draw_edits(expr, {i: new})


def _fault_mode(c: _Ctx) -> str | None:
    x = c.rng.random()
    return "invalid" if x < 0.05 else "unknown" if x < 0.30 else None


# --------------------------------------------------------------------------- family: scalar
def _make_scalar(n: int, seed: int, c: _Ctx):
    kind = seed % 3
    fault = _fault_mode(c)
    if kind == 0:
        expr, contract = _gen(c, n - 1, False), InLp(4)
    elif kind == 1:
        expr, contract = Clip(_gen(c, n - 2, True), -5, 5), HasSupport(-5, 5)
    else:
        expr, contract = _gen(c, n - 1, True), Bounded()
    if fault == "unknown":
        expr = _fault_scalar(c, expr, "lp" if kind == 0 else "unb", False)
    elif fault == "invalid":
        expr = _fault_scalar(c, expr, "invalid", True)
    return ScalarDGP(expr), contract


# --------------------------------------------------------------------------- family: chain
def _make_chain(n: int, seed: int, c: _Ctx):
    kind = seed % 3
    fault = _fault_mode(c)
    bounded = kind != 0
    pure_scale = fault == "unknown" and kind == 0  # StudentT(3) core under pure Scale chain => REFUTED
    budget = n - 1 - (1 if kind == 1 else 0)
    if budget == 1:
        e = Const(1)
    else:
        core = (Draw(c.new_id("c"), StudentT(3)) if pure_scale else c.draw(bounded, "c"))
        e, cur = core, 2
        wrap_until = budget // 2  # keep the top half free of short-circuiting wrappers
        while cur < budget:
            r = budget - cur
            items = [("scale", 35), ("sqrt", 10)]
            if not pure_scale:
                items.append(("addleaf", 25) if r >= 3 else ("scale", 0))
                if bounded and r >= 3:
                    items.append(("mulbern", 8))
                if cur < wrap_until:
                    items += [("logistic", 4), ("tanh", 4), ("clip", 3)]
                    if r >= 2:
                        items.append(("exp", 2))
            op = c.weighted(items)
            if op == "scale":
                e, cur = Scale(c.pick((1, -1, F(1, 2), F(-1, 2), F(2, 3), F(-3, 4))), e), cur + 1
            elif op == "sqrt":
                e, cur = SqrtScale(c.pick((F(1, 4), F(1, 2), 1)), e), cur + 1
            elif op == "addleaf":
                leaf = c.draw(bounded, "l")
                e, cur = (Add(e, leaf) if c.rng.random() < 0.5 else Add(leaf, e)), cur + 3
            elif op == "mulbern":
                leaf = Draw(c.new_id("m"), Bernoulli(c.pick((F(1, 4), F(1, 2), F(3, 4)))))
                e, cur = (Mul(e, leaf) if c.rng.random() < 0.5 else Mul(leaf, e)), cur + 3
            elif op == "logistic":
                e, cur = Logistic(e), cur + 1
            elif op == "tanh":
                e, cur = Tanh(e), cur + 1
            elif op == "clip":
                e, cur = Clip(e, -3, 3), cur + 1
            else:
                e, cur = Exp(Tanh(e)), cur + 2
    if kind == 0:
        contract = InLp(4)
    elif kind == 1:
        e = Clip(e, -5, 5)
        contract = HasSupport(-1, 1) if fault == "unknown" else HasSupport(-5, 5)
    else:
        contract = Bounded()
    if fault == "invalid":
        e = _fault_scalar(c, e, "invalid", True)
    return ScalarDGP(e), contract


# --------------------------------------------------------------------------- family: nested
def _make_nested(n: int, seed: int, c: _Ctx):
    inlp = seed % 2 == 0
    adversarial = seed % 5 != 4
    budget = n - 1
    if budget == 1:
        e = Const(1)
    else:
        if inlp:
            core = Draw(c.new_id("c"), StudentT(3) if adversarial else StudentT(6))
        else:
            core = Draw(c.new_id("c"), Normal(0, 1) if adversarial else Uniform(0, 1))
        e, cur = core, 2
        while cur < budget:
            r = budget - cur
            items = [("scale", 20), ("sqrt", 10)]
            if r >= 2:
                items.append(("mulconst", 30))
            if r >= 3:
                items += [("mulbern", 15), ("addleaf", 25)]
            op = c.weighted(items)
            if op == "scale":
                e, cur = Scale(c.pick((1, -1, F(1, 2), F(-1, 2), 2)), e), cur + 1
            elif op == "sqrt":
                e, cur = SqrtScale(c.pick((F(1, 4), F(1, 2), 1)), e), cur + 1
            elif op == "mulconst":
                k = Const(c.pick((1, 1, 2, F(1, 2), -1)))
                e, cur = (Mul(e, k) if c.rng.random() < 0.5 else Mul(k, e)), cur + 2
            elif op == "mulbern":
                leaf = Draw(c.new_id("m"), Bernoulli(c.pick((F(1, 4), F(1, 2), F(3, 4)))))
                e, cur = (Mul(e, leaf) if c.rng.random() < 0.5 else Mul(leaf, e)), cur + 3
            else:
                leaf = c.draw(False, "l")
                e, cur = Add(e, leaf), cur + 3
    return ScalarDGP(e), (InLp(4) if inlp else Bounded())


# --------------------------------------------------------------------------- family: cluster
def _gen_h(c: _Ctx, b: int, x_id: str, x_dist):
    """Heteroskedasticity scale h(x) with exactly b nodes over the regressor draw `x_id`."""
    if b == 1:
        return Const(1)
    if b == 2:
        return Draw(x_id, x_dist)
    op = c.pick(("logistic", "tanh", "scale", "add"))
    if op == "add" and b >= 4:
        left = c.rng.randint(1, b - 2)
        return Add(_gen_h(c, left, x_id, x_dist), _gen_h(c, b - 1 - left, x_id, x_dist))
    inner = _gen_h(c, b - 1, x_id, x_dist)
    return {"logistic": Logistic, "tanh": Tanh}.get(op, lambda e: Scale(c.coef(), e))(inner)


def _eps_chain(c: _Ctx, b: int, eps_ids: list[str]):
    """Zero-mean noise (a draw under b-2 Scale/SqrtScale nodes) with exactly b nodes."""
    if b == 1:
        return Const(0)
    if b == 2:
        d = Draw(c.new_id("e"), c.zero_mean_dist())
        eps_ids.append(d.id)
        return d
    inner = _eps_chain(c, b - 1, eps_ids)
    if c.rng.random() < 0.15:
        return SqrtScale(c.pick((F(1, 4), F(1, 2), 2)), inner)
    return Scale(c.coef(), inner)


def _term(c: _Ctx, b: int, x_id: str, x_dist, eps_ids: list[str]):
    """Zero-mean exogenous error term with exactly b nodes: an intercept-like noise or the
    product `h(x) * noise` (random slope / heteroskedastic noise)."""
    if b <= 3 or c.rng.random() < 0.3:
        return _eps_chain(c, b, eps_ids)
    e = c.rng.randint(2, min(4, b - 2))
    eps = _eps_chain(c, e, eps_ids)
    h = _gen_h(c, b - 1 - e, x_id, x_dist)
    return Mul(h, eps) if c.rng.random() < 0.5 else Mul(eps, h)


def _make_cluster(n: int, seed: int, c: _Ctx):
    fault = _fault_mode(c)
    x_dist = Normal(0, 1)
    x = Draw("x0", x_dist)
    if c.rng.random() < 0.4 and n >= 16:  # x = x0 + 1/2 x1 (2 + 1 + 1 + 2 + 1... = 6 nodes)
        x = Add(x, Scale(F(1, 2), Draw("x1", Normal(0, 1))))
    ub = n - 1 - count_nodes(x)
    eps_ids: list[str] = []
    terms, rem = [], ub
    while rem > 0:
        avail = rem - (1 if terms else 0)
        s = min(avail, c.rng.choice((3, 4, 5, 6, 8, 10, 14, 20)))
        if avail - s == 1:
            s += 1
        terms.append(_term(c, s, "x0", x_dist, eps_ids))
        rem -= s + (1 if len(terms) > 1 else 0)
    u = terms[0]
    for t in terms[1:]:
        u = Add(u, t)
    G = c.rng.randint(10, 40)
    min_G = 10
    if fault == "unknown":
        if c.rng.random() < 0.5 or not _draws(u):
            G = 5  # fewer clusters than the contract demands
        else:
            ds = _draws(u)
            idx = [i for i, (d, _) in enumerate(ds) if d.id.startswith("e")]
            i = c.pick(idx) if idx else 0
            old = ds[i][0]
            u = _apply_draw_edits(u, {i: Draw(old.id, Normal(1, 1))})  # non-zero-mean error
    elif fault == "invalid":
        ds = _draws(u)
        if len(ds) >= 2:
            i, j = c.rng.sample(range(len(ds)), 2)
            other = Normal(7, 1) if ds[i][0].dist != Normal(7, 1) else Normal(8, 1)
            u = _apply_draw_edits(u, {j: Draw(ds[i][0].id, other)})
    sizes = [c.rng.randint(3, 12) for _ in range(G)]
    cluster_ids = eps_ids[: min(5, len(eps_ids))]
    beta1 = c.pick((F(3, 2), 1, F(1, 2), 2))
    dgp = ClusterLinear(sizes, cluster_ids, 0, beta1, x, u)
    contract = Conj(ClusterIndep(min_G), Conj(NamedTarget("ols_slope", beta1), DesignInLp(4)))
    return dgp, contract


# --------------------------------------------------------------------------- public API
def make(family: str, n_nodes: int, seed: int):
    """Deterministic `(dgp, contract)` with `count_nodes(dgp) == n_nodes` (n_nodes >= 10)."""
    if family not in FAMILIES:
        raise ValueError(f"unknown family {family!r}; expected one of {FAMILIES}")
    if n_nodes < 10:
        raise ValueError("n_nodes must be >= 10")
    c = _Ctx(random.Random(f"{family}|{n_nodes}|{seed}"))
    builder = {"scalar": _make_scalar, "cluster": _make_cluster, "chain": _make_chain,
               "nested": _make_nested}[family]
    sys.setrecursionlimit(max(sys.getrecursionlimit(), 50 * n_nodes + 10000))
    dgp, contract = builder(n_nodes, seed, c)
    got = count_nodes(dgp)
    assert got == n_nodes, (family, n_nodes, seed, got)
    return dgp, contract


if __name__ == "__main__":
    import json

    for fam in FAMILIES:
        for n in (10, 50, 200, 1000):
            for s in range(3):
                d, k = make(fam, n, s)
                print(fam, n, s, count_nodes(d), depth(d), type(k).__name__, len(json.dumps(d.to_json())))
