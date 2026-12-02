"""Tier 2 (``t2prds``): the ``Prds`` contract on ``GaussianPValues``.

Semantics (Lean ``DGPType.Model.DgpPrds``, strong Benjamini-Yekutieli form): for every null ``i``
(``mu_i = 0``) and every measurable increasing set ``D`` of p-value vectors there is a nondecreasing
``g : R -> [0, 1]`` with ``P(p in D, p_i in B) = int_{B cap [0,1]} g`` for all measurable ``B``.
Certified for valid designs with ``rho >= 0`` (proved by Gaussian regression on ``z_i``). Refuted for
valid designs with ``rho < 0`` in which a null shares its block with another coordinate (the
increasing set ``{p_j >= 1/2}`` has a strictly decreasing conditional probability). Every other
design (``rho < 0`` with isolated nulls or no null, non-p-value DGPs) is UNKNOWN.
"""

from fractions import Fraction as F

import numpy as np
import pytest

from dgptype import (
    Conj,
    Draw,
    GaussianPValues,
    HasSupport,
    Normal,
    NullsUniform,
    Prds,
    ScalarDGP,
    Verdict,
    check,
)
from dgptype.sample import sample_pvalues


def pv(m, mu=None, blocks=None, rho=0):
    return GaussianPValues(m, tuple(mu if mu is not None else [0] * m), tuple(blocks or [m]), rho)


def test_prds_json():
    assert Prds().to_json() == {"kind": "prds"}


def test_prds_certified_nonnegative_rho():
    assert check(pv(6, [0] * 6, [1] * 6, 0), Prds()) is Verdict.CERTIFIED
    assert check(pv(6, [0, 0, 2, 0, 3, 0], [3, 3], F(1, 2)), Prds()) is Verdict.CERTIFIED
    assert check(pv(4, [3, 3, 3, 3], [2, 2], F(9, 10)), Prds()) is Verdict.CERTIFIED
    assert check(pv(5, [0, 0, 1, 2, 0], [5], 0), Prds()) is Verdict.CERTIFIED
    # conjunction with another certified contract
    assert check(pv(6, [0] * 6, [3, 3], F(1, 2)), Conj(NullsUniform(), Prds())) is Verdict.CERTIFIED


def test_prds_refuted_negative_rho_with_a_partner_in_the_block():
    """rho < 0, a null i and any other j in its block: {p_j >= 1/2} is an increasing set whose
    conditional probability given p_i strictly decreases (Lean ``not_prds_gaussianPValues``)."""
    assert check(pv(2, [0, 0], [2], F(-1, 2)), Prds()) is Verdict.REFUTED
    assert check(pv(6, [0, 0, 2, 0, 3, 0], [3, 3], F(-1, 4)), Prds()) is Verdict.REFUTED
    assert check(pv(3, [0] * 3, [3], F(-1, 2)), Prds()) is Verdict.REFUTED  # PSD boundary
    # the partner may be an alternative (non-null) coordinate
    assert check(pv(3, [0, 1, F(1, 2)], [3], F(-1, 2)), Prds()) is Verdict.REFUTED
    assert check(pv(4, [1, 1, 0, 2], [2, 2], F(-1, 3)), Prds()) is Verdict.REFUTED
    # a refuted conjunct refutes the conjunction
    assert check(pv(2, [0, 0], [2], F(-1, 2)), Conj(NullsUniform(), Prds())) is Verdict.REFUTED


def test_prds_unknown_outside_the_rules():
    # true but not provable: every null is alone in its block, so it is independent of the rest
    assert check(pv(4, [0, 1, 1, 1], [1, 3], F(-1, 4)), Prds()) is Verdict.UNKNOWN
    assert check(pv(4, [0, 0, 1, 0], [1] * 4, F(-1, 2)), Prds()) is Verdict.UNKNOWN
    # no null at all: vacuous
    assert check(pv(3, [1, 2, 3], [3], F(-1, 4)), Prds()) is Verdict.UNKNOWN
    # not a p-value design
    assert check(ScalarDGP(Draw("z", Normal(0, 1))), Prds()) is Verdict.UNKNOWN
    # an unknown conjunct leaves the conjunction unknown
    assert check(pv(3, [0] * 3, [3], F(1, 2)), Conj(Prds(), HasSupport(0, 1))) is Verdict.UNKNOWN


def test_prds_invalid_input():
    assert check(pv(3, [0] * 3, [3], F(-3, 5)), Prds()) is Verdict.INVALID_INPUT
    assert check(pv(3, [0] * 3, [3], 1), Prds()) is Verdict.INVALID_INPUT
    assert check(GaussianPValues(3, (0, 0), (3,), 0), Prds()) is Verdict.INVALID_INPUT
    assert check(GaussianPValues(3, (0, 0, 0), (2, 2), F(1, 2)), Prds()) is Verdict.INVALID_INPUT


def _cond_prob(p, i, ev, t):
    sel = p[:, i] <= t
    n = int(sel.sum())
    f = float(ev[sel].mean())
    return f, (max(f * (1 - f), 1e-12) / n) ** 0.5


def _max_drop_z(p, i, j, c, ts):
    ev = p[:, j] >= c
    est = [_cond_prob(p, i, ev, t) for t in ts]
    return max((est[k][0] - est[l][0]) / np.hypot(est[k][1], est[l][1])
               for k in range(len(ts)) for l in range(k + 1, len(ts)))


TS = (0.02, 0.05, 0.1, 0.2, 0.4, 0.7, 1.0)


@pytest.mark.parametrize("rho,blocks", [(0, [1] * 6), (F(1, 2), [3, 3]), (F(9, 10), [6])])
def test_sampler_certified_design_is_prds_on_increasing_sets(rho, blocks):
    """For a certified design, P(p_j >= c | p_i <= t) is nondecreasing in t (within MC error)."""
    q = pv(6, [0, 0, 2, 0, 3, 0], blocks, rho)
    assert check(q, Prds()) is Verdict.CERTIFIED
    p = sample_pvalues(q, np.random.default_rng(7), 300_000)
    for i in (0, 1, 3, 5):
        for j in range(6):
            if j != i:
                for c in (0.25, 0.5, 0.75):
                    assert _max_drop_z(p, i, j, c, TS) < 4.0


def test_sampler_negative_rho_violates_prds():
    """Negative correlation inside a block: P(p_j >= 1/2 | p_i <= t) clearly decreases in t."""
    q = pv(2, [0, 0], [2], F(-1, 2))
    assert check(q, Prds()) is Verdict.REFUTED
    p = sample_pvalues(q, np.random.default_rng(11), 300_000)
    assert _max_drop_z(p, 0, 1, 0.5, TS) > 8.0
    # the same coordinate pair at rho >= 0 shows no decrease
    q2 = pv(2, [0, 0], [2], F(1, 2))
    p2 = sample_pvalues(q2, np.random.default_rng(11), 300_000)
    assert _max_drop_z(p2, 0, 1, 0.5, TS) < 4.0
