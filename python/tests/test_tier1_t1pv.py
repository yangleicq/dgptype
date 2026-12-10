"""Tier 1 item 5 (``t1pv``): ``GaussianPValues`` DGP and the ``NullsUniform`` contract.

Semantics (Lean ``DGPType.Model.DgpNullsUniform``): every null coordinate (``mu_i = 0``) has
``PE.map p_i = volume.restrict [0, 1]``, where ``p_i = 1 - Phi(z_i)`` and ``z_i`` is the generated
Gaussian score (one-factor form for ``rho >= 0``, exchangeable eigen form for ``rho < 0``).
"""

from fractions import Fraction as F

import numpy as np
import pytest
from scipy import stats

from dgptype import (
    Draw,
    GaussianPValues,
    Normal,
    NullsUniform,
    ScalarDGP,
    Verdict,
    check,
)
from dgptype.sample import sample_pvalues


def pv(m, mu=None, blocks=None, rho=0):
    return GaussianPValues(m, tuple(mu if mu is not None else [0] * m), tuple(blocks or [m]), rho)


def test_nulls_uniform_certified_nonnegative_rho():
    assert check(pv(6, [0] * 6, [3, 3], F(1, 2)), NullsUniform()) is Verdict.CERTIFIED
    assert check(pv(5, [0, 0, 1, 2, 0], [5], 0), NullsUniform()) is Verdict.CERTIFIED
    assert check(pv(4, [3, 3, 3, 3], [2, 2], F(9, 10)), NullsUniform()) is Verdict.CERTIFIED


def test_nulls_uniform_certified_negative_rho():
    # 1 + (b-1) rho >= 0 for every block size b
    assert check(pv(6, [0] * 6, [3, 3], F(-1, 4)), NullsUniform()) is Verdict.CERTIFIED
    # the PSD boundary 1 + 2 rho = 0 is allowed
    assert check(pv(3, [0] * 3, [3], F(-1, 2)), NullsUniform()) is Verdict.CERTIFIED
    assert check(pv(5, [0, 1, 0, 0, 2], [2, 3], F(-1, 2)), NullsUniform()) is Verdict.CERTIFIED


def test_invalid_psd_and_shape_is_malformed():
    assert check(pv(3, [0] * 3, [3], F(-3, 5)), NullsUniform()) is Verdict.INVALID_INPUT
    assert check(pv(4, [0] * 4, [2, 2], F(-11, 10)), NullsUniform()) is Verdict.INVALID_INPUT
    assert check(pv(3, [0] * 3, [3], 1), NullsUniform()) is Verdict.INVALID_INPUT
    assert check(pv(3, [0] * 3, [3], 2), NullsUniform()) is Verdict.INVALID_INPUT
    assert check(GaussianPValues(3, (0, 0), (3,), 0), NullsUniform()) is Verdict.INVALID_INPUT
    assert check(GaussianPValues(3, (0, 0, 0), (2, 2), 0), NullsUniform()) is Verdict.INVALID_INPUT
    assert check(GaussianPValues(3, (0, 0, 0), (3, 0), 0), NullsUniform()) is Verdict.INVALID_INPUT
    # the sampler rejects the same specifications
    rng = np.random.default_rng(0)
    for bad in [pv(3, [0] * 3, [3], F(-3, 5)), pv(3, [0] * 3, [3], 1),
                GaussianPValues(3, (0, 0), (3,), 0)]:
        with pytest.raises(ValueError):
            sample_pvalues(bad, rng, 10)


def test_nulls_uniform_unknown_elsewhere():
    assert check(ScalarDGP(Draw("z", Normal(0, 1))), NullsUniform()) is Verdict.UNKNOWN


def test_pvalue_json():
    q = pv(3, [0, F(1, 2), 1], [1, 2], F(-1, 4))
    assert q.to_json() == {
        "kind": "gaussian_pvalues", "m": 3,
        "mu": [{"num": 0, "den": 1}, {"num": 1, "den": 2}, {"num": 1, "den": 1}],
        "block_sizes": [1, 2], "rho": {"num": -1, "den": 4},
    }
    assert NullsUniform().to_json() == {"kind": "nulls_uniform"}


@pytest.mark.parametrize("rho,blocks", [(F(1, 2), [4, 4]), (0, [8]), (F(9, 10), [2, 6]),
                                         (F(-1, 3), [4, 4]), (F(-1, 7), [8])])
def test_sampler_null_pvalues_uniform(rho, blocks):
    """KS uniformity of every null coordinate (fixed seed, so deterministic); non-nulls are small."""
    mu = [0, 0, 1, 2, 0, 0, 0, 3]
    q = GaussianPValues(8, tuple(mu), tuple(blocks), rho)
    assert check(q, NullsUniform()) is Verdict.CERTIFIED
    rng = np.random.default_rng(20260707)
    p = sample_pvalues(q, rng, 6000)
    assert p.shape == (6000, 8)
    assert np.all((0 <= p) & (p <= 1))
    for i, m_i in enumerate(mu):
        if m_i == 0:
            assert stats.kstest(p[:, i], "uniform").pvalue > 1e-3, (i, rho, blocks)
        else:
            assert p[:, i].mean() < 0.45


def test_sampler_correlation_structure():
    """Within a block the scores have correlation rho, across blocks zero."""
    rng = np.random.default_rng(7)
    for rho, blocks in [(F(1, 2), [3, 3]), (F(-1, 4), [3, 3])]:
        q = GaussianPValues(6, (0,) * 6, tuple(blocks), rho)
        z = stats.norm.isf(sample_pvalues(q, rng, 40_000))
        c = np.corrcoef(z.T)
        assert abs(c[0, 1] - float(rho)) < 0.03 and abs(c[4, 5] - float(rho)) < 0.03
        assert abs(c[0, 3]) < 0.03 and abs(c[2, 4]) < 0.03
        assert np.allclose(z.std(axis=0), 1.0, atol=0.03)
