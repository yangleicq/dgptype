"""Week 1 Go/No-Go vertical slice tests: Python AST -> Lean 4-verified executable checker."""

import json
import subprocess
from fractions import Fraction

from dgptype import (
    DEFAULT_BIN,
    IID,
    Add,
    Bernoulli,
    Bounded,
    ClusterIndep,
    Conj,
    Const,
    ConstantBroadcast,
    Draw,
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
    StudentT,
    TruncNormal,
    Verdict,
    check,
)


def test_overlap_accepted_and_one_line_edit_defeats_it():
    # Accepted: TruncNormal([-2, 2]) |> Logistic certifies uniform overlap [0.05, 0.95]
    x_bounded = Draw("x", TruncNormal(0, 1, -2, 2))
    q_ok = PropensityModel(x_bounded, Logistic(x_bounded))
    assert check(q_ok, HasSupport(Fraction(1, 20), Fraction(19, 20))) is Verdict.CERTIFIED

    # One-line edit: drop truncation (Normal |> Logistic) -> REFUTED for strict overlap [0.05, 0.95]
    x_unbounded = Draw("x", Normal(0, 1))
    q_bad = PropensityModel(x_unbounded, Logistic(x_unbounded))
    assert check(q_bad, HasSupport(Fraction(1, 20), Fraction(19, 20))) is Verdict.REFUTED


def test_query_directed_moments_and_boundedness():
    # StudentT(3): in L^2, REFUTED for L^3 and L^4, REFUTED for Bounded
    t3 = ScalarDGP(Draw("t", StudentT(3)))
    assert check(t3, InLp(2)) is Verdict.CERTIFIED
    assert check(t3, InLp(3)) is Verdict.REFUTED
    assert check(t3, InLp(4)) is Verdict.REFUTED
    assert check(t3, Bounded()) is Verdict.REFUTED

    # StudentT(5): in L^4, REFUTED for L^5
    t5 = ScalarDGP(Draw("t", StudentT(5)))
    assert check(t5, InLp(4)) is Verdict.CERTIFIED
    assert check(t5, InLp(5)) is Verdict.REFUTED

    # Normal(0, 1): in every finite L^p, REFUTED for Bounded (L^\infty)
    z = ScalarDGP(Draw("z", Normal(0, 1)))
    assert check(z, InLp(10)) is Verdict.CERTIFIED
    assert check(z, Bounded()) is Verdict.REFUTED


def test_independence_aware_product_moment_vs_dependent_fallback():
    # Independent product of two StudentT(5) draws -> CERTIFIED in L^4
    x = Draw("x", StudentT(5))
    y = Draw("y", StudentT(5))
    assert check(ScalarDGP(Mul(x, y)), InLp(4)) is Verdict.CERTIFIED

    # One-line edit: same draw ID (X * X = X^2) -> dependent, needs L^8 -> REFUTED!
    assert check(ScalarDGP(Mul(x, x)), InLp(4)) is Verdict.REFUTED

    # Dependent product of Normal(0, 1) with itself -> Hölder uses L^8 -> CERTIFIED in L^4
    z = Draw("z", Normal(0, 1))
    assert check(ScalarDGP(Mul(z, z)), InLp(4)) is Verdict.CERTIFIED


def test_negative_case_1_exchangeable_constant_coin_refutes_cluster_indep():
    # Negative Test #1: B ~ Bernoulli(1/2) copied to all rows/clusters
    # Exchangeable under every permutation, yet REFUTED for ClusterIndep(2)!
    coin = ConstantBroadcast(G=40, m=10, dist=Bernoulli(Fraction(1, 2)))
    assert check(coin, RowExchangeable()) is Verdict.CERTIFIED
    assert check(coin, ClusterIndep(2)) is Verdict.REFUTED
    assert check(coin, Conj(RowExchangeable(), ClusterIndep(2))) is Verdict.REFUTED

    # Contrast: IID certifies BOTH RowExchangeable and ClusterIndep
    iid_q = IID(n=400, expr=Draw("x", Normal(0, 1)))
    assert check(iid_q, Conj(RowExchangeable(), ClusterIndep(20))) is Verdict.CERTIFIED


def test_clustered_linear_composed_contract_and_one_line_edits():
    # Running example: ClusteredLinear(G=40, m=10, X_level="cluster", beta1=1.5)
    e_x = Draw("x", Normal(0, 1))
    e_u = Draw("u", Normal(0, 1))
    e_e = Draw("e", Normal(0, Fraction(1, 2)))
    q_ok = LinearClustered(G=40, m=10, x_level="cluster", beta0=0, beta1=Fraction(3, 2), e_x=e_x, e_u=e_u, e_e=e_e)

    contract = Conj(ClusterIndep(20), NamedTarget("ols_slope", Fraction(3, 2)))
    assert check(q_ok, contract) is Verdict.CERTIFIED

    # One-line edit 1: wrong target value -> UNKNOWN
    assert check(q_ok, NamedTarget("ols_slope", Fraction(2, 1))) is Verdict.UNKNOWN

    # One-line edit 2: endogenous error (u shares draw ID with x) -> UNKNOWN (independence broken)
    q_endog = LinearClustered(G=40, m=10, x_level="cluster", beta0=0, beta1=Fraction(3, 2), e_x=e_x, e_u=e_x, e_e=e_e)
    assert check(q_endog, NamedTarget("ols_slope", Fraction(3, 2))) is Verdict.UNKNOWN

    # One-line edit 3: non-zero-mean noise -> UNKNOWN
    q_biased_u = LinearClustered(
        G=40, m=10, x_level="cluster", beta0=0, beta1=Fraction(3, 2),
        e_x=e_x, e_u=Add(e_u, Draw("c", Bernoulli(Fraction(1, 2)))), e_e=e_e,
    )
    assert check(q_biased_u, NamedTarget("ols_slope", Fraction(3, 2))) is Verdict.UNKNOWN


def test_raw_json_decimal_parsing_regression():
    """StudentT(0.5) via raw JSON decimal must equal StudentT(1/2) and be REFUTED for InLp(1)."""
    assert check(ScalarDGP(Draw("t", StudentT(Fraction(1, 2)))), InLp(1)) is Verdict.REFUTED
    raw_payload = json.dumps({
        "dgp": {"kind": "scalar", "expr": {"kind": "draw", "id": "t", "dist": {"kind": "student_t", "nu": 0.5}}},
        "contract": {"kind": "in_lp", "p": 1},
    })
    proc = subprocess.run([str(DEFAULT_BIN)], input=raw_payload, text=True, capture_output=True, check=True)
    assert json.loads(proc.stdout)["verdict"] == "REFUTED"


def test_malformed_dgps_and_conflicting_draw_ids_are_invalid_input():
    # 1. Scale(0, Draw("x", Normal(0, -1))) must NOT be CERTIFIED as Bounded!
    bad_scale = ScalarDGP(Scale(0, Draw("x", Normal(0, -1))))
    assert check(bad_scale, Bounded()) is Verdict.INVALID_INPUT
    assert check(bad_scale, InLp(2)) is Verdict.INVALID_INPUT

    # 2. PropensityModel with invalid covariate generator masked by constant propensity -> INVALID_INPUT
    bad_prop = PropensityModel(Draw("x", Normal(0, -1)), Const(Fraction(1, 2)))
    assert check(bad_prop, HasSupport(0, 1)) is Verdict.INVALID_INPUT

    # 3. Conflicting draw-ID declarations ("x" declared as both Normal and StudentT) -> INVALID_INPUT
    conflict = ScalarDGP(Mul(Draw("x", Normal(0, 1)), Draw("x", StudentT(3))))
    assert check(conflict, InLp(2)) is Verdict.INVALID_INPUT
