"""Case study: running dgptype-check on representative DGPs from published papers and libraries.

Each entry encodes a published simulation DGP (or its exact Gaussian linear predictor)
and queries the contract required by the corresponding statistical procedure.
Outputs:
  - eval/results/rq5_literature.json
  - eval/results/rq5_literature.tex
"""
from __future__ import annotations

import json
import pathlib
from dataclasses import dataclass
from fractions import Fraction as F

from dgptype import (
    Add,
    Bernoulli,
    Clip,
    CondIndep,
    ClusterIndep,
    ClusterLinear,
    Conj,
    Const,
    Contract,
    DGP,
    DesignInLp,
    Draw,
    Exp,
    HasSupport,
    Ind,
    IID,
    InLp,
    Logistic,
    MeanIndep,
    Mul,
    NamedTarget,
    Normal,
    PotentialOutcomes,
    PropensityModel,
    RowExchangeable,
    ScalarDGP,
    Scale,
    SqrtScale,
    Sin,
    StudentT,
    Tanh,
    Uniform,
    check,
)

RESULTS_DIR = pathlib.Path(__file__).resolve().parent / "results"


@dataclass(frozen=True)
class Case:
    id: str
    source_tex: str
    subfield: str
    encoding: str  # "Exact", "Reduction", or "Adapt."
    dgp_tex: str
    contract_tex: str
    expected_ground_truth: str  # "holds" or "fails"
    dgp: DGP
    contract: Contract
    note: str


# Nie & Wager (2021) draw Y = b(X) + (W - 1/2) tau(X) + sigma eps; we take sigma = 1, so
# Y(0) = b - tau/2 + eps and Y(1) = Y(0) + tau. `unconf` conditions on every covariate that enters
# the treatment or outcome equations; the published designs append covariates that enter neither.
# Setup A: x1..x5 ~ U(0,1), e(x) = trim_{0.1}(sin(pi x1 x2)) with pi replaced by 355/113,
# b(x) = sin(pi x1 x2) + 2 (x3 - 1/2)^2 + x4 + x5 / 2, tau(x) = (x1 + x2) / 2.
_NWA_X = [Draw(f"a{i}", Uniform(0, 1)) for i in range(1, 6)]
_NWA_S = Sin(Scale(F(355, 113), Mul(_NWA_X[0], _NWA_X[1])))
_NWA_C3 = Add(_NWA_X[2], Const(F(-1, 2)))
_NWA_B = Add(Add(Add(_NWA_S, Scale(2, Mul(_NWA_C3, _NWA_C3))), _NWA_X[3]), Scale(F(1, 2), _NWA_X[4]))
_NWA_TAU = Scale(F(1, 2), Add(_NWA_X[0], _NWA_X[1]))
_NWA_Y0 = Add(Add(_NWA_B, Scale(F(-1, 2), _NWA_TAU)), Draw("eps", Normal(0, 1)))
# Setup C: x1..x3 ~ N(0, 1), e(x) = 1 / (1 + exp(x2 + x3)) = sigma(-(x2 + x3)), tau = 1; the baseline
# 2 log(1 + exp(x1 + x2 + x3)) is replaced by 2 (x1 + x2 + x3), which reads the same covariates.
_NWC_X = [Draw(f"x{i}", Normal(0, 1)) for i in (1, 2, 3)]
_NWC_Y0 = Add(Add(Scale(2, Add(_NWC_X[0], Add(_NWC_X[1], _NWC_X[2]))), Const(F(-1, 2))),
              Draw("eps", Normal(0, 1)))

CASES: list[Case] = [
    Case(
        id="cgm2008_het",
        source_tex=r"Cameron et al.~\cite{cameron2008bootstrap}",
        subfield="Cluster-robust",
        encoding="Exact",
        dgp_tex=r"$x=z_g+z_{ig},\; u=\varepsilon_g+3x\nu_{ig}$",
        contract_tex=r"\lean{ClusterIndep(30)}$\wedge$\lean{DesignInLp(4)}$\wedge$\lean{ols(1)}",
        expected_ground_truth="holds",
        dgp=ClusterLinear(
            sizes=[30] * 30,
            cluster_ids=["zg", "eg"],
            beta0=1,
            beta1=1,
            x=Add(Draw("zg", Normal(0, 1)), Draw("zi", Normal(0, 1))),
            u=Add(
                Draw("eg", Normal(0, 1)),
                Mul(
                    Scale(3, Add(Draw("zg", Normal(0, 1)), Draw("zi", Normal(0, 1)))),
                    Draw("nu", Normal(0, 1)),
                ),
            ),
        ),
        contract=Conj(
            ClusterIndep(30),
            Conj(DesignInLp(4), NamedTarget("ols_slope", 1)),
        ),
        note="Exact encoding of heteroskedastic clustered linear regression (beta1=1); certifies cluster independence, L^4 design moments, and population OLS slope.",
    ),
    Case(
        id="pt2018_panel",
        source_tex=r"Pustejovsky \& Tipton~\cite{pustejovsky2018small}",
        subfield="Panel / CRVE",
        encoding="Adapt.",
        dgp_tex=r"Random intercept + slope, $t_5$ noise",
        contract_tex=r"\lean{ClusterIndep(30)}$\wedge$\lean{DesignInLp(4)}$\wedge$\lean{ols(1)}",
        expected_ground_truth="holds",
        dgp=ClusterLinear(
            sizes=[18] * 30,
            cluster_ids=["mu", "delta"],
            beta0=0,
            beta1=1,
            x=Draw("h", Bernoulli(F(1, 2))),
            u=Add(
                Scale(F(1, 2), Draw("mu", Normal(0, 1))),
                Add(
                    Mul(
                        Draw("h", Bernoulli(F(1, 2))),
                        Scale(F(3, 10), Draw("delta", Normal(0, 1))),
                    ),
                    SqrtScale(F(3, 5), Draw("eps", StudentT(5))),
                ),
            ),
        ),
        contract=Conj(
            ClusterIndep(30),
            Conj(DesignInLp(4), NamedTarget("ols_slope", 1)),
        ),
        note="Single-covariate random-slope panel adaptation with t_5 errors sitting above the L^4 boundary.",
    ),
    Case(
        id="godfrey2006_t5",
        source_tex=r"Godfrey~\cite{godfrey2006tests}",
        subfield="HC / Bootstrap",
        encoding="Reduction",
        dgp_tex=r"$\varepsilon \sim t_5$ (heteroskedastic OLS)",
        contract_tex=r"\lean{InLp(4)}",
        expected_ground_truth="holds",
        dgp=ScalarDGP(Draw("e", StudentT(5))),
        contract=InLp(4),
        note="Error-law reduction: Student-t with 5 df has finite 4th moment (4 < 5).",
    ),
    Case(
        id="rw2017_wls",
        source_tex=r"Romano \& Wolf~\cite{romano2017wls}",
        subfield="WLS / HC",
        encoding="Exact",
        dgp_tex=r"$x\sim\mathcal{U}(1,4),\; u=x\varepsilon,\; \beta_1=0$",
        contract_tex=r"\lean{DesignInLp(4)}$\wedge$\lean{ols(0)}",
        expected_ground_truth="holds",
        dgp=ClusterLinear(
            sizes=[1] * 100,
            cluster_ids=[],
            beta0=0,
            beta1=0,
            x=Draw("x", Uniform(1, 4)),
            u=Mul(Draw("x", Uniform(1, 4)), Draw("e", Normal(0, 1))),
        ),
        contract=Conj(DesignInLp(4), NamedTarget("ols_slope", 0)),
        note="Exact encoding of Romano & Wolf (Sections 5.2-5.3) null slope beta1=0 with Uniform(1,4) regressor and multiplicative Gaussian heteroskedasticity.",
    ),
    Case(
        id="szf2020_ahr",
        source_tex=r"Sun et al.~\cite{sun2020adaptive} (AHR)",
        subfield="Robust stats",
        encoding="Reduction",
        dgp_tex=r"$\varepsilon \sim t_{1.5}$",
        contract_tex=r"\lean{InLp(5/4)} (AHR) / \lean{InLp(2)} (OLS)",
        expected_ground_truth="holds",
        dgp=ScalarDGP(Draw("e", StudentT(F(3, 2)))),
        contract=InLp(F(5, 4)),
        note="Error-law reduction: t_{1.5} satisfies L^{5/4} for Adaptive Huber (CERTIFIED) while violating L^2 for OLS (REFUTED).",
    ),
    Case(
        id="szf2020_ols",
        source_tex=r"Sun et al.~\cite{sun2020adaptive} (OLS)",
        subfield="Robust stats",
        encoding="Reduction",
        dgp_tex=r"$\varepsilon \sim t_{1.5}$",
        contract_tex=r"\lean{InLp(2)}",
        expected_ground_truth="fails",
        dgp=ScalarDGP(Draw("e", StudentT(F(3, 2)))),
        contract=InLp(2),
        note="Companion OLS L^2 check on the same t_{1.5} error.",
    ),
    Case(
        id="lei2018_conformal",
        source_tex=r"Lei et al.~\cite{lei2018conformal}",
        subfield="Conformal",
        encoding="Reduction",
        dgp_tex=r"i.i.d.\ draws, $t_2$ error",
        contract_tex=r"\lean{RowExchangeable} / \lean{InLp(2)}",
        expected_ground_truth="holds",
        dgp=IID(200, Draw("e", StudentT(2))),
        contract=RowExchangeable(),
        note="Exchangeability/error-law reduction: i.i.d. draws satisfy RowExchangeable (CERTIFIED), while t_2 fails L^2 (REFUTED).",
    ),
    Case(
        id="lei2018_l2",
        source_tex=r"Lei et al.~\cite{lei2018conformal} ($L^2$)",
        subfield="Conformal",
        encoding="Reduction",
        dgp_tex=r"$t_2$ error",
        contract_tex=r"\lean{InLp(2)}",
        expected_ground_truth="fails",
        dgp=ScalarDGP(Draw("e", StudentT(2))),
        contract=InLp(2),
        note="Companion L^2 check on t_2.",
    ),
    Case(
        id="nw2021_setup_a",
        source_tex=r"Nie \& Wager~\cite{nie2021rlearner} (A)",
        subfield="Causal / CATE",
        encoding="Reduction",
        dgp_tex=r"$e=\mathrm{trim}_{0.1}\sin(\pi x_1x_2)$, $\tau=(x_1+x_2)/2$",
        contract_tex=r"\lean{NamedTarget('ate',1/2)}",
        expected_ground_truth="holds",
        dgp=PotentialOutcomes(
            n=500,
            e_x=_NWA_X[0],
            e_prop=Clip(_NWA_S, F(1, 10), F(9, 10)),
            e_y0=_NWA_Y0,
            e_y1=Add(_NWA_Y0, _NWA_TAU),
        ),
        contract=Conj(HasSupport(F(1, 10), F(9, 10)), NamedTarget("ate", F(1, 2))),
        note="Setup A with the published covariates, propensity, baseline, effect and outcome equation Y = b + (W - 1/2) tau + eps (sigma = 1); the only change is pi -> 355/113 inside sin, which keeps the trimmed overlap range [0.1, 0.9] and the dependence on (x1, x2).",
    ),
    Case(
        id="nw2021_setup_c",
        source_tex=r"Nie \& Wager~\cite{nie2021rlearner} (C)",
        subfield="Causal / CATE",
        encoding="Reduction",
        dgp_tex=r"$\sigma(-(x_2+x_3))$ (unclipped), $\tau=1$",
        contract_tex=r"\lean{NamedTarget('ate',1)}",
        expected_ground_truth="fails",
        dgp=PotentialOutcomes(
            n=500,
            e_x=_NWC_X[0],
            e_prop=Logistic(Scale(-1, Add(_NWC_X[1], _NWC_X[2]))),
            e_y0=_NWC_Y0,
            e_y1=Add(_NWC_Y0, Const(1)),
        ),
        contract=NamedTarget("ate", 1),
        note="Setup C: exact unclipped propensity 1/(1+exp(x2+x3)) = sigma(-(x2+x3)), constant contrast tau=1 and outcome equation Y = b + (W - 1/2) + eps (sigma = 1); the softplus baseline is replaced by its linear argument on the same covariates (it cancels in Y(1)-Y(0)). Violates the uniform-overlap conjunct of NamedTarget('ate', 1).",
    ),
    Case(
        id="doubleml_irm",
        source_tex=r"\texttt{DoubleML}~\cite{bach2022doubleml,chernozhukov2018dml}",
        subfield="Software / DML",
        encoding="Reduction",
        dgp_tex=r"\texttt{make\_irm\_data}: $\sigma(c_d X^\top\beta)$, $X\sim\mathcal{N}$",
        contract_tex=r"\lean{HasSupport(0.01,0.99)}",
        expected_ground_truth="fails",
        dgp=PropensityModel(
            Draw("x1", Normal(0, 1)),
            Logistic(Add(Scale(F(1, 2), Draw("x1", Normal(0, 1))),
                         Add(Scale(F(1, 4), Draw("x2", Normal(0, 1))),
                             Scale(F(1, 8), Draw("x3", Normal(0, 1)))))),
        ),
        contract=HasSupport(F(1, 100), F(99, 100)),
        note="Propensity reduction (3-covariate slice): unbounded Gaussian linear predictor through logistic violates strict uniform overlap.",
    ),
    Case(
        id="ks2007_austin",
        source_tex=r"Kang \& Schafer~\cite{kang2007demystifying}",
        subfield="Missing / Epi",
        encoding="Exact",
        dgp_tex=r"$\sigma(-Z_1+0.5Z_2-0.25Z_3-0.1Z_4)$",
        contract_tex=r"\lean{HasSupport(0.01,0.99)}",
        expected_ground_truth="fails",
        dgp=PropensityModel(
            Draw("z1", Normal(0, 1)),
            Logistic(Add(Scale(-1, Draw("z1", Normal(0, 1))),
                     Add(Scale(F(1, 2), Draw("z2", Normal(0, 1))),
                     Add(Scale(F(-1, 4), Draw("z3", Normal(0, 1))),
                         Scale(F(-1, 10), Draw("z4", Normal(0, 1))))))),
        ),
        contract=HasSupport(F(1, 100), F(99, 100)),
        note="Exact 4-covariate Kang & Schafer propensity model refuted for strict uniform overlap without collapsing.",
    ),
    Case(
        id="ik2016_lognormal",
        source_tex=r"Imbens \& Koles\'ar~\cite{imbens2016robust}",
        subfield="Small-sample SE",
        encoding="Reduction",
        dgp_tex=r"Lognormal covariate $\exp(Z),\; Z\sim\mathcal{N}(0,1)$",
        contract_tex=r"\lean{InLp(4)}",
        expected_ground_truth="holds",
        dgp=ScalarDGP(Exp(Draw("z", Normal(0, 1)))),
        contract=InLp(4),
        note="Covariate-law reduction: lognormal regressor X=exp(Z) (used to induce high leverage) certified in L^4 via the Gaussian MGF rule.",
    ),
]

# Assumption checks that the designs state but that dgptype could not express before:
# exogeneity E[u | x] = 0 (MeanIndep), unconfoundedness W ⊥ (Y0, Y1) | X and missingness at random
# R ⊥ Y | Z (CondIndep). Treatments and missingness indicators are written explicitly as
# 1{e(X) > U} with a fresh U ~ Uniform(0, 1), which is how the published code draws them.
_ZG, _ZI = Draw("zg", Normal(0, 1)), Draw("zi", Normal(0, 1))
_X_CGM = Add(_ZG, _ZI)
_U_CGM = Add(Draw("eg", Normal(0, 1)), Mul(Scale(3, _X_CGM), Draw("nu", Normal(0, 1))))
_H_PT = Draw("h", Bernoulli(F(1, 2)))
_U_PT = Add(Scale(F(1, 2), Draw("mu", Normal(0, 1))),
            Add(Mul(_H_PT, Scale(F(3, 10), Draw("delta", Normal(0, 1)))),
                SqrtScale(F(3, 5), Draw("eps", StudentT(5)))))
_X_RW = Draw("x", Uniform(1, 4))
_UW = Draw("uw", Uniform(0, 1))


def _treat(prop):
    return Ind(Add(prop, Scale(-1, _UW)), 0)


_NWA = next(c for c in CASES if c.id == "nw2021_setup_a").dgp
_NWC = next(c for c in CASES if c.id == "nw2021_setup_c").dgp
_X1, _X2, _X3 = (Draw(f"x{i}", Normal(0, 1)) for i in (1, 2, 3))
_ETA_IRM = Add(Scale(F(1, 2), _X1), Add(Scale(F(1, 4), _X2), Scale(F(1, 8), _X3)))
_Z = [Draw(f"z{i}", Normal(0, 1)) for i in (1, 2, 3, 4)]
_ETA_KS = Add(Scale(-1, _Z[0]), Add(Scale(F(1, 2), _Z[1]), Add(Scale(F(-1, 4), _Z[2]), Scale(F(-1, 10), _Z[3]))))
_Y_KS = Add(Const(210), Add(Scale(F(137, 5), _Z[0]), Add(Scale(F(137, 10), _Z[1]),
            Add(Scale(F(137, 10), _Z[2]), Add(Scale(F(137, 10), _Z[3]), Draw("eps", Normal(0, 1)))))))

CASES += [
    Case("cgm2008_exog", r"Cameron et al.~\cite{cameron2008bootstrap}", "Cluster-robust", "Exact",
         r"$u=\varepsilon_g+3x\nu_{ig}$", r"\lean{exog}", "holds",
         ScalarDGP(_X_CGM), MeanIndep(_U_CGM, [_X_CGM], 0),
         "E[eps_g + 3 x nu | x] = 0: eps_g and nu are mean-zero and independent of x."),
    Case("pt2018_exog", r"Pustejovsky \& Tipton~\cite{pustejovsky2018small}", "Panel / CRVE", "Adapt.",
         r"$u=\mu/2+0.3h\delta+\sqrt{3/5}\,\varepsilon$", r"\lean{exog}", "holds",
         ScalarDGP(_H_PT), MeanIndep(_U_PT, [_H_PT], 0),
         "Random intercept, random slope h*delta and t_5 noise are mean-zero given h."),
    Case("rw2017_exog", r"Romano \& Wolf~\cite{romano2017wls}", "WLS / HC", "Exact",
         r"$u=x\varepsilon$", r"\lean{exog}", "holds",
         ScalarDGP(_X_RW), MeanIndep(Mul(_X_RW, Draw("e", Normal(0, 1))), [_X_RW], 0),
         "Multiplicative heteroskedasticity: E[x eps | x] = x E[eps] = 0."),
    Case("nw2021_a_unconf", r"Nie \& Wager~\cite{nie2021rlearner} (A)", "Causal / CATE", "Reduction",
         r"$W=\mathbf 1\{e(X)>U\}$", r"\lean{unconf}", "holds",
         _NWA, CondIndep([_treat(_NWA.e_prop)], [_NWA.e_y0, _NWA.e_y1], _NWA_X),
         "Treatment reads (x1, x2) and fresh U; outcomes read X and eps: W ⊥ (Y0, Y1) | X for the full X."),
    Case("nw2021_c_unconf", r"Nie \& Wager~\cite{nie2021rlearner} (C)", "Causal / CATE", "Reduction",
         r"$W=\mathbf 1\{\sigma(-(x_2{+}x_3))>U\}$", r"\lean{unconf}", "holds",
         _NWC, CondIndep([_treat(_NWC.e_prop)], [_NWC.e_y0, _NWC.e_y1], _NWC_X),
         "Treatment reads (x2, x3) and fresh U; outcomes read X and eps: W ⊥ (Y0, Y1) | X for the full X."),
    Case("doubleml_irm_unconf", r"\texttt{DoubleML}~\cite{bach2022doubleml,chernozhukov2018dml}", "Software / DML",
         "Reduction", r"$d=\mathbf 1\{\sigma(X^\top\beta)>U\}$", r"\lean{unconf}", "holds",
         PropensityModel(_X1, Logistic(_ETA_IRM)),
         CondIndep([_treat(Logistic(_ETA_IRM))],
                   [Add(_ETA_IRM, Draw("zeta", Normal(0, 1))),
                    Add(Const(F(1, 2)), Add(_ETA_IRM, Draw("zeta", Normal(0, 1))))], [_X1, _X2, _X3]),
         "make_irm_data: Y(d) = theta d + X'beta + zeta with zeta independent of the treatment noise."),
    Case("ks2007_mar", r"Kang \& Schafer~\cite{kang2007demystifying}", "Missing / Epi", "Exact",
         r"$R=\mathbf 1\{\sigma(\eta(Z))>U\}$", r"\lean{MAR}", "holds",
         PropensityModel(_Z[0], Logistic(_ETA_KS)),
         CondIndep([_treat(Logistic(_ETA_KS))], [_Y_KS], _Z),
         "Y = 210 + 27.4 Z1 + 13.7 (Z2 + Z3 + Z4) + eps; missingness depends on Z and U only."),
]


def main() -> None:
    RESULTS_DIR.mkdir(parents=True, exist_ok=True)
    records = []
    verdicts_by_id: dict[str, str] = {}
    unsound = 0
    for c in CASES:
        v = check(c.dgp, c.contract).name
        verdicts_by_id[c.id] = v
        is_unsound = (
            (c.expected_ground_truth == "holds" and v == "REFUTED")
            or (c.expected_ground_truth == "fails" and v == "CERTIFIED")
        )
        if is_unsound:
            unsound += 1
        records.append(
            {
                "id": c.id,
                "subfield": c.subfield,
                "encoding": c.encoding,
                "expected_ground_truth": c.expected_ground_truth,
                "verdict": v,
                "unsound": is_unsound,
                "note": c.note,
            }
        )

    assert unsound == 0, f"Found {unsound} unsound verdict(s)!"

    json_path = RESULTS_DIR / "rq5_literature.json"
    json_path.write_text(json.dumps({"n_checks": len(records), "unsound": unsound, "cases": records}, indent=2) + "\n")

    def fmt(v: str) -> str:
        return {"CERTIFIED": "C", "REFUTED": "R", "UNKNOWN": "U"}[v]

    # Build compact 10-row LaTeX table sized cleanly for LNCS (12.2cm textwidth)
    rows = [
        (r"Cameron et al.~\cite{cameron2008bootstrap}", "Exact", r"Clustered het.\ $3x\nu$, $\beta_1{=}1$", r"\lean{Clust(30)}$\wedge$\lean{DesLp(4)}$\wedge$\lean{ols(1)} / \lean{exog}", f"{fmt(verdicts_by_id['cgm2008_het'])} / {fmt(verdicts_by_id['cgm2008_exog'])}"),
        (r"Pustejovsky \& Tipton~\cite{pustejovsky2018small}", "Adapt.", r"Random-slope, $t_5$", r"\lean{Clust(30)}$\wedge$\lean{DesLp(4)}$\wedge$\lean{ols(1)} / \lean{exog}", f"{fmt(verdicts_by_id['pt2018_panel'])} / {fmt(verdicts_by_id['pt2018_exog'])}"),
        (r"Godfrey~\cite{godfrey2006tests}", "Red.", r"Error law $\varepsilon\sim t_5$", r"\lean{InLp(4)}", fmt(verdicts_by_id["godfrey2006_t5"])),
        (r"Romano \& Wolf~\cite{romano2017wls}", "Exact", r"$x\sim\mathcal{U}(1,4)$, $u{=}x\varepsilon$, $\beta_1{=}0$", r"\lean{DesLp(4)}$\wedge$\lean{ols(0)} / \lean{exog}", f"{fmt(verdicts_by_id['rw2017_wls'])} / {fmt(verdicts_by_id['rw2017_exog'])}"),
        (
            r"Sun et al.~\cite{sun2020adaptive}",
            "Red.",
            r"Error law $t_{1.5}$",
            r"\lean{InLp(5/4)} / \lean{InLp(2)}",
            f"{fmt(verdicts_by_id['szf2020_ahr'])} / {fmt(verdicts_by_id['szf2020_ols'])}",
        ),
        (
            r"Lei et al.~\cite{lei2018conformal}",
            "Red.",
            r"i.i.d.\ $t_2$ error",
            r"\lean{RowExch} / \lean{InLp(2)}",
            f"{fmt(verdicts_by_id['lei2018_conformal'])} / {fmt(verdicts_by_id['lei2018_l2'])}",
        ),
        (
            r"Nie \& Wager~\cite{nie2021rlearner}",
            "Red.",
            r"A: $\tau{=}(x_1{+}x_2)/2$ vs.\ C: $\sigma(-(x_2{+}x_3))$",
            r"\lean{ate(1/2)} / \lean{ate(1)} / \lean{unconf}",
            f"{fmt(verdicts_by_id['nw2021_setup_a'])} / {fmt(verdicts_by_id['nw2021_setup_c'])} / {fmt(verdicts_by_id['nw2021_a_unconf'])}, {fmt(verdicts_by_id['nw2021_c_unconf'])}",
        ),
        (r"\texttt{DoubleML}~\cite{bach2022doubleml,chernozhukov2018dml}", "Red.", r"\texttt{make\_irm}: $\sigma(X^\top\beta)$", r"\lean{Supp(0.01,0.99)} / \lean{unconf}", f"{fmt(verdicts_by_id['doubleml_irm'])} / {fmt(verdicts_by_id['doubleml_irm_unconf'])}"),
        (r"Kang \& Schafer~\cite{kang2007demystifying}", "Exact", r"$\sigma(-Z_1{+}0.5Z_2{-}0.25Z_3{-}0.1Z_4)$", r"\lean{Supp(0.01,0.99)} / \lean{MAR}", f"{fmt(verdicts_by_id['ks2007_austin'])} / {fmt(verdicts_by_id['ks2007_mar'])}"),
        (r"Imbens \& Koles\'ar~\cite{imbens2016robust}", "Red.", r"Covariate law $\exp(\mathcal{N})$", r"\lean{InLp(4)}", fmt(verdicts_by_id["ik2016_lognormal"])),
    ]

    tex_lines = [
        r"\begin{tabular}{@{}lllll@{}}",
        r"\toprule",
        r"Source & Enc. & Encoded DGP & Contract & Verdict \\",
        r"\midrule",
    ]
    for src, enc, dgp_s, con_s, v_s in rows:
        tex_lines.append(f"{src} & {enc} & {dgp_s} & {con_s} & {v_s} \\\\")
    tex_lines += [r"\bottomrule", r"\end{tabular}"]

    tex_path = RESULTS_DIR / "rq5_literature.tex"
    tex_path.write_text("\n".join(tex_lines) + "\n")
    print(f"Wrote {json_path} and {tex_path} ({len(records)} checks, 0 unsound).")


if __name__ == "__main__":
    main()
