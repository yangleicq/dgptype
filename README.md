# DGPType

**A Lean-verified assumption checker for statistical data-generating processes.**

Paper: *DGPType: A Lean-Verified Assumption Checker for Statistical Data-Generating Processes*,
by Lei Yang, Fei Jiang, Tianyu Ding and Yi Wang, [arXiv:2612.06863](https://arxiv.org/abs/2612.06863)
([PDF](https://arxiv.org/pdf/2612.06863)). The LaTeX source is in [`paper/`](paper/).

Simulation studies evaluate statistical methods on data-generating processes (DGPs), but the
assumptions behind each method (overlap of propensity scores, finite moments, independent clusters,
the right target parameter) are rarely checked for the DGPs actually simulated. `dgptype` lets you
write a DGP and a *contract* (an assumption, or the population quantity an estimator targets) as
Python dataclasses. A checker written in Lean 4 and compiled to a native binary answers
`CERTIFIED`, `REFUTED` or `UNKNOWN`, and a Lean proof against a Mathlib measure-theoretic semantics
guarantees that `CERTIFIED` implies the contract and `REFUTED` implies its negation. No user proofs
are needed.

```python
from fractions import Fraction as F
from dgptype import Draw, HasSupport, Logistic, Normal, PropensityModel, TruncNormal, check

overlap = HasSupport(F(1, 20), F(19, 20))            # P(e(X) in [0.05, 0.95]) = 1
x = Draw("x", TruncNormal(0, 1, -2, 2))
check(PropensityModel(x, Logistic(x)), overlap)      # CERTIFIED
z = Draw("x", Normal(0, 1))
check(PropensityModel(z, Logistic(z)), overlap)      # REFUTED: a Gaussian index has full support
```

**New to `dgptype`?** Start with the tutorial notebook
[`examples/check_your_simulation.ipynb`](examples/check_your_simulation.ipynb): it checks overlap,
certifies a clustered regression, then shows how a small change to the error makes a simulation test
the wrong slope (62% coverage for an interval that covers the true slope 92% of the time), and how the checker flags it
before any data are drawn.

## Repository layout

| Path | Contents |
|---|---|
| [`lean/`](lean/) | Lean 4 project: the AST, the executable checker `check`, the soundness proofs, the concrete Mathlib model, and the `dgptype-check` JSON command-line tool |
| [`python/`](python/) | Python package `dgptype`: AST dataclasses, `check` (calls the Lean binary), the NumPy/SciPy sampler `sample`, and tests |
| [`examples/`](examples/) | Tutorial notebook |
| [`eval/`](eval/) | Evaluation scripts and their outputs (`eval/results/`) for the paper |
| [`artifact/`](artifact/) | `Dockerfile` and `reproduce.sh`, which rebuild the proofs and rerun every check and experiment |
| [`paper/`](paper/) | LaTeX source of the paper (PDF on [arXiv](https://arxiv.org/abs/2612.06863)) |
| [`.github/workflows/`](.github/workflows/) | CI: platform wheels, the proofs and the axiom audit |

## Installation

### Use the checker (no Lean needed)

Platform wheels bundle the compiled checker for macOS 11 or later (Apple silicon and Intel) and
Linux (x86-64 and ARM64). They are built by CI and attached to each
[GitHub release](../../releases). With Python 3.12 or later:

```bash
pip install dgptype-<version>-<platform>.whl
```

The bundled binary is compiled from `lean/`, and the soundness proof is about that code, so you do
not need Lean to use the checker; you need it only to check the proofs yourself.

### Build from source and check the proofs

Requirements: [elan](https://github.com/leanprover/elan) (the Lean toolchain is pinned in
`lean/lean-toolchain`) and [uv](https://docs.astral.sh/uv/) with Python 3.12 or later.

```bash
cd lean
lake exe cache get     # prebuilt Mathlib (otherwise lake builds Mathlib from source, which takes hours)
lake build             # all proofs + the dgptype-check binary
cd ../python
uv sync
uv run pytest -q
```

`lake build` produces `lean/.lake/build/bin/dgptype-check`, which the Python package finds
automatically. To build only the checker, without compiling Mathlib, run `lake build dgptype-check`
(about a minute; on macOS set `MACOSX_DEPLOYMENT_TARGET=11.0` first). `cd python && uv build --wheel`
then produces a platform wheel that bundles it. The package looks for the binary in the
`DGPTYPE_CHECK` environment variable, then in the wheel, then in `lean/.lake/build/bin/`.

---

## User's manual

### Big picture

```mermaid
%%{init: {"flowchart": {"wrappingWidth": 320}}}%%
flowchart LR
    P["One-time Lean proof<br/>CERTIFIED ⇒ the contract holds<br/>REFUTED ⇒ the contract fails"]
    Q["Your DGP + contract<br/>(Python)"] --> C["dgptype-check<br/>(compiled from Lean)"]
    P -.->|"is about this code"| C
    C --> V{"Verdict"}
    V -->|CERTIFIED| S["Simulate with<br/>dgptype.sample"]
    V -->|"REFUTED, UNKNOWN,<br/>INVALID_INPUT"| F["Revise the DGP<br/>or the contract"]
```

You describe a DGP and a contract in Python. The compiled Lean checker validates the query and
answers with a verdict. The soundness proof is done once, offline, against a Mathlib model built
from infinite product measures; it covers the exact `check` function the binary runs, so using the
checker needs no proofs from you. Once a DGP is certified, `dgptype.sample` draws datasets from it.

---

### 1. Mental Model & Verdicts

Every call `check(dgp, contract)` returns one of four `Verdict` values:

| Verdict | Meaning | Guarantee |
|---|---|---|
| `Verdict.CERTIFIED` | The contract **holds** under the canonical Mathlib probability semantics of `dgp`. | Mechanized theorem (`check_sound_canonical`) |
| `Verdict.REFUTED` | The contract **fails** (its negation holds) under the canonical semantics of `dgp`. | Mechanized theorem (`check_refute_sound_canonical`) |
| `Verdict.UNKNOWN` | The checker could neither prove nor disprove the contract (incompleteness, not an error). | Safe fallback |
| `Verdict.INVALID_INPUT` | Malformed AST, out-of-domain parameter, conflicting draw-ID types, or a `Center(e)` sub-expression proved non-integrable ($e \notin L^1$). | Rejected before analysis |

#### Trust Boundary
- **Proved in Lean 4 (zero `sorry`, standard axioms `[propext, Classical.choice, Quot.sound]`):** the executable checker function `check` against the Mathlib product-measure denotation in `DGPType/Model/`.
- **Sampling:** `Sampling.compile_joint_law` proves the joint distribution of the ideal row sampling plan (see §7). The Lean compiler/runtime, JSON bridge, Python interpreter for the plan, random generators and floating-point arithmetic remain outside the proof.
- **What `CERTIFIED` is about:** a statement about the law of the DGP, such as an assumption or the population quantity an estimator targets. Properties of estimators (finite-sample bias, standard errors, interval coverage) are what a simulation study then measures.

---
### 2. Quickstart


```python
from fractions import Fraction as F
from dgptype import (
    Add, ClusterIndep, ClusterLinear, Conj, DesignInLp, Draw,
    Exp, HasSupport, Logistic, Mul, NamedTarget, Normal,
    PropensityModel, Scale, SqrtScale, StudentT, Tanh,
    TruncNormal, Verdict, check,
)

# 1. Propensity overlap: bounded vs. unbounded covariate
overlap = HasSupport(F(1, 20), F(19, 20))
# Two alternative covariates, used in two separate DGPs. The Python names differ; the draw ID
# "x" may repeat across DGPs, but within one DGP an ID must always carry the same law.
x_bdd = Draw("x", TruncNormal(0, 1, -2, 2))
x_unbdd = Draw("x", Normal(0, 1))

assert check(PropensityModel(x_bdd, Logistic(x_bdd)), overlap) is Verdict.CERTIFIED
assert check(PropensityModel(x_unbdd, Logistic(x_unbdd)), overlap) is Verdict.REFUTED

# 2. Heteroskedastic clustered linear regression
x = Add(SqrtScale(F(1, 2), Draw("a", Normal(0, 1))),
        SqrtScale(F(1, 2), Draw("w", Normal(0, 1))))
eps = SqrtScale(F(3, 5), Draw("e", StudentT(5)))
u = Mul(Exp(Scale(F(1, 2), Tanh(x))), eps)
q = ClusterLinear([10] * 40, cluster_ids=["a"], beta0=1, beta1=F(3, 2), x=x, u=u)

contract = Conj(
    ClusterIndep(40),
    Conj(NamedTarget("ols_slope", F(3, 2)), DesignInLp(4)),
)
assert check(q, contract) is Verdict.CERTIFIED
```

---

### 3. Numbers, Draws, Distributions & Expressions

#### Release note (v0.3.0): endogenous regressions are refuted
`NamedTarget("ols_slope", v)` used to return `UNKNOWN` whenever the error was correlated with the regressor. It now returns `REFUTED` when the checker can prove the direction in which the correlation shifts the slope, that is, when all correlated terms of the error push it the same way (and, for `LinearClustered`, the regressor is cluster-level): adding $0.1\,w^3$ to the error, with $w$ a component of $x$, puts the slope above $\beta_1$, so $\beta_1$ and every smaller value are refuted. Larger values stay `UNKNOWN`, since the size of the shift is not computed.

#### Release note (v0.3.0): NumPy integers are exact
NumPy integer parameters are converted exactly. They used to pass through `float`, which rounded values above $2^{53}$ and could refute a true claim.

#### Release note (v0.2.0): more refutations
Four kinds of false claims that used to return `UNKNOWN` now return `REFUTED`: `ClusterIndep(min_G)` on a design with fewer clusters; a wrong `NamedTarget` value when the checker derives the true one; `ols_coef`, `median_coef` or `HuberCoef` when a required moment is provably missing; and `RowExchangeable` on `TwoSample` arms with provably different laws.

#### Release note (v0.2.0): integer sizes and indices
Checking and sampling now require integers for sample, cluster and block sizes, dimensions, replicate counts and contract indices. Python integers and NumPy integers such as `np.int64(1000)` work. Python and NumPy booleans raise `TypeError`, as do floats even when they represent whole numbers: use `GLM(1000, ...)` rather than `GLM(1e3, ...)`. This also applies to `PotentialOutcomes` and `BanditOPE`. Previously, some designs silently truncated fractional sizes, so `TwoSample(2.7, 3, ...)` could be checked as if the first arm had two observations.

#### Exact Rational Parameters (`RatLike`)
Rational parameters accept `int`, `Fraction`, `str` (e.g. `"1/3"`), or `float` (converted via `Fraction(repr(float(x)))`). **Prefer `int` or `fractions.Fraction(p, q)`** to avoid binary floating-point rounding (e.g., use `F(1, 3)` instead of `1/3`).

#### Draw Identity & Independence (`Draw(id, dist)`)
- **Python names are not IDs:** in `x = Draw("x", Normal(0, 1))`, `x` is an ordinary Python variable holding the AST node and `"x"` is the draw's ID. Python substitutes the node wherever `x` is used, so `PropensityModel(x, Logistic(x))` is the tree `PropensityModel(Draw("x", …), Logistic(Draw("x", …)))`; the checker, the Lean semantics and the sampler never see the name `x`, and the two occurrences are one random variable because they carry the same ID (and law). `y = Draw("x", Normal(0, 1))` is the same random variable as `x`, and `x = Draw("z", Normal(0, 1))` is a different one. Naming the variable after its ID is only a convention.
- **Same `id` within a row** = the **same** random variable (shared draw).
- **Distinct `id`s** = **mutually independent** random variables.
- **Global consistency rule:** every occurrence of the same `id` anywhere in a DGP **and in the contract** must declare the **exact same `dist`**; otherwise `check` returns `INVALID_INPUT` (even inside `Scale(0, ...)`). Expressions inside a contract (e.g. `CondIndep`) therefore denote the same variables as in the DGP.
- **Reserved ID:** `"cox.t"` is the event-time draw of `SurvivalCox`, with law `Gamma(1)`. A `SurvivalCox` DGP may not use it, and a contract may name it only with that law; anything else returns `INVALID_INPUT`.
- **Cluster-level draws:** in `ClusterLinear`, IDs listed in `cluster_ids` are drawn once per cluster; in `Clustered`, the draws of `e_cluster`; in `LinearClustered`, the draws of `e_u` and, with `x_level="cluster"`, of `e_x`. All other IDs are drawn afresh per row.

#### Primitive Distributions (7)

| Constructor | Law & Domain Constraint | Moments & Support |
|---|---|---|
| `Normal(mu=0, sigma=1)` | $\mathcal{N}(\mu, \sigma^2)$, $\sigma > 0$ | All $L^p$ ($p < \infty$), unbounded |
| `TruncNormal(mu=0, sigma=1, a=-2, b=2)` | Normal truncated to $[a, b]$, $\sigma > 0$, $a < b$ | $L^\infty$, support $[a, b]$ |
| `StudentT(nu)` | Student-$t_\nu$, $\nu > 0$ ($\nu = 1$ is Cauchy) | $L^p \iff p < \nu$, unbounded |
| `Uniform(a=0, b=1)` | $\mathrm{Uniform}(a, b)$, $a < b$ | $L^\infty$, support $[a, b]$ |
| `Bernoulli(p=F(1, 2))` | $\mathrm{Bernoulli}(p)$, $0 \le p \le 1$ | $L^\infty$, support $[0, 1]$ |
| `Gamma(k)` | $\mathrm{Gamma}(\text{shape}=k, \text{rate}=1)$, $k > 0$ ($k=1$ is $\mathrm{Exp}(1)$) | All $L^p$, support $[0, \infty)$ |
| `Categorical(probs)` | Discrete on $\lbrace 0, \dots, K-1 \rbrace$, $q_i \ge 0$, $\sum q_i = 1$, $K \ge 1$ | $L^\infty$, support $[0, K-1]$ |

**Common derived distributions:**
- **Lognormal:** `Exp(Draw("z", Normal(mu, sigma)))` (certified in all $L^p$ via Gaussian MGF)
- **Exponential($\lambda$):** `Scale(F(1, lam), Draw("g", Gamma(1)))`
- **$\chi^2_d$:** `Scale(2, Draw("g", Gamma(F(d, 2))))`
- **Laplace($0, b$):** `Scale(b, Add(Draw("g1", Gamma(1)), Scale(-1, Draw("g2", Gamma(1)))))`
- **Rademacher ($\pm 1$):** `Add(Const(-1), Scale(2, Draw("b", Bernoulli(F(1, 2)))))`
- **Correlated Gaussians:** `SqrtScale(rho, f) + SqrtScale(1 - rho, e_i)` sharing `f = Draw("f", Normal(0, 1))`

#### Expression Combinators (15)

| Constructor | Meaning | Notes / Constraints |
|---|---|---|
| `Draw(id, dist)` | Primitive random draw | Same `id` must have same `dist` |
| `Const(c)` | Constant $c$ | Deterministic |
| `Add(e1, e2)` | $e_1 + e_2$ | Minkowski for $L^p$; independent sums preserve $L^p$/$L^\infty$ failures |
| `Scale(c, e)` | $c \cdot e$ | Exact rational scaling |
| `SqrtScale(c, e)` | $\sqrt{c} \cdot e$ | Requires $c \ge 0$; expresses irrational SDs with rational ASTs |
| `Mul(e1, e2)` | $e_1 \cdot e_2$ | Uses boundedness, independence (disjoint IDs), or Hölder ($2p$); `Mul(e, e)` refutes $L^p$ iff $e \notin L^{2p}$ |
| `Logistic(e)` | $\sigma(e) = (1 + e^{-e})^{-1}$ | Bounded in $[0, 1]$; rational enclosure via $e^t \le 3^{\lceil t \rceil}$ |
| `Clip(e, a, b)` | $\max(a, \min(b, e))$ | Requires $a \le b$; bounded in $[a, b]$ |
| `Tanh(e)` | $\tanh(e)$ | Bounded in $[-1, 1]$; odd |
| `Exp(e)` | $\exp(e)$ | Finite $L^p$ for affine normal + bounded `e`; refutes `Bounded` if `e` has full support |
| `Abs(e)` | $\|e\|$ | Preserves $L^p$ membership and failure |
| `Ncdf(e)` | $\Phi(e)$ (standard normal CDF) | Bounded in $[0, 1]$; symmetric about $1/2$ if `e` is symmetric about $0$ |
| `Sin(e)` | $\sin(e)$ | Bounded in $[-1, 1]$; odd |
| `Ind(e, c)` | $\mathbf{1}\lbrace e > c \rbrace$ | Bounded in $[0, 1]$ |
| `Center(e)` | $e - \mathbb{E}[e]$ | **Precondition:** requires $e \in L^1$. If $e \notin L^1$ is proved (e.g. `Center(Abs(StudentT(1)))`), returns `INVALID_INPUT`; if $L^1$ cannot be established, returns `UNKNOWN`. |

---

### 4. DGP Constructors

#### Single-Observation, i.i.d. & Clustered Designs
- `ScalarDGP(expr)` — single random variable `expr`.
- `IID(n, expr)` — `n >= 1` i.i.d. rows of `expr`.
- `IIDVec(n, exprs)` — `n >= 1` i.i.d. vector rows `(e_0, ..., e_{k-1})` whose components may share draws within a row.
- `Clustered(G, m, x_level, e_cluster, e_row)` — `G >= 1` clusters of size `m >= 1` with rows `e_cluster + e_row`; the draws of `e_cluster` are shared within a cluster (`x_level` in `{"cluster", "within_cluster"}`; it does not change the rows).
- `ConstantBroadcast(G, m, dist)` — one global draw from `dist` copied into all `G * m` rows (exchangeable, but **not** cluster-independent for $G \ge 2$ and non-degenerate `dist`).
- `LinearClustered(G, m, x_level, beta0, beta1, e_x, e_u, e_e)` — balanced clustered linear regression $y = \beta_0 + \beta_1 x + u + e$ (`x_level` in `{"cluster", "within_cluster"}`; `e_u` is cluster-level, `e_x` too when `x_level="cluster"`).
- `ClusterLinear(sizes, cluster_ids, beta0, beta1, x, u)` — general unbalanced clustered regression $y = \beta_0 + \beta_1 x + u$ with cluster sizes `sizes` (each $\ge 1$) and cluster-level draw IDs `cluster_ids`.

#### Vector Regression & Generalized Linear Models
- `LinearVec(n, xs, beta0, beta, u)` — `n >= 1` i.i.d. rows with $K \ge 1$ regressors `xs` and $y = \beta_0 + \sum_{k=1}^K \beta_k x_k + u$ (`u` may share draws with `xs` for heteroskedasticity).
- `GlmVec(n, family, xs, beta0, beta)` — `n >= 1` i.i.d. GLM rows with `family` being:
  - `GlmFamily("binomial_logit")` — $y \mid x \sim \mathrm{Bernoulli}(\sigma(\eta))$
  - `GlmFamily("poisson_log")` — $y \mid x \sim \mathrm{Poisson}(e^\eta)$
  - `GlmFamily("nb2_log", theta=...)` — Negative Binomial NB2 ($\theta > 0$, $\mathrm{Var}(y \mid x) = \mu + \mu^2/\theta$)
- `GLM(n, e_x, e_eta, beta1)` — simplified scalar GLM record (used with declared-coefficient + bounded-predictor check `glm_slope`).

#### Causal Inference, Bandits & Two-Sample Designs
- `PropensityModel(e_x, e_prop)` — covariate `e_x` and propensity score `e_prop` (primary expression is `e_prop`).
- `PotentialOutcomes(n, e_x, e_prop, e_y0, e_y1)` — `n >= 1` i.i.d. units with propensity `e_prop` and potential outcomes `e_y0`, `e_y1`.
- `TwoSample(n1, n2, e1, e2)` — two independent arms of sizes `n1 >= 1`, `n2 >= 1`.
- `BanditOPE(n, e_prop, e_reward)` — continuous-expression off-policy evaluation (`n >= 1`).
- `Bandit(n, context_probs, logging, target, reward_means)` — exact rational tabular contextual bandit ($C$ contexts, $K$ actions; probability vectors must be non-negative and sum to 1).

#### Multiple Testing, Time Series, Survival, Multinomial & Covariate Shift
- `GaussianPValues(m, mu, block_sizes, rho)` — `m >= 1` one-sided Gaussian $p$-values $p_i = 1 - \Phi(z_i)$ with $z_i \sim \mathcal{N}(\mu_i, 1)$, within-block correlation $\rho$ ($-1 < \rho < 1$, and $1 + (b-1)\rho \ge 0$ for every block size $b$ when $\rho < 0$; $\mu_i = 0$ marks a null).
- `AR1(n, phi, eps)` — first-order autoregression $X_t = \phi X_{t-1} + \varepsilon_t$ (`n >= 1`).
- `SurvivalCox(n, xs, beta0, beta, e_censor)` — right-censored Cox PH design (`n >= 1`, $K \ge 1$ covariates, censoring variable `e_censor`).
- `MultinomialLogit(n, xs, etas)` — $K$-class multinomial logit with baseline $\eta_0 = 0$ and `etas = [eta_1, ..., eta_{K-1}]` (`len(etas) >= 1`).
- `WeightedCovShift(n, e_x, e_w)` — covariate-shift design with covariate `e_x` and likelihood-ratio weight `e_w`.

---

### 5. Contracts Reference

Combine any contracts with `Conj(c1, c2)` (certifies iff both certify; refutes if either refutes), or target a single coordinate of `IIDVec` with `Component(j, c)` (0-based `j`).

| Contract | Applicable DGPs | Mathematical Meaning | Refutation Behavior |
|---|---|---|---|
| `HasSupport(lo, hi)` | Scalar / primary-expr DGPs | $\Pr(e \in [\text{lo}, \text{hi}]) = 1$ | Refutes when primitive support exceeds bounds or $\sigma(e)$ with full-support $e$ and strict bounds |
| `InLp(p)` | Scalar / primary-expr DGPs | $e \in L^p$ ($p \ge 1$) | Refutes $t_\nu$ ($p \ge \nu$), non-zero scales, independent sums, and self-squares $e \cdot e$ |
| `Bounded()` | Scalar / primary-expr DGPs | $e \in L^\infty$ | Refutes Normal, $t_\nu$, Gamma, independent sums, and $\exp(e)$ with full-support $e$ |
| `DesignInLp(p)` | `ClusterLinear` | $x \in L^p \land u \in L^p$ | Refutes if either $x$ or $u$ is refuted in $L^p$ |
| `RowExchangeable()` | Row / vector / two-sample / Cox / multinomial | Joint law invariant under all row permutations | Refutes `TwoSample` when `EqualLaw` is refuted |
| `ClusterIndep(min_G)` | Clustered / row / vector / two-sample / Cox / multinomial | At least `min_G` mutually independent clusters | Refutes designs with fewer than `min_G` clusters (rows for i.i.d. designs), and `ConstantBroadcast` for $G \ge 2$ and non-degenerate `dist` |
| `Gaussian()` | Scalar / primary-expr DGPs | $e \sim \mathcal{N}(\mu, v)$ ($v \ge 0$) | Refutes bounded non-degenerate expressions |
| `JointlyGaussian()` | `IIDVec` | Every linear combination of row components is Gaussian | Refutes if any component is bounded non-degenerate |
| `Symmetric(center)` | Scalar / primary-expr DGPs | $e - c =_d c - e$ | Refutes if a different exact center of symmetry is derived |
| `EqualLaw()` | `TwoSample` | $e_1 =_d e_2$ | Refutes when exact means or exact independent-normal variances differ |
| `EqualScale()` | `TwoSample` | $e_1, e_2 \in L^2 \land \mathrm{Var}(e_1) = \mathrm{Var}(e_2)$ | Refutes when exact variances differ |
| `NullsUniform()` | `GaussianPValues` | $p_i \sim \mathrm{U}[0, 1]$ for all $\mu_i = 0$ | — |
| `Prds()` | `GaussianPValues` | Strong Benjamini–Yekutieli PRDS on nulls | Refutes when $\rho < 0$ and some null shares a block with another coordinate |
| `Overlap(eta)` | `Bandit`, `MultinomialLogit` | $\eta > 0$ and $\mu(a \mid c) \ge \eta$ (`Bandit`, exact) or $\mathrm{softmax}_k(0, \eta_1, \dots) \ge \eta$ a.s. (`MultinomialLogit`) | Refutes $\eta \le 0$, any supported $\mu(a \mid c) < \eta$ (`Bandit`), or 2-class full-support `MultinomialLogit` |
| `NamedTarget("ols_slope", v)` | `ClusterLinear`, `LinearClustered` | Per-row $x, y \in L^2$, $\mathrm{Var}(x) \ne 0$, $\mathrm{Cov}(x, y) = v\mathrm{Var}(x)$ | Refutes $v \ne \beta_1$ when the slope is identified; for an endogenous error whose terms are uncorrelated with $x$ or strictly monotone in $x$ or in a draw of $x$, refutes $v \le \beta_1$ if all correlated terms make $\mathrm{Cov}(x, u) > 0$ and $v \ge \beta_1$ if all make it $< 0$ (`LinearClustered`: cluster-level regressor only) |
| `NamedTarget("ate", v)` | `PotentialOutcomes` | $\exists \eta > 0$ with $\Pr(\eta \le e_p \le 1-\eta) = 1$ **and** $\mathbb{E}[Y(1) - Y(0)] = v$ | Refutes full-support logistic propensity (overlap conjunct fails), or a wrong $v$ under overlap when the mean contrast is known exactly |
| `NamedTarget("mean_diff", v)` | `TwoSample` | $e_1, e_2 \in L^1$ and $\mathbb{E}[e_1] - \mathbb{E}[e_2] = v$ | Refutes a wrong $v$ when the means are known exactly |
| `NamedTarget("mean", v)` | `IID` | $e \in L^1$ and $\mathbb{E}[e] = v$ | Refutes a wrong $v$ when the mean is known exactly |
| `NamedTarget("glm_slope", v)` | `GLM` | Declared coefficient $v = \beta_1$ plus $\eta \in L^\infty$ (no score equation; use `GlmVec` for score identification) | Refutes unbounded $\eta$, or $v \ne \beta_1$ when $\eta$ is bounded |
| `NamedTarget("policy_value", v)` | `Bandit`, `BanditOPE` | Uniform logging overlap **and** IPW / reward mean $= v$ | `Bandit`: refutes wrong value or $\mu(a \mid c) = 0 < \pi(a \mid c)$; returns `UNKNOWN` if $\mu(a \mid c) = \pi(a \mid c) = 0$. `BanditOPE`: refutes full-support logistic propensity, or a wrong $v$ under overlap when the reward mean is known exactly |
| `NamedCoef("ols_coef", j, v)` | `LinearVec` | $\tilde x = (1, x) \in L^2$, $y \in L^2$, unique root $b$ of normal equations, $b_j = v$ (`j=0` intercept) | Refutes wrong $v$, $j > K$, constant regressor, duplicate regressors, or a regressor or error not in $L^2$ |
| `NamedCoef("median_coef", j, v)` | `LinearVec` | $\tilde x \in L^1$, unique root $b$ of sign-score $\mathbb{E}[\tilde x\,\mathrm{sgn}(y - \tilde x^\top b)] = 0$ ($\mathrm{sgn}(0)=0$), $b_j = v$ (note: differs from median regression at atoms) | Refutes wrong $v$, $j > K$, constant regressor, duplicate regressors, or a regressor not in $L^1$ |
| `HuberCoef(k, j, v)` | `LinearVec` | Same as `median_coef` with $\psi_k(t) = \max(-k, \min(k, t))$, $k > 0$ | Refutes wrong $v$, $j > K$, constant regressor, duplicate regressors, or a regressor not in $L^1$ |
| `NamedCoef("glm_coef", j, v)` | `GlmVec` | Integrable score, unique root $b$ of GLM score equation, $b_j = v$ | Refutes wrong $v$ under identification conditions (out-of-range $j > K$ returns `UNKNOWN`) |
| `Stationary()` | `AR1` | Stability & innovation-moment condition: $\|\phi\| < 1 \land \varepsilon \in L^2$ | Refutes $\|\phi\| \ge 1$ or $\varepsilon \notin L^2$ |
| `IndepCensoring()` | `SurvivalCox` | Non-informative censoring $C \perp T \mid X$ for the censoring time $C$ and the event time $T = E\,e^{-\eta}$ ($E \sim \mathrm{Exp}(1)$, reserved ID `"cox.t"`), $C \ge 0$ a.s., $\eta \in L^\infty$. Censoring may depend on the covariates | Refutes unbounded $\eta$ |
| `CondIndep(a, b, c)` | Any (expressions share IDs with the DGP) | $A \perp B \mid C$ for the vectors of expressions `a`, `b`, `c` (Mathlib `CondIndepFun`). Conditioning is on the **value** of each expression in `c` | Refutes when a non-degenerate expression independent of $C$ is on both sides, or by a covariance witness: parts of some $a$, $b$ left after removing functions of $C$ are affine in shared finite-variance draws with same-sign coefficient products (e.g. $Z + A$ vs $Z + B$) |
| `Dependent(a, b, c)` | Any | $\neg(A \perp B \mid C)$: the negation of `CondIndep` (confounding present, a random effect, informative censoring). Certified by the refutation rules of `CondIndep` | Refutes when `CondIndep` would certify (disjoint remaining draws); dependence only through nonlinear maps ($X$ vs $X^2$) stays `UNKNOWN` |
| `MeanIndep(e, c, m)` | Any | $e \in L^1$ and $\mathbb{E}[e \mid C] = m$ a.s. (regression exogeneity $\mathbb{E}[u \mid x] = 0$) | Refutes when a different constant conditional mean is derived |
| `ClusterCondIndep(c)` | Designs with rows (`Clustered`, `ClusterLinear`, `LinearClustered`, `IID`, …) | In every cluster, the rows $(x_j, y_j)$ are mutually conditionally independent given the values of `c` (Mathlib `iCondIndepFun`). `c` should read only cluster-level draws, e.g. a random intercept | — (no refutation rule yet: rows sharing an unconditioned cluster draw give `UNKNOWN`) |
| `WeightedExchangeable()` | `WeightedCovShift` | Weight positivity & integrability: $w > 0$ a.s. and $w \in L^1$ | Refutes $w \notin L^1$ |
| `NonDegenerate()` | Scalar / primary-expr DGPs | The law of $e$ is not a point mass | Refutes expressions without draws (constants) |
| `Correlated(a, b)` | Any (expressions share IDs with the DGP) | $a, b \in L^2$ and $\mathrm{Cov}(a, b) \ne 0$ (instrument relevance) | Refutes when `a` and `b` share no draw (independent, so uncorrelated) |
| `FullRankDesign()` | `LinearVec`, `GlmVec` | $1, x_1, \dots, x_K$ affinely independent a.s. (identification) | Refutes a constant or a repeated regressor |
| `SubGaussian(c)` | Scalar / primary-expr DGPs | $\mathbb{E}\,e^{t(e - \mathbb{E} e)} \le e^{c t^2 / 2}$ for all $t$ (Mathlib `HasSubgaussianMGF`). Certified for normals ($\sigma^2$), bounded expressions (Hoeffding $(b-a)^2/4$), scalings ($k^2 c$) and independent sums (proxies add) | Refutes a missing $L^p$ moment (Student-$t$) or a normal draw with $c < \sigma^2$; Gamma stays `UNKNOWN` |
| `NoAtoms()` | Scalar / primary-expr DGPs | $\Pr(e = c) = 0$ for every $c$ (no ties) | Refutes finitely valued expressions (Bernoulli, categorical, indicators); clipping stays `UNKNOWN` |
| `Lipschitz(e, xs, L)` | Any | $\lvert e(\omega) - e(\omega')\rvert \le L \max_i \lvert x_i(\omega) - x_i(\omega')\rvert$: `e` is an `L`-Lipschitz function of the inputs `xs` (constants: $\sigma$ ¼; `Tanh`, `Sin`, `Abs`, `Clip` 1; `Scale(c, ·)` $\lvert c\rvert$; sums add) | — (`exp`, products and noise draws give `UNKNOWN`) |

---

### 6. Worked Examples

#### A. Multi-Regressor OLS, Median (Sign-Score), Huber, and GLM Identification

```python
from fractions import Fraction as F
from dgptype import (
    Draw, GlmFamily, GlmVec, HuberCoef, LinearVec, NamedCoef,
    Normal, StudentT, Uniform, Verdict, check,
)

x1 = Draw("x1", Uniform(-1, 1))
x2 = Draw("x2", Normal(0, 1))
u = Draw("u", StudentT(5))  # symmetric about 0, in L^2

reg = LinearVec(n=200, xs=(x1, x2), beta0=F(1, 2), beta=(2, -1), u=u)
assert check(reg, NamedCoef("ols_coef", 1, 2)) is Verdict.CERTIFIED
assert check(reg, NamedCoef("ols_coef", 1, 3)) is Verdict.REFUTED
assert check(reg, NamedCoef("median_coef", 2, -1)) is Verdict.CERTIFIED
assert check(reg, HuberCoef(k=F(1345, 1000), j=0, val=F(1, 2))) is Verdict.CERTIFIED

# Poisson GLM with bounded covariates
glm = GlmVec(n=200, family=GlmFamily("poisson_log"), xs=(x1,), beta0=0, beta=(F(1, 2),))
assert check(glm, NamedCoef("glm_coef", 1, F(1, 2))) is Verdict.CERTIFIED
assert check(glm, NamedCoef("glm_coef", 1, 1)) is Verdict.REFUTED
```

#### B. Multiple Testing (`GaussianPValues`)

```python
from fractions import Fraction as F
from dgptype import GaussianPValues, NullsUniform, Prds, Verdict, check

# Positive equicorrelation: nulls are U[0,1] and satisfy strong PRDS
pv_pos = GaussianPValues(m=4, mu=(0, 0, 2, 2), block_sizes=(2, 2), rho=F(1, 2))
assert check(pv_pos, NullsUniform()) is Verdict.CERTIFIED
assert check(pv_pos, Prds()) is Verdict.CERTIFIED

# Negative correlation sharing a block with a null: PRDS is REFUTED
pv_neg = GaussianPValues(m=4, mu=(0, 0, 2, 2), block_sizes=(2, 2), rho=F(-1, 2))
assert check(pv_neg, NullsUniform()) is Verdict.CERTIFIED
assert check(pv_neg, Prds()) is Verdict.REFUTED
```

#### C. AR(1), Cox PH, Multinomial Logit & Covariate Shift

```python
from fractions import Fraction as F
from dgptype import (
    AR1, Draw, Exp, Gamma, IndepCensoring, MultinomialLogit,
    Normal, Overlap, Scale, Stationary, StudentT, SurvivalCox,
    Uniform, Verdict, WeightedCovShift, WeightedExchangeable, check,
)

# AR(1) stability & L^2 innovation
assert check(AR1(100, F(1, 2), Draw("e", Normal(0, 1))), Stationary()) is Verdict.CERTIFIED
assert check(AR1(100, 1, Draw("e", Normal(0, 1))), Stationary()) is Verdict.REFUTED      # unit root
assert check(AR1(100, F(1, 2), Draw("e", StudentT(2))), Stationary()) is Verdict.REFUTED  # eps not in L^2

# Cox PH censoring & bounded log-hazard
x = Draw("x", Uniform(-1, 1))
c = Draw("c", Gamma(2))
assert check(SurvivalCox(100, [x], 0, [F(1, 2)], c), IndepCensoring()) is Verdict.CERTIFIED

# Multinomial logit overlap (3 classes, bounded predictors)
eta1 = Scale(F(1, 2), x)
eta2 = Scale(F(-1, 2), x)
assert check(MultinomialLogit(100, [x], [eta1, eta2]), Overlap(F(1, 30))) is Verdict.CERTIFIED

# Covariate-shift importance weights (positive & L^1)
z = Draw("z", Normal(0, 1))
assert check(WeightedCovShift(100, z, Exp(Scale(F(1, 2), z))), WeightedExchangeable()) is Verdict.CERTIFIED
```

#### D. Dependence: Unconfoundedness, Exogeneity, Random Effects

```python
from fractions import Fraction as F
from dgptype import (
    IID, Add, ClusterCondIndep, ClusterLinear, Clustered, CondIndep, Dependent, Draw, Exp, Ind,
    Logistic, MeanIndep, Mul, Normal, Scale, Uniform, Verdict, check,
)

x, u = Draw("x", Normal(0, 1)), Draw("u", Uniform(0, 1))
e0, e1, v = Draw("e0", Normal(0, 1)), Draw("e1", Normal(0, 1)), Draw("v", Normal(0, 1))
w = Ind(Add(Logistic(x), Scale(-1, u)), 0)          # treatment W | X ~ Bernoulli(sigma(X))
y0, y1 = Add(x, e0), Add(Scale(2, x), e1)
q = IID(500, x)

# Unconfoundedness (Y(0), Y(1)) ⊥ W | X: separate noise -> CERTIFIED
assert check(q, CondIndep([w], [y0, y1], [x])) is Verdict.CERTIFIED
# An unobserved confounder v in both treatment and outcome -> not certified
w_conf = Ind(Add(Logistic(Add(x, v)), Scale(-1, u)), 0)
assert check(q, CondIndep([w_conf], [Add(y1, v)], [x])) is Verdict.UNKNOWN
# Invalid instrument Z = z + v with confounder v: Cov(Z, v) = 1 -> REFUTED (covariance witness)
z = Draw("z", Normal(0, 1))
assert check(q, CondIndep([Add(z, v)], [v], [x])) is Verdict.REFUTED
# Confounding is present (proved, not just "not certified") for a linear treatment score
t = Add(x, Add(v, Draw("ut", Normal(0, 1))))
assert check(q, Dependent([t], [Add(y1, v)], [x])) is Verdict.CERTIFIED

# Exogeneity E[h(X) e | X] = 0 for a heteroskedastic error (not independent of X)
h = Exp(Scale(F(1, 2), Logistic(x)))
assert check(q, MeanIndep(Mul(h, e0), [x], 0)) is Verdict.CERTIFIED

# Random effects: rows of a cluster are independent given the random intercept a
a = Draw("a", Normal(0, 1))
assert check(Clustered(20, 5, "cluster", a, e0), ClusterCondIndep([a])) is Verdict.CERTIFIED
assert check(Clustered(20, 5, "cluster", a, e0), ClusterCondIndep([])) is Verdict.UNKNOWN
# ... and the shared intercept makes two observations dependent unless we condition on it
assert check(q, Dependent([Add(a, e0)], [Add(a, e1)])) is Verdict.CERTIFIED
assert check(q, Dependent([Add(a, e0)], [Add(a, e1)], [a])) is Verdict.REFUTED
# Random intercept a and random slope b: conditioning needs both
b = Draw("b", Normal(0, 1))
q2 = ClusterLinear([5] * 10, ["a", "b"], 1, 2, x, Add(a, Add(Mul(b, x), e1)))
assert check(q2, ClusterCondIndep([a, b])) is Verdict.CERTIFIED
assert check(q2, ClusterCondIndep([a])) is Verdict.UNKNOWN
```

Conditioning is on the **value** of each conditioning expression, not on its draws: with `X = x1 + x2`, a treatment depending on `x1` alone is **not** certified independent of an outcome that also uses `x1`, because knowing `X` does not reveal `x1`.

#### E. Regularity: Tails, Ties, Relevance, Identification, Smoothness

```python
from fractions import Fraction as F
from dgptype import (
    Add, Bernoulli, Correlated, Draw, FullRankDesign, LinearVec, Lipschitz, Logistic, NoAtoms,
    NonDegenerate, Normal, ScalarDGP, Scale, Sin, StudentT, SubGaussian, Uniform, Verdict, check,
)

x, z, v = Draw("x", Normal(0, 1)), Draw("z", Normal(0, 1)), Draw("v", Normal(0, 1))
u = Draw("u", Uniform(-1, 1))

# Sub-Gaussian noise for concentration bounds: N(0,1) + U[-1,1] has proxy 1 + 1 = 2
assert check(ScalarDGP(Add(x, u)), SubGaussian(2)) is Verdict.CERTIFIED
assert check(ScalarDGP(Draw("t", StudentT(3))), SubGaussian(100)) is Verdict.REFUTED

# No ties: continuous noise added to a coin has no atoms; the coin alone does
coin = Draw("b", Bernoulli(F(1, 2)))
assert check(ScalarDGP(Add(x, coin)), NoAtoms()) is Verdict.CERTIFIED
assert check(ScalarDGP(coin), NoAtoms()) is Verdict.REFUTED
assert check(ScalarDGP(x), NonDegenerate()) is Verdict.CERTIFIED

# Instrument relevance: X = Z/2 + V is correlated with Z
assert check(ScalarDGP(z), Correlated(z, Add(Scale(F(1, 2), z), v))) is Verdict.CERTIFIED

# Identification: two independent regressors vs. a repeated one
e = Draw("e", Normal(0, 1))
assert check(LinearVec(100, (x, u), 0, (1, 1), e), FullRankDesign()) is Verdict.CERTIFIED
assert check(LinearVec(100, (x, x), 0, (1, 1), e), FullRankDesign()) is Verdict.REFUTED

# A Lipschitz regression function m(x) = sigma(x) + sin(x): constant 1/4 + 1
m = Add(Logistic(x), Sin(x))
assert check(ScalarDGP(x), Lipschitz(m, [x], F(5, 4))) is Verdict.CERTIFIED
```

---

### 7. Sampling Data in Python

`dgptype` includes a NumPy/SciPy sampler matching the Lean design for the **supported DGP constructors**:

| Function | Supported DGP Constructors | Return Value |
|---|---|---|
| `sample(q, rng, n=None)` | `ScalarDGP`, `PropensityModel` (pass `n`), `IID`, `Clustered`, `ConstantBroadcast`, `LinearClustered`, `ClusterLinear`, `PotentialOutcomes`, `GLM` (rows `(e_x, e_eta)`), `BanditOPE` (rows `(e_prop, e_reward)`), `Bandit` | `Sample(cluster, x, y)` (or `BanditSample` for `Bandit`) |
| `sample_vec(q, rng)` | `IIDVec` | `(n, k)` NumPy array |
| `sample_two_sample(q, rng)` | `TwoSample` | `(arm1, arm2)` tuple of 1-D arrays |
| `sample_linear_vec(q, rng)` | `LinearVec` | `(X, y)` tuple |
| `sample_glm(q, rng)` | `GlmVec` | `(X, y)` tuple |
| `sample_pvalues(q, rng, reps)` | `GaussianPValues` | `(reps, m)` array of $p$-values |
| `sample_bandit(q, rng)` | `Bandit` | `BanditSample(context, action, logging_propensity, target_prob, reward, ipw)` |

> **Check-only constructors:** `AR1`, `SurvivalCox`, `MultinomialLogit`, and `WeightedCovShift` do not currently have Python sampling branches.

#### Verified row sampling plans

For `IID`, `Clustered`, `ConstantBroadcast`, `LinearClustered`, `ClusterLinear`,
`PotentialOutcomes`, `GLM` and `BanditOPE`, `sample` needs the matching `dgptype-check`
binary. It asks Lean for a plan (`--sample-plan`, DGP JSON on stdin) and caches recent
plans, **not** draws. Repeated calls still use the supplied NumPy generator. A plan is
not a contract verdict: use `check` separately.

Lean specifies which independent vectors to draw, how to broadcast a global value or
gather cluster values, and which expressions produce `x` and `y`. For `PotentialOutcomes`,
`y` is the difference of potential outcomes; for `GLM` it is the linear predictor.
[`Sampling.compile_joint_law`](lean/DGPType/Model/Sampling.lean) proves that ideal execution
has the canonical **joint law of all rows**, assuming independent primitive samples with
the stated laws, exact real operations and the population mean for `Center`.
The theorem does not verify serialization, the NumPy/SciPy implementation, numerical
centering (especially `allow_approx_center=True`), or the other sampling paths.

#### Sampling Recipes (Certify-Then-Simulate)

Always pass a `numpy.random.Generator` (e.g. `np.random.default_rng(42)`). Row-sized designs fix their own sample size; `ScalarDGP` and `PropensityModel` require `n=...`:

```python
import numpy as np
from fractions import Fraction as F
from dgptype import (
    Add, Bandit, ClusterIndep, ClusterLinear, Draw, GaussianPValues,
    GlmFamily, GlmVec, LinearVec, NamedCoef, NamedTarget, Normal,
    Prds, ScalarDGP, SqrtScale, StudentT, Uniform, Verdict, check,
    sample, sample_glm, sample_linear_vec,
)
from dgptype.sample import sample_bandit, sample_pvalues

rng = np.random.default_rng(42)

# 1. Clustered regression: certify, then simulate (s.cluster, s.x, s.y)
x = Add(SqrtScale(F(1, 2), Draw("a", Normal(0, 1))),
        SqrtScale(F(1, 2), Draw("w", Normal(0, 1))))
q_clust = ClusterLinear([10] * 40, ["a"], beta0=1, beta1=F(3, 2),
                        x=x, u=Draw("e", StudentT(5)))
assert check(q_clust, ClusterIndep(40)) is Verdict.CERTIFIED
s = sample(q_clust, rng)
assert s.cluster.shape == s.x.shape == s.y.shape == (400,)

# 2. Single-observation AST: pass n=... explicitly
s_scalar = sample(ScalarDGP(Draw("z", Normal(0, 1))), rng, n=1_000)
assert s_scalar.x.shape == (1_000,)

# 3. Vector linear regression & Poisson GLM: returns (X, y)
x1, x2 = Draw("x1", Uniform(-1, 1)), Draw("x2", Normal(0, 1))
q_lin = LinearVec(200, (x1, x2), beta0=0, beta=(2, -1), u=Draw("u", Normal(0, 1)))
assert check(q_lin, NamedCoef("ols_coef", 1, 2)) is Verdict.CERTIFIED
X_lin, y_lin = sample_linear_vec(q_lin, rng)
assert X_lin.shape == (200, 2) and y_lin.shape == (200,)

q_glm = GlmVec(200, GlmFamily("poisson_log"), (x1,), beta0=0, beta=(F(1, 2),))
assert check(q_glm, NamedCoef("glm_coef", 1, F(1, 2))) is Verdict.CERTIFIED
X_glm, y_glm = sample_glm(q_glm, rng)
assert X_glm.shape == (200, 1) and y_glm.shape == (200,)

# 4. Gaussian p-values (reps independent draws of length m)
q_pv = GaussianPValues(m=4, mu=(0, 0, 2, 2), block_sizes=(2, 2), rho=F(1, 2))
assert check(q_pv, Prds()) is Verdict.CERTIFIED
pvals = sample_pvalues(q_pv, rng, reps=500)
assert pvals.shape == (500, 4)

# 5. Tabular bandit OPE
q_bandit = Bandit(
    n=1_000,
    context_probs=(F(1, 2), F(1, 2)),
    logging=((F(1, 2), F(1, 2)), (F(1, 2), F(1, 2))),
    target=((1, 0), (0, 1)),
    reward_means=((2, 0), (0, 4)),
)
assert check(q_bandit, NamedTarget("policy_value", 3)) is Verdict.CERTIFIED
bs = sample_bandit(q_bandit, rng)
assert bs.ipw.shape == (1_000,)
```

#### Exact vs. Approximate `Center(e)` Sampling
By default, `sample(..., allow_approx_center=False)` subtracts the **exact closed-form population mean** (`dgptype.sample.exact_mean(e)`) for all primitive distributions with finite mean, affine combinations, independent products, and $\exp$ of affine normal combinations. If `e` has no exact closed-form mean in the sampler (e.g., `Center(Tanh(Draw("g", Gamma(2))))`), `sample` raises `NotImplementedError` rather than silently introducing Monte Carlo bias. Pass `allow_approx_center=True` only if you explicitly want approximate Monte Carlo centering.

```python
import numpy as np
from fractions import Fraction as F
from dgptype import Bernoulli, Center, Draw, IID, sample

rng = np.random.default_rng(42)
s = sample(IID(10_000, Center(Draw("b", Bernoulli(F(1, 3))))), rng)
# Subtracts exact 1/3 -> values are strictly {-1/3, 2/3}
```

---

### 8. Command-Line Interface & Batch Mode

You can invoke the compiled Lean binary directly without Python:

```bash
# Single JSON request on stdin -> JSON verdict on stdout
echo '{"dgp":{"kind":"scalar","expr":{"kind":"draw","id":"x","dist":{"kind":"student_t","nu":{"num":5,"den":1}}}},"contract":{"kind":"in_lp","p":{"num":4,"den":1}}}' \
  | lean/.lake/build/bin/dgptype-check
# Output: {"verdict":"CERTIFIED"}

# Batch mode (JSONL: one request per line, eliminates per-call process start-up)
lean/.lake/build/bin/dgptype-check --batch < requests.jsonl
```

---

### 9. Troubleshooting & Common Pitfalls

- **`INVALID_INPUT` on a seemingly valid expression:**
  1. Check for **draw-ID collisions**: reusing `"x"` with two different distributions (e.g. `Draw("x", Normal(0, 1))` and `Draw("x", Uniform(0, 1))`) anywhere in the DGP returns `INVALID_INPUT`.
  2. Check for **`Center(e)` on non-integrable `e`**: e.g., `Center(Draw("c", StudentT(1)))` or `Center(Abs(Draw("t", StudentT(1))))` returns `INVALID_INPUT` because $\mathbb{E}[|e|] = \infty$.
  3. Check parameter domains: `sigma > 0`, `a < b`, `nu > 0`, `k > 0`, `0 <= p <= 1`, `c >= 0` in `SqrtScale`, `a <= b` in `Clip`, `m >= 1` and `-1 < rho < 1` in `GaussianPValues`.
  4. Check that **contract expressions** reuse DGP IDs with the same distribution (e.g. `CondIndep(..., [Draw("x", Uniform(0, 1))])` against a DGP with `Draw("x", Normal(0, 1))`), and name the reserved `"cox.t"` of a `SurvivalCox` query only as `Draw("cox.t", Gamma(1))`.
- **`RuntimeError: ... unknown x_level`:** `x_level` must be `"cluster"` or `"within_cluster"`.
- **Unexpected `UNKNOWN`:**
  - `UNKNOWN` is safe and expected when a property holds for a reason outside the checker's rules (e.g., algebraic cancellation `x - x`, nonlinear symmetry arguments, `Center(e)` where $e \in L^1$ cannot be proved, or an unused zero-logging action in `Bandit` `policy_value`).
  - Dependence contracts return `UNKNOWN` when a shared draw enters through a nonlinear map (σ, an indicator) or through the conditioning expressions' own draws, and `ClusterCondIndep` returns `UNKNOWN` (never `REFUTED`) when rows share a cluster-level draw that `c` does not condition on. `Dependent` mirrors `CondIndep`: it is `UNKNOWN` exactly when `CondIndep` is, e.g. for $X$ and $X^2$.
  - Regularity contracts return `UNKNOWN` outside their rules: `SubGaussian` with a proxy below Hoeffding's bound or on a Gamma draw, `NoAtoms` after clipping or on `X - X`, `Correlated` through a nonlinear map, `FullRankDesign` with hidden collinearity (`x`, `2x`), and `Lipschitz` for `exp`, products or expressions with noise not listed in `xs`.
  - For rational bounds near $\sigma(x)$ or $\exp(x)$ boundaries, remember the checker uses conservative exact-rational enclosures ($e^t \le 3^{\lceil t \rceil}$).
- **Avoid Python `float` literals for repeating decimals:**
  - Write `Fraction(1, 3)` instead of `1 / 3` so exact mean/variance/probability-sum checks (such as `Categorical` weights summing to `1`) do not fail due to IEEE-754 representation error.

---

## Reproducing the paper

`artifact/reproduce.sh` rebuilds every proof, audits the axioms, scans the development for
`sorry`, `admit` and `native_decide`, runs the Python tests, and reruns the evaluation scripts.
With Docker:

```bash
docker build -f artifact/Dockerfile -t dgptype-artifact .
docker run --rm dgptype-artifact
# keep the results on the host:
mkdir -p results && docker run --rm -v "$PWD/results:/artifact/eval/results" dgptype-artifact
```

Without Docker, after the installation steps above: `artifact/reproduce.sh`.

| Script (run from `python/`) | Paper | Output |
|---|---|---|
| `uv run python ../eval/rq1_rq2.py` (with `benchmark.py`, `baseline.py`) | RQ1–RQ2: 390 hand-labelled specifications against two local baselines, with Monte Carlo label checks | `eval/results/rq1_rq2.{json,tex}` |
| `uv run python ../eval/rq3_latency.py` (with `gen_ast.py`) | RQ3: checking time against AST size | `eval/results/rq3_latency.{json,tex}` |
| `uv run --with lifelines==0.30.3 python ../eval/lifelines_cox.py` | Case study: a Cox data generator whose hazards are not proportional | `eval/results/lifelines_cox.json` |
| `uv run --with doubleml==0.11.5 python ../eval/lplr_identification.py` | Case study: a simulator whose default treatment is a function of the covariates, so that the declared parameter is not identified when the nuisance function is unknown | `eval/results/lplr_identification.json` |
| `uv run python ../eval/mistarget.py` | Section 2: coverage of cluster-robust intervals when the simulated slope differs from the declared one | `eval/results/mistarget.json` |
| `uv run python ../eval/rq5_literature.py` | Case study: eleven simulation designs from ten papers | `eval/results/rq5_literature.{json,tex}` |

The two studies that need `lifelines` or `doubleml` are run separately; `reproduce.sh` does not
include them.

Benchmark labels
(`holds` / `fails` / `malformed`) are derived by hand from the semantics, and each case records its
derivation. Timings vary by machine; verdicts are deterministic.

## The Lean development

The proof has two layers. `ProbSemantics` (`DGPType/Soundness.lean`) is an interface of 38 semantic
predicates and 257 probabilistic laws; `check_sound` and `check_refute_sound` hold for every
semantics that satisfies it. `Model.canonical` (`DGPType/Model.lean`) builds such a semantics from
Mathlib's infinite product measures and proves every law, which gives the hypothesis-free theorems
`check_sound_canonical` and `check_refute_sound_canonical`. `AxiomAudit.lean` confirms that they
depend only on `propext`, `Classical.choice` and `Quot.sound`.

| Module | Contents |
|---|---|
| `DGPType/Syntax.lean` | AST: `Dist`, `Expr`, `DGP`, `Contract`, `Verdict` |
| `DGPType/Checker.lean` | Executable checker `check` (exact rational interval arithmetic), validation |
| `DGPType/Laws.lean` | Mathlib laws of the seven primitive distributions (support, moments, $t_\nu \in L^p \iff p < \nu$, means, non-degeneracy) |
| `DGPType/Soundness.lean` | `ProbSemantics` and the soundness theorems for every semantics satisfying it |
| `DGPType/Model/Basic.lean` | Concrete semantics: expressions on one infinite product measure with a coordinate per (ID, law); DGP rows with cluster-level and global draws |
| `DGPType/Model/{ExprLaws,MomentLaws,DGPLaws}.lean` | Support, moment, independence and design laws |
| `DGPType/Model/CondIndepLaws.lean`, `ClusterCondIndep.lean` | Conditional independence (`CondIndep`, `Dependent`, `MeanIndep`) and rows of a cluster given cluster effects |
| `DGPType/Model/PropLaws.lean` | Regularity contracts: non-degeneracy, correlation, full rank, sub-Gaussian tails, absence of atoms, Lipschitz constants |
| `DGPType/Model/{T1VecLaws,SymLaws}.lean` | Vector rows, Gaussianity, equality in law, equal scale, symmetry |
| `DGPType/Model/{PValueLaws,PrdsLaws}.lean` | Gaussian $p$-values: uniform nulls and PRDS (positive regression dependence) |
| `DGPType/Model/BanditLaws.lean` | Tabular bandits: overlap and the inverse-propensity-weighting identity for the policy value |
| `DGPType/Model/{RegAffIndep,RegLocalMass,RegMEst,RegLaws,GlmLaws}.lean` | Identification of OLS, median, Huber and GLM coefficient vectors |
| `DGPType/Model/SlopeLaws.lean` | Sign of the covariance between a regressor and an endogenous error, which refutes OLS slopes |
| `DGPType/Model/Tier3Laws.lean` | AR(1) stationarity, Cox censoring, multinomial-logit overlap, covariate-shift weights |
| `DGPType/Model.lean` | `canonical : ProbSemantics` and the concrete soundness theorems |
| `DGPType/ConcreteModel.lean` | The broadcast-coin counterexample (exchangeable but not cluster-independent) |
| `Main.lean` | The `dgptype-check` JSON command-line tool; it imports only the executable `Checker` and `Sampling` modules, so the binary does not link Mathlib |
| `AxiomAudit.lean` | `#print axioms` for the main theorems |

## Citing

```bibtex
@misc{yang2026dgptype,
  title         = {{DGPType}: A Lean-Verified Assumption Checker for Statistical Data-Generating Processes},
  author        = {Yang, Lei and Jiang, Fei and Ding, Tianyu and Wang, Yi},
  year          = {2026},
  eprint        = {2612.06863},
  archivePrefix = {arXiv},
  primaryClass  = {stat.ME},
  url           = {https://arxiv.org/abs/2612.06863}
}
```

## License

Apache License 2.0; see [`LICENSE`](LICENSE).
