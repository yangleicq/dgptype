/-!
# DGPType.Syntax

Canonical AST for compositional statistical data-generating processes (DGPs)
and queryable assumption contracts. All numeric parameters are exact rationals (`Rat`).
-/

namespace DGPType

inductive Dist where
  | normal (mu sigma : Rat)
  | truncNormal (mu sigma a b : Rat)
  | studentT (nu : Rat)
  | uniform (a b : Rat)
  | bernoulli (p : Rat)
  /-- Gamma with shape `k` and rate 1 (so `gamma 1` is `Exp(1)`). -/
  | gamma (k : Rat)
  /-- Categorical law on the values `0, …, K - 1` with probabilities `qs` (`K = qs.length`):
      `∑ i, qs[i] • δ_i`. -/
  | categorical (qs : List Rat)
  deriving Repr, DecidableEq

inductive Expr where
  | draw (id : String) (d : Dist)
  | const (c : Rat)
  | add (e1 e2 : Expr)
  | scale (c : Rat) (e : Expr)
  | mul (e1 e2 : Expr)
  | logistic (e : Expr)
  | clip (e : Expr) (a b : Rat)
  | tanh (e : Expr)
  | exp (e : Expr)
  /-- `√c · e` for `c ≥ 0`: exact irrational scales such as `√ρ` or `√((ν-2)/ν)`. -/
  | sqrtScale (c : Rat) (e : Expr)
  /-- Absolute value `|e|`. -/
  | abs (e : Expr)
  /-- Standard normal CDF `Φ(e)`. -/
  | ncdf (e : Expr)
  /-- Sine `sin(e)`. -/
  | sin (e : Expr)
  /-- Indicator `1{e > c}`. -/
  | ind (e : Expr) (c : Rat)
  /-- Mean-centring `e - E[e]`. -/
  | center (e : Expr)
  deriving Repr, DecidableEq

inductive XLevel where
  | cluster
  | withinCluster
  deriving Repr, DecidableEq

/-- Response family of a vector GLM (`DGP.glmVec`): Bernoulli with logit link, Poisson with log
    link, or negative binomial (NB2) with log link and known dispersion `theta > 0`. -/
inductive GlmFamily where
  | binomialLogit
  | poissonLog
  | nb2Log (theta : Rat)
  deriving Repr, DecidableEq

inductive DGP where
  | scalar (e : Expr)
  | iid (n : Nat) (e : Expr)
  | clustered (G m : Nat) (xLevel : XLevel) (eCluster eRow : Expr)
  | constantBroadcast (G m : Nat) (d : Dist)
  | linearClustered (G m : Nat) (xLevel : XLevel) (beta0 beta1 : Rat)
      (eX eU eE : Expr)
  | propensityModel (eX eProp : Expr)
  /-- Clustered linear regression `y = beta0 + beta1 x + u` with cluster sizes `sizes`
      (one entry per cluster). Draw IDs in `clusterIds` are drawn once per cluster and
      shared by its rows; every other draw ID is drawn afresh for each row. -/
  | clusterLinear (sizes : List Nat) (clusterIds : List String) (beta0 beta1 : Rat)
      (x u : Expr)
  /-- Observational potential-outcomes study over `n` i.i.d. units: covariate `eX`,
      propensity score `eProp`, control potential outcome `eY0`, and treated potential
      outcome `eY1`. The treatment is not part of the denotation, so unconfoundedness is not
      assumed here; state it with `Contract.condIndep` on an explicit treatment expression. -/
  | potentialOutcomes (n : Nat) (eX eProp eY0 eY1 : Expr)
  /-- Two-sample design (Family b): `n1` i.i.d. draws from `e1` and `n2` i.i.d. draws
      from `e2`. Exchangeable when `e1 == e2`; targets `"mean_diff"`. -/
  | twoSample (n1 n2 : Nat) (e1 e2 : Expr)
  /-- Generalized linear model (Family c): `n` i.i.d. observations with covariate `eX`,
      linear predictor `eEta`, and slope `beta1`. Certifies/refutes bounded `eEta`
      and targets `"glm_slope"`. -/
  | glm (n : Nat) (eX eEta : Expr) (beta1 : Rat)
  /-- Contextual-bandit off-policy evaluation (Family d): `n` i.i.d. rounds with
      logging-policy propensity `eProp` and importance-weighted target reward `eReward`.
      Certifies/refutes uniform overlap and targets `"policy_value"`. -/
  | banditOPE (n : Nat) (eProp eReward : Expr)
  /-- Finite contextual bandit (tabular off-policy evaluation): `n` i.i.d. rounds with context
      `C ~ Categorical(q)` (`C = q.length` contexts), logging policy `mu[c]`, target policy
      `pi[c]` (probability vectors over `K` actions) and reward-mean table `m[c][a]`. -/
  | bandit (n : Nat) (q : List Rat) (mu pi m : List (List Rat))
  /-- `m` one-sided Gaussian p-values `p_i = 1 - Φ(z_i)` with means `mu`, consecutive blocks
      `blockSizes` (summing to `m`) and within-block correlation `rho`: for `rho ≥ 0` the
      one-factor form `z_i = μ_i + √ρ f_b + √(1-ρ) e_i`, for `rho < 0` the exchangeable
      eigen form. Generated expressions use the reserved draw IDs `pv.f<b>` and `pv.e<i>`. -/
  | gaussianPValues (m : Nat) (mu : List Rat) (blockSizes : List Nat) (rho : Rat)
  /-- `n` i.i.d. vector rows whose components `es` may share draw IDs (within a row). -/
  | iidVec (n : Nat) (es : List Expr)
  /-- Vector linear regression: `n` i.i.d. rows `(x_1, …, x_K, y)` with regressors
      `x_k = xs[k-1]` (`K = xs.length`), `y = beta0 + Σ_k beta[k-1] · x_k + u`. The error `u`
      and the regressors may share draw IDs (heteroskedastic noise `h(x) · ε` is `mul h ε`). -/
  | linearVec (n : Nat) (xs : List Expr) (beta0 : Rat) (beta : List Rat) (u : Expr)
  /-- Vector GLM: `n` i.i.d. rows `(x, y)` with regressors `x = (xs[0], …, xs[K-1])` (components
      may share draw IDs within a row), linear predictor `η = beta0 + Σ_k beta[k] xs[k]` and a
      response `y | x` that is Bernoulli(`σ(η)`), Poisson(`exp η`) or NB2 with mean `μ = exp η`
      and dispersion `θ` (variance `μ + μ²/θ`), the latter realised as the Poisson–Gamma mixture
      `y | x, G ~ Poisson(μ G)`, `G ~ Gamma(shape θ, rate θ)`. -/
  | glmVec (n : Nat) (family : GlmFamily) (xs : List Expr) (beta0 : Rat) (beta : List Rat)
  /-- First-order autoregressive time series `X_t = phi * X_{t-1} + eps_t` (`n` steps) with
      i.i.d. innovations `eps`. Causal `L^2`-stationary iff `|phi| < 1` and `eps ∈ L^2`. -/
  | ar1 (n : Nat) (phi : Rat) (eps : Expr)
  /-- Right-censored Cox proportional-hazards survival design: `n` i.i.d. subjects with
      covariates `xs`, log-hazard `eta = beta0 + Σ_k beta[k] xs[k]`, event time
      `T | X ~ Exp(exp(eta))`, and censoring time `C = eCensor`. -/
  | survivalCox (n : Nat) (xs : List Expr) (beta0 : Rat) (beta : List Rat) (eCensor : Expr)
  /-- Multinomial logistic model: `n` i.i.d. observations with covariates `xs` and `K - 1`
      non-baseline linear predictors `etas` (`eta_0 = 0`, class probabilities `softmax(0 :: etas)`). -/
  | multinomialLogit (n : Nat) (xs etas : List Expr)
  /-- Covariate-shift conformal design: `n` i.i.d. training points from `eX` and a test point
      tilted by likelihood ratio `w(X) = eW`. -/
  | weightedCovShift (n : Nat) (eX eW : Expr)
  deriving Repr, DecidableEq

inductive Contract where
  | hasSupport (lo hi : Rat)
  | inLp (p : Rat)
  | bounded
  | rowExchangeable
  | clusterIndep (minG : Nat)
  | namedTarget (name : String) (val : Rat)
  | conj (c1 c2 : Contract)
  /-- Regressor and composite error of a `clusterLinear` design both lie in `L^p`. -/
  | designInLp (p : Rat)
  /-- Tabular-bandit overlap: `0 < eta` and `eta ≤ mu[c][a]` for every supported context `c`
      (`q_c > 0`) and every action `a`. -/
  | overlap (eta : Rat)
  /-- The law of the primary expression is symmetric about `c`: `e - c =_d c - e`. -/
  | symmetric (c : Rat)
  /-- Every null (`μ_i = 0`) p-value of a `gaussianPValues` DGP is `U[0, 1]`. -/
  | nullsUniform
  /-- PRDS of the null one-sided p-values of a `gaussianPValues` DGP (strong form: for every
      null `i` and every increasing `D` a nondecreasing version of `P(p ∈ D | p_i = ·)`). -/
  | prds
  /-- Lifts a contract on component `j` of an `iidVec` row (`iid n es[j]`). -/
  | component (j : Nat) (c : Contract)
  /-- The row law of `q.primaryExpr` is a (possibly degenerate) real Gaussian. -/
  | gaussian
  /-- The `iidVec` row law is jointly Gaussian (every linear combination is Gaussian). -/
  | jointlyGaussian
  /-- `twoSample`: the two sampling laws coincide. -/
  | equalLaw
  /-- `twoSample`: both sampling laws are in `L²` with equal variance. -/
  | equalScale
  /-- Coefficient `j` (`0` = intercept, `k ≥ 1` = regressor `k`) of the named population
      estimand (`"ols_coef"`, `"median_coef"`, `"glm_coef"`) of a vector-regression DGP is `v`. -/
  | namedCoef (name : String) (j : Nat) (v : Rat)
  /-- Coefficient `j` of the population Huber regression with threshold `k > 0`
      (`ψ_k(t) = max(-k, min(k, t))`) of a `linearVec` DGP is `v`. -/
  | huberCoef (k : Rat) (j : Nat) (v : Rat)
  /-- Causal `L^2`-stationarity of an AR(1) time series (`|phi| < 1` and `eps ∈ L^2`). -/
  | stationary
  /-- Non-informative censoring in a Cox PH design: `C ⊥ T | X` for the censoring time `C` and the
      event time `T`, `C ≥ 0` a.s., and a uniformly bounded log-hazard. -/
  | indepCensoring
  /-- Positive, integrable likelihood-ratio weight `w(X) > 0, w ∈ L^1` (weighted exchangeability). -/
  | weightedExchangeable
  /-- Conditional independence `A ⊥ B | C` of the vectors of row expressions `as`, `bs` given
      `cs` (Mathlib's `CondIndepFun` for the joint law of `(C, A, B)`). -/
  | condIndep (as bs cs : List Expr)
  /-- Mean independence `E[e | C] = m` a.s. for the vector `C` of the values of `cs`. -/
  | meanIndep (e : Expr) (cs : List Expr) (m : Rat)
  /-- Within every cluster, the rows are mutually conditionally independent given the values of
      the cluster-level expressions `cs` (Mathlib's `iCondIndepFun`). -/
  | clusterCondIndep (cs : List Expr)
  /-- The primary expression is non-degenerate (its law is not a point mass). -/
  | nonDegenerate
  /-- `a, b ∈ L²` and `Cov(a, b) ≠ 0` (e.g. instrument relevance). -/
  | correlated (a b : Expr)
  /-- The regressors `1, x_1, …, x_K` of a `linearVec`/`glmVec` design are affinely independent a.s. -/
  | fullRankDesign
  /-- The centred primary expression `e - E e` is sub-Gaussian with variance proxy `c`. -/
  | subGaussian (c : Rat)
  /-- The law of the primary expression has no atoms. -/
  | noAtoms
  /-- `|e(ω) - e(ω')| ≤ L · max_i |xs_i(ω) - xs_i(ω')|`: `e` is an `L`-Lipschitz function of `xs`. -/
  | lipschitz (e : Expr) (xs : List Expr) (L : Rat)
  /-- `A` and `B` are not conditionally independent given `C` (the negation of `condIndep`). -/
  | dependent (as bs cs : List Expr)
  deriving Repr, DecidableEq

inductive Verdict where
  | certified
  | unknown
  | refuted
  | invalidInput
  deriving Repr, DecidableEq

end DGPType
