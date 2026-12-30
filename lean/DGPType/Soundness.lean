import DGPType.Laws

/-!
# DGPType.Soundness

Mechanized soundness theorems (`check_sound` and `check_refute_sound`) for the
executable checker `DGPType.check`.

Architecture: `ProbSemantics` packages the semantic predicates of a denotation of
the AST together with the compositional laws the checker relies on (interval
monotonicity, Minkowski, Hölder, independent product $L^p$, permutation
invariance, cluster independence, and the OLS covariance identity).

Primitive draws are no longer axiomatized: the coherence fields `draw_*` require
that a draw `x ~ d` denotes the concrete Mathlib law `d.law` (`DGPType.Laws`),
and every fact about a single primitive distribution (support, `L^∞`, `L^p`
including `t_ν ∈ L^p ↔ p < ν`, zero mean, non-degeneracy, and the logistic-normal
overlap failure) is a Mathlib theorem. `check_sound` and `check_refute_sound` are
proved with ZERO `sorry` by structural induction over the AST.
-/

namespace DGPType

structure ProbSemantics where
  -- Semantic predicates on expressions
  exprSupport : Expr → Interval → Prop
  exprBounded : Expr → Prop
  exprInLp : Expr → Rat → Prop
  exprHasMean : Expr → Rat → Prop
  exprNonDegenerate : Expr → Prop
  exprIndep : Expr → Expr → Prop
  /-- `u ∈ L²` and `Cov(x, u) = 0`. -/
  exprUncorr : Expr → Expr → Prop
  /-- Both tails `(-∞, -M)` and `(M, +∞)` have positive probability for every `M`. -/
  exprFullSupport : Expr → Prop
  /-- `exp(t · e)` is integrable for every `t : ℝ` (finite MGF everywhere). -/
  exprExpAllLp : Expr → Prop
  /-- Law of `e` is symmetric about 0 (`e =_d -e`). -/
  exprSymZero : Expr → Prop
  /-- `A ⊥ B | C` for the vectors of row expressions `as`, `bs`, `cs`. -/
  exprCondIndep : List Expr → List Expr → List Expr → Prop
  -- Semantic predicates on DGPs
  dgpRowExchangeable : DGP → Prop
  dgpClusterIndep : DGP → Nat → Prop
  dgpNamedTarget : DGP → String → Rat → Prop

  -- Coherence with the concrete Mathlib laws of well-formed primitive draws (`DGPType.Laws`)
  draw_support : ∀ id d i, d.wellFormed = true → (exprSupport (.draw id d) i ↔ LawSupport d.law i)
  draw_logistic_support : ∀ id d i, d.wellFormed = true →
    exprSupport (.logistic (.draw id d)) i → ∀ᵐ x ∂d.law, i.Contains (Real.sigmoid x)
  draw_bounded : ∀ id d, d.wellFormed = true → (exprBounded (.draw id d) ↔ LawBounded d.law)
  draw_inLp : ∀ id d p, d.wellFormed = true → (exprInLp (.draw id d) p ↔ LawInLp d.law p)
  draw_hasMean : ∀ id d (m : Rat), d.wellFormed = true → LawHasMean d.law m →
    exprHasMean (.draw id d) m
  draw_nonDegenerate : ∀ id d, d.wellFormed = true → LawNonDegenerate d.law →
    exprNonDegenerate (.draw id d)
  draw_fullSupport : ∀ id d, d.wellFormed = true → LawFullSupport d.law →
    exprFullSupport (.draw id d)
  draw_expAllLp : ∀ id d, d.wellFormed = true → LawExpAllLp d.law →
    exprExpAllLp (.draw id d)
  draw_hasSecondMean : ∀ id d (m : Rat), d.wellFormed = true → LawHasSecondMean d.law m →
    exprHasMean (.mul (.draw id d) (.draw id d)) m
  draw_symZero : ∀ id d, d.wellFormed = true → LawSymZero d.law →
    exprSymZero (.draw id d)

  -- Support laws
  support_const : ∀ c, exprSupport (.const c) ⟨.fin c, .fin c⟩
  support_add : ∀ e1 e2 i1 i2, exprSupport e1 i1 → exprSupport e2 i2 →
    exprSupport (.add e1 e2) (Interval.add i1 i2)
  support_scale : ∀ c e i, exprSupport e i → exprSupport (.scale c e) (Interval.scale c i)
  support_mul : ∀ e1 e2 i1 i2, exprSupport e1 i1 → exprSupport e2 i2 →
    exprSupport (.mul e1 e2) (Interval.mul i1 i2)
  support_logistic : ∀ e i, exprSupport e i → exprSupport (.logistic e) (Interval.logistic i)
  support_clip : ∀ e a b i, a ≤ b → exprSupport e i →
    exprSupport (.clip e a b) (Interval.clip i a b)
  support_tanh : ∀ e, exprSupport (.tanh e) ⟨.fin (-1), .fin 1⟩
  support_exp : ∀ e i, exprSupport e i → exprSupport (.exp e) (Interval.exp i)
  support_sqrtScale : ∀ c e i, exprSupport e i →
    exprSupport (.sqrtScale c e) (Interval.mul ⟨.fin 0, .fin (if c ≤ 1 then 1 else c)⟩ i)
  support_mono : ∀ e i lo hi, exprSupport e i → i.subsetOf lo hi = true →
    exprSupport e ⟨.fin lo, .fin hi⟩

  -- Boundedness (L^∞) laws
  bounded_const : ∀ c, exprBounded (.const c)
  bounded_add : ∀ e1 e2, exprBounded e1 → exprBounded e2 → exprBounded (.add e1 e2)
  not_bounded_add_left : ∀ e1 e2, exprIndep e1 e2 → ¬ exprBounded e1 → ¬ exprBounded (.add e1 e2)
  not_bounded_add_right : ∀ e1 e2, exprIndep e1 e2 → ¬ exprBounded e2 → ¬ exprBounded (.add e1 e2)
  bounded_scale_zero : ∀ e, exprBounded (.scale 0 e)
  bounded_scale : ∀ c e, exprBounded e → exprBounded (.scale c e)
  not_bounded_scale : ∀ c e, c ≠ 0 → ¬ exprBounded e → ¬ exprBounded (.scale c e)
  bounded_mul : ∀ e1 e2, exprBounded e1 → exprBounded e2 → exprBounded (.mul e1 e2)
  bounded_logistic : ∀ e, e.wellFormed = true → exprBounded (.logistic e)
  bounded_clip : ∀ e a b, e.wellFormed = true → a ≤ b → exprBounded (.clip e a b)
  bounded_tanh : ∀ e, exprBounded (.tanh e)
  bounded_exp : ∀ e i b, exprSupport e i → i.hi = .fin b → exprBounded (.exp e)
  not_bounded_exp_of_fullSupport : ∀ e, exprFullSupport e → ¬ exprBounded (.exp e)
  bounded_sqrtScale_zero : ∀ e, exprBounded (.sqrtScale 0 e)
  bounded_sqrtScale : ∀ c e, exprBounded e → exprBounded (.sqrtScale c e)
  not_bounded_sqrtScale : ∀ c e, c > 0 → ¬ exprBounded e → ¬ exprBounded (.sqrtScale c e)

  -- Query-directed L^p laws
  inLp_of_bounded : ∀ e p, p ≥ 1 → exprBounded e → exprInLp e p
  inLp_add : ∀ e1 e2 p, p ≥ 1 → exprInLp e1 p → exprInLp e2 p → exprInLp (.add e1 e2) p
  not_inLp_add_left : ∀ e1 e2 p, p ≥ 1 → exprIndep e1 e2 → ¬ exprInLp e1 p → ¬ exprInLp (.add e1 e2) p
  not_inLp_add_right : ∀ e1 e2 p, p ≥ 1 → exprIndep e1 e2 → ¬ exprInLp e2 p → ¬ exprInLp (.add e1 e2) p
  inLp_scale : ∀ c e p, p ≥ 1 → exprInLp e p → exprInLp (.scale c e) p
  not_inLp_scale : ∀ c e p, c ≠ 0 → p ≥ 1 → ¬ exprInLp e p → ¬ exprInLp (.scale c e) p
  inLp_sqrtScale : ∀ c e p, p ≥ 1 → exprInLp e p → exprInLp (.sqrtScale c e) p
  not_inLp_sqrtScale : ∀ c e p, c > 0 → p ≥ 1 → ¬ exprInLp e p →
    ¬ exprInLp (.sqrtScale c e) p
  inLp_mul_bounded_left : ∀ e1 e2 p, p ≥ 1 → exprBounded e1 → exprInLp e2 p → exprInLp (.mul e1 e2) p
  inLp_mul_bounded_right : ∀ e1 e2 p, p ≥ 1 → exprInLp e1 p → exprBounded e2 → exprInLp (.mul e1 e2) p
  inLp_mul_indep : ∀ e1 e2 p, p ≥ 1 → exprIndep e1 e2 → exprInLp e1 p → exprInLp e2 p →
    exprInLp (.mul e1 e2) p
  inLp_mul_holder : ∀ e1 e2 p, p ≥ 1 → exprInLp e1 (2 * p) → exprInLp e2 (2 * p) →
    exprInLp (.mul e1 e2) p
  not_inLp_mul_self : ∀ e p, p ≥ 1 → ¬ exprInLp e (2 * p) → ¬ exprInLp (.mul e e) p
  indep_of_disjoint : ∀ e1 e2, listsDisjoint e1.drawIds e2.drawIds = true → exprIndep e1 e2

  -- Mean & non-degeneracy laws
  hasMean_const : ∀ c, exprHasMean (.const c) c
  hasMean_add : ∀ e1 e2 a b, exprHasMean e1 a → exprHasMean e2 b → exprHasMean (.add e1 e2) (a + b)
  hasMean_scale : ∀ c e a, exprHasMean e a → exprHasMean (.scale c e) (c * a)
  hasMean_sqrtScale : ∀ c e, exprHasMean e 0 → exprHasMean (.sqrtScale c e) 0
  nonDegen_scale : ∀ c e, c ≠ 0 → exprNonDegenerate e → exprNonDegenerate (.scale c e)
  nonDegen_sqrtScale : ∀ c e, c > 0 → exprNonDegenerate e → exprNonDegenerate (.sqrtScale c e)
  nonDegen_add_left : ∀ e1 e2, exprIndep e1 e2 → exprNonDegenerate e1 →
    exprNonDegenerate (.add e1 e2)
  nonDegen_add_right : ∀ e1 e2, exprIndep e1 e2 → exprNonDegenerate e2 →
    exprNonDegenerate (.add e1 e2)

  -- Exogeneity (zero covariance with the regressor) laws
  uncorr_add : ∀ x u1 u2, exprUncorr x u1 → exprUncorr x u2 → exprUncorr x (.add u1 u2)
  uncorr_indep : ∀ x eps, exprInLp x 2 → exprInLp eps 2 → exprHasMean eps 0 →
    listsDisjoint eps.drawIds x.drawIds = true → exprUncorr x eps
  uncorr_mul_left : ∀ x h eps, exprInLp x 2 → exprInLp h 2 → exprInLp eps 2 →
    exprHasMean eps 0 → listsDisjoint eps.drawIds (x.drawIds ++ h.drawIds) = true →
    exprUncorr x (.mul h eps)
  uncorr_mul_right : ∀ x h eps, exprInLp x 2 → exprInLp h 2 → exprInLp eps 2 →
    exprHasMean eps 0 → listsDisjoint eps.drawIds (x.drawIds ++ h.drawIds) = true →
    exprUncorr x (.mul eps h)

  -- Orthogonal symmetry & independence laws
  iid_exchangeable : ∀ n e, n ≥ 1 → e.wellFormed = true → dgpRowExchangeable (.iid n e)
  constBroadcast_exchangeable : ∀ G m d, G ≥ 1 → m ≥ 1 → d.wellFormed = true →
    dgpRowExchangeable (.constantBroadcast G m d)
  iid_clusterIndep : ∀ n minG e, n ≥ minG → e.wellFormed = true → dgpClusterIndep (.iid n e) minG
  clustered_clusterIndep : ∀ G m minG xl eC eR,
    G ≥ minG → m ≥ 1 → eC.wellFormed = true → eR.wellFormed = true →
    dgpClusterIndep (.clustered G m xl eC eR) minG
  linearClustered_clusterIndep : ∀ G m minG xl b0 b1 eX eU eE,
    G ≥ minG → m ≥ 1 → eX.wellFormed = true → eU.wellFormed = true → eE.wellFormed = true →
    dgpClusterIndep (.linearClustered G m xl b0 b1 eX eU eE) minG
  clusterLinear_clusterIndep : ∀ sizes cids b0 b1 x u minG,
    sizes.length ≥ minG → x.wellFormed = true → u.wellFormed = true →
    dgpClusterIndep (.clusterLinear sizes cids b0 b1 x u) minG
  constBroadcast_not_clusterIndep : ∀ G m minG d,
    G ≥ 2 → m ≥ 1 → d.nonDegenerate = true →
    ¬ dgpClusterIndep (.constantBroadcast G m d) minG
  /-- Cluster independence of level `minG` includes having at least `minG` clusters. -/
  not_clusterIndep_of_few : ∀ q minG, q.tooFewClusters minG = true → ¬ dgpClusterIndep q minG

  -- Named-target estimand laws (population OLS slope & identified ATE under overlap)
  /-- A named estimand has at most one value. -/
  namedTarget_unique : ∀ q name v w, dgpNamedTarget q name v → dgpNamedTarget q name w → v = w
  olsSlope_linearClustered : ∀ G m b0 b1 eX eU eE,
    G ≥ 2 → m ≥ 1 →
    exprInLp eX 2 → exprNonDegenerate eX →
    exprInLp eU 2 → exprHasMean eU 0 →
    exprInLp eE 2 → exprHasMean eE 0 →
    exprIndep eX eU → exprIndep eX eE →
    dgpNamedTarget (.linearClustered G m .cluster b0 b1 eX eU eE) "ols_slope" b1
  olsSlope_clusterLinear : ∀ sizes cids b0 b1 x u,
    exprInLp x 2 → exprNonDegenerate x → exprUncorr x u →
    dgpNamedTarget (.clusterLinear sizes cids b0 b1 x u) "ols_slope" b1
  /-- `x, u ∈ L²` and `Cov(x, u)` is positive (`true`) or negative (`false`). -/
  exprCovSign : Bool → Expr → Expr → Prop
  covSign_comm : ∀ up x u, exprCovSign up x u → exprCovSign up u x
  covSign_add : ∀ up x u1 u2, exprCovSign up x u1 ∨ exprUncorr x u1 →
    exprCovSign up x u2 ∨ exprUncorr x u2 → exprCovSign up x u1 ∨ exprCovSign up x u2 →
    exprCovSign up x (.add u1 u2)
  /-- Strictly monotone functions of one non-degenerate expression are correlated. -/
  covSign_of_monoIn : ∀ b x u p q, exprNonDegenerate b → exprInLp x 2 → exprInLp u 2 →
    x.monoIn b p = true → u.monoIn b q = true → exprCovSign (p == q) x u
  /-- The slope is `b1 + Cov(x, u) / Var(x)`. -/
  not_olsSlope_clusterLinear : ∀ sizes cids b0 b1 x u up v,
    exprNonDegenerate x → exprCovSign up x u → (if up then v ≤ b1 else b1 ≤ v) →
    ¬ dgpNamedTarget (.clusterLinear sizes cids b0 b1 x u) "ols_slope" v
  not_olsSlope_linearClustered : ∀ G m b0 b1 eX eU eE up v,
    exprNonDegenerate eX → exprCovSign up eX (.add eU eE) → (if up then v ≤ b1 else b1 ≤ v) →
    ¬ dgpNamedTarget (.linearClustered G m .cluster b0 b1 eX eU eE) "ols_slope" v

  -- Full-support propagation & logistic refutation laws
  fullSupport_scale : ∀ c e, c ≠ 0 → exprFullSupport e → exprFullSupport (.scale c e)
  fullSupport_sqrtScale : ∀ c e, c > 0 → exprFullSupport e → exprFullSupport (.sqrtScale c e)
  fullSupport_add_left : ∀ e1 e2, exprIndep e1 e2 → exprFullSupport e1 → exprFullSupport (.add e1 e2)
  fullSupport_add_right : ∀ e1 e2, exprIndep e1 e2 → exprFullSupport e2 → exprFullSupport (.add e1 e2)
  not_support_logistic_of_fullSupport : ∀ e lo hi,
    exprFullSupport e → (lo > 0 ∨ hi < 1) → ¬ exprSupport (.logistic e) ⟨.fin lo, .fin hi⟩

  -- Finite-MGF (`exp(e) ∈ L^p` for all finite `p ≥ 1`) laws
  expAllLp_const : ∀ c, exprExpAllLp (.const c)
  expAllLp_of_bounded : ∀ e, exprBounded e → exprExpAllLp e
  expAllLp_scale : ∀ c e, exprExpAllLp e → exprExpAllLp (.scale c e)
  expAllLp_sqrtScale : ∀ c e, c ≥ 0 → exprExpAllLp e → exprExpAllLp (.sqrtScale c e)
  expAllLp_add : ∀ e1 e2, exprExpAllLp e1 → exprExpAllLp e2 → exprExpAllLp (.add e1 e2)
  inLp_exp_of_expAllLp : ∀ e p, p ≥ 1 → exprExpAllLp e → exprInLp (.exp e) p

  -- Potential-outcomes (i.i.d. observational study) & ATE laws
  potentialOutcomes_exchangeable : ∀ n eX eProp eY0 eY1,
    n ≥ 1 → eX.wellFormed = true → eProp.wellFormed = true →
    eY0.wellFormed = true → eY1.wellFormed = true →
    dgpRowExchangeable (.potentialOutcomes n eX eProp eY0 eY1)
  potentialOutcomes_clusterIndep : ∀ n minG eX eProp eY0 eY1,
    n ≥ minG → eX.wellFormed = true → eProp.wellFormed = true →
    eY0.wellFormed = true → eY1.wellFormed = true →
    dgpClusterIndep (.potentialOutcomes n eX eProp eY0 eY1) minG
  hasMean_sub_self : ∀ a, exprInLp a 1 → exprHasMean (.add a (.scale (-1) a)) 0
  hasMean_sub_add_left : ∀ a b m, exprInLp a 1 → exprHasMean b m →
    exprHasMean (.add (.add a b) (.scale (-1) a)) m
  hasMean_sub_add_right : ∀ a b m, exprInLp b 1 → exprHasMean a m →
    exprHasMean (.add (.add a b) (.scale (-1) b)) m
  ate_potentialOutcomes : ∀ n eX eProp eY0 eY1 lo hi val,
    n ≥ 1 → 0 < lo → hi < 1 →
    exprSupport eProp ⟨.fin lo, .fin hi⟩ →
    exprHasMean (.add eY1 (.scale (-1) eY0)) val →
    dgpNamedTarget (.potentialOutcomes n eX eProp eY0 eY1) "ate" val
  not_ate_potentialOutcomes_of_fullSupport : ∀ n eX e eY0 eY1 val,
    exprFullSupport e →
    ¬ dgpNamedTarget (.potentialOutcomes n eX (.logistic e) eY0 eY1) "ate" val

  -- Family (b) TwoSample, Family (c) GLM, Family (d) BanditOPE laws
  twoSample_exchangeable : ∀ n1 n2 e, n1 ≥ 1 → n2 ≥ 1 → e.wellFormed = true →
    dgpRowExchangeable (.twoSample n1 n2 e e)
  twoSample_clusterIndep : ∀ n1 n2 minG e, n1 ≥ 1 → n2 ≥ 1 → n1 + n2 ≥ minG → e.wellFormed = true →
    dgpClusterIndep (.twoSample n1 n2 e e) minG
  hasMean_inLp : ∀ e a, exprHasMean e a → exprInLp e 1
  meanDiff_twoSample : ∀ n1 n2 e1 e2 val, n1 ≥ 1 → n2 ≥ 1 →
    exprInLp e1 1 → exprInLp e2 1 →
    exprHasMean (.add e1 (.scale (-1) e2)) val →
    dgpNamedTarget (.twoSample n1 n2 e1 e2) "mean_diff" val
  glm_exchangeable : ∀ n eX eEta b1, n ≥ 1 → eX.wellFormed = true → eEta.wellFormed = true →
    dgpRowExchangeable (.glm n eX eEta b1)
  glm_clusterIndep : ∀ n minG eX eEta b1, n ≥ minG → eX.wellFormed = true → eEta.wellFormed = true →
    dgpClusterIndep (.glm n eX eEta b1) minG
  glmSlope_glm : ∀ n eX eEta b1, n ≥ 1 → exprBounded eEta →
    dgpNamedTarget (.glm n eX eEta b1) "glm_slope" b1
  not_glmSlope_glm_of_unbounded : ∀ n eX eEta b1 v, ¬ exprBounded eEta →
    ¬ dgpNamedTarget (.glm n eX eEta b1) "glm_slope" v
  banditOPE_exchangeable : ∀ n eProp eReward, n ≥ 1 → eProp.wellFormed = true → eReward.wellFormed = true →
    dgpRowExchangeable (.banditOPE n eProp eReward)
  banditOPE_clusterIndep : ∀ n minG eProp eReward, n ≥ minG → eProp.wellFormed = true → eReward.wellFormed = true →
    dgpClusterIndep (.banditOPE n eProp eReward) minG
  policyValue_banditOPE : ∀ n eProp eReward lo hi val,
    n ≥ 1 → 0 < lo → hi < 1 →
    exprSupport eProp ⟨.fin lo, .fin hi⟩ →
    exprHasMean eReward val →
    dgpNamedTarget (.banditOPE n eProp eReward) "policy_value" val
  not_policyValue_banditOPE_of_fullSupport : ∀ n e eReward val,
    exprFullSupport e →
    ¬ dgpNamedTarget (.banditOPE n (.logistic e) eReward) "policy_value" val

  -- Tier 0 laws (`abs`, `ncdf`, `sin`, `ind`, `center`, product/square/odd means, `iid` mean target)
  support_abs : ∀ e i, exprSupport e i → exprSupport (.abs e) (Interval.abs i)
  support_ncdf : ∀ e i, exprSupport e i → exprSupport (.ncdf e) (Interval.ncdf i)
  support_sin : ∀ e, exprSupport (.sin e) ⟨.fin (-1), .fin 1⟩
  support_ind : ∀ e c, exprSupport (.ind e c) ⟨.fin 0, .fin 1⟩
  support_center : ∀ e i, exprSupport e i → exprSupport (.center e) (Interval.center i)
  bounded_abs : ∀ e, exprBounded e → exprBounded (.abs e)
  not_bounded_abs : ∀ e, ¬ exprBounded e → ¬ exprBounded (.abs e)
  bounded_ncdf : ∀ e, exprBounded (.ncdf e)
  bounded_sin : ∀ e, exprBounded (.sin e)
  bounded_ind : ∀ e c, exprBounded (.ind e c)
  bounded_center : ∀ e, exprBounded e → exprBounded (.center e)
  not_bounded_center : ∀ e, ¬ exprBounded e → ¬ exprBounded (.center e)
  inLp_abs : ∀ e p, p ≥ 1 → exprInLp e p → exprInLp (.abs e) p
  not_inLp_abs : ∀ e p, p ≥ 1 → ¬ exprInLp e p → ¬ exprInLp (.abs e) p
  inLp_center : ∀ e p, p ≥ 1 → exprInLp e p → exprInLp (.center e) p
  not_inLp_center : ∀ e p, p ≥ 1 → ¬ exprInLp e p → ¬ exprInLp (.center e) p
  fullSupport_center : ∀ e, exprFullSupport e → exprFullSupport (.center e)
  expAllLp_center : ∀ e, exprExpAllLp e → exprExpAllLp (.center e)
  nonDegen_ind : ∀ e c, exprFullSupport e → exprNonDegenerate (.ind e c)
  nonDegen_center : ∀ e, exprNonDegenerate e → exprNonDegenerate (.center e)
  symZero_const_zero : exprSymZero (.const 0)
  symZero_scale : ∀ c e, exprSymZero e → exprSymZero (.scale c e)
  symZero_sqrtScale : ∀ c e, c ≥ 0 → exprSymZero e → exprSymZero (.sqrtScale c e)
  symZero_add : ∀ e1 e2, exprIndep e1 e2 → exprSymZero e1 → exprSymZero e2 →
    exprSymZero (.add e1 e2)
  symZero_sin : ∀ e, exprSymZero e → exprSymZero (.sin e)
  symZero_tanh : ∀ e, exprSymZero e → exprSymZero (.tanh e)
  hasMean_mul_indep : ∀ e1 e2 a b, exprIndep e1 e2 → exprHasMean e1 a → exprHasMean e2 b →
    exprHasMean (.mul e1 e2) (a * b)
  hasMean_sin_symZero : ∀ e, exprSymZero e → exprHasMean (.sin e) 0
  hasMean_tanh_symZero : ∀ e, exprSymZero e → exprHasMean (.tanh e) 0
  hasMean_center : ∀ e, exprInLp e 1 → exprHasMean (.center e) 0
  mean_iid : ∀ n e v, n ≥ 1 → exprHasMean e v → dgpNamedTarget (.iid n e) "mean" v
  /-- The law of `e` is symmetric about the rational centre `c`: `e - c =_d c - e`. -/
  exprSymmetric : Expr → Rat → Prop
  /-- Symmetry about `0` is the existing predicate `exprSymZero`. -/
  symmetric_zero_iff : ∀ e, exprSymmetric e 0 ↔ exprSymZero e
  /-- A law is symmetric about at most one centre. -/
  symmetric_unique : ∀ e c1 c2, exprSymmetric e c1 → exprSymmetric e c2 → c1 = c2
  draw_symmetric : ∀ id d c, d.symCenter = some c → exprSymmetric (.draw id d) c
  symmetric_const : ∀ c, exprSymmetric (.const c) c
  symmetric_scale : ∀ k e c, exprSymmetric e c → exprSymmetric (.scale k e) (k * c)
  symmetric_sqrtScale : ∀ k e, exprSymmetric e 0 → exprSymmetric (.sqrtScale k e) 0
  symmetric_add : ∀ e1 e2 c1 c2, exprIndep e1 e2 → exprSymmetric e1 c1 → exprSymmetric e2 c2 →
    exprSymmetric (.add e1 e2) (c1 + c2)
  symmetric_exchDiff : ∀ a b d, a ≠ b →
    exprSymmetric (.add (.draw a d) (.scale (-1) (.draw b d))) 0
  symmetric_exchDiff' : ∀ a b d, a ≠ b →
    exprSymmetric (.add (.scale (-1) (.draw b d)) (.draw a d)) 0
  symmetric_sin : ∀ e, exprSymmetric e 0 → exprSymmetric (.sin e) 0
  symmetric_tanh : ∀ e, exprSymmetric e 0 → exprSymmetric (.tanh e) 0
  symmetric_logistic : ∀ e, exprSymmetric e 0 → exprSymmetric (.logistic e) (1 / 2)
  symmetric_ncdf : ∀ e, exprSymmetric e 0 → exprSymmetric (.ncdf e) (1 / 2)
  symmetric_clip : ∀ e a b, 0 ≤ b → a = -b → exprSymmetric e 0 → exprSymmetric (.clip e a b) 0
  /-- Every null (`μ_i = 0`) p-value of a Gaussian p-value DGP is `U[0, 1]`. -/
  dgpNullsUniform : DGP → Prop
  nullsUniform_gaussianPValues : ∀ m mu bs rho, pvValid m mu bs rho = true →
    dgpNullsUniform (.gaussianPValues m mu bs rho)
  /-- PRDS of the null p-values of a Gaussian p-value DGP (`False` for every other DGP). -/
  dgpPrds : DGP → Prop
  prds_gaussianPValues : ∀ m mu bs rho, pvValid m mu bs rho = true → 0 ≤ rho →
    dgpPrds (.gaussianPValues m mu bs rho)
  not_prds_gaussianPValues : ∀ m mu bs rho i j, pvValid m mu bs rho = true → rho < 0 →
    i < m → j < m → i ≠ j → mu[i]? = some 0 → pvBlock bs i = pvBlock bs j →
    ¬ dgpPrds (.gaussianPValues m mu bs rho)

  -- Tabular bandit (`DGP.bandit`): overlap contract and IPW policy value
  /-- `eta`-overlap of the logging policy of a bandit DGP (`False` for every other DGP). -/
  dgpOverlap : DGP → Rat → Prop
  overlap_bandit : ∀ n q mu pi m eta, Bandit.wf n q mu pi m = true → 0 < eta →
    Bandit.overlapGe q mu eta = true → dgpOverlap (.bandit n q mu pi m) eta
  not_overlap_bandit : ∀ n q mu pi m eta, Bandit.wf n q mu pi m = true →
    ¬ (0 < eta ∧ Bandit.overlapGe q mu eta = true) → ¬ dgpOverlap (.bandit n q mu pi m) eta
  policyValue_bandit : ∀ n q mu pi m v, Bandit.wf n q mu pi m = true →
    Bandit.posOnSupport q mu = true → v = Bandit.value q mu pi m →
    dgpNamedTarget (.bandit n q mu pi m) "policy_value" v
  not_policyValue_bandit_zeroProp : ∀ n q mu pi m v, Bandit.wf n q mu pi m = true →
    Bandit.zeroProp q mu pi = true → ¬ dgpNamedTarget (.bandit n q mu pi m) "policy_value" v
  not_policyValue_bandit_value : ∀ n q mu pi m v, Bandit.wf n q mu pi m = true →
    Bandit.posOnSupport q mu = true → v ≠ Bandit.value q mu pi m →
    ¬ dgpNamedTarget (.bandit n q mu pi m) "policy_value" v

  -- Tier 1: vector rows, Gaussian laws, equal law / equal scale
  /-- `e` is a.s. a constant plus a finite real combination of independent normal coordinates. -/
  exprAffNormal : Expr → Prop
  /-- The law of `e` is a (possibly degenerate) real Gaussian. -/
  exprGaussian : Expr → Prop
  /-- Every real linear combination of the components has a Gaussian law (Cramér–Wold). -/
  exprJointGaussian : List Expr → Prop
  /-- `e1` and `e2` have the same law. -/
  exprEqLaw : Expr → Expr → Prop
  /-- `e ∈ L²` with variance exactly `v`. -/
  exprVar : Expr → Rat → Prop
  /-- `e1, e2 ∈ L²` with equal variance. -/
  exprEqScale : Expr → Expr → Prop

  affNormal_draw : ∀ id mu sigma, sigma > 0 → exprAffNormal (.draw id (.normal mu sigma))
  affNormal_const : ∀ c, exprAffNormal (.const c)
  affNormal_scale : ∀ c e, exprAffNormal e → exprAffNormal (.scale c e)
  affNormal_sqrtScale : ∀ c e, c ≥ 0 → exprAffNormal e → exprAffNormal (.sqrtScale c e)
  affNormal_add : ∀ e1 e2, exprAffNormal e1 → exprAffNormal e2 → exprAffNormal (.add e1 e2)
  gaussian_of_affNormal : ∀ e, exprAffNormal e → exprGaussian e
  jointGaussian_of_affNormal : ∀ es, (∀ e ∈ es, exprAffNormal e) → exprJointGaussian es
  not_gaussian_of_bounded : ∀ e, exprBounded e → exprNonDegenerate e → ¬ exprGaussian e
  not_jointGaussian_of_component : ∀ es e, e ∈ es → ¬ exprGaussian e → ¬ exprJointGaussian es
  eqLaw_rename : ∀ (f : String → String) e,
    (∀ x ∈ e.drawIds, ∀ y ∈ e.drawIds, f x = f y → x = y) → exprEqLaw e (e.renameBy f)
  not_eqLaw_of_hasMean : ∀ e1 e2 a b, exprHasMean e1 a → exprHasMean e2 b → a ≠ b →
    ¬ exprEqLaw e1 e2
  not_eqLaw_of_var : ∀ e1 e2 a b, exprVar e1 a → exprVar e2 b → a ≠ b → ¬ exprEqLaw e1 e2
  var_draw_normal : ∀ id mu sigma, sigma > 0 →
    exprVar (.draw id (.normal mu sigma)) (sigma * sigma)
  var_const : ∀ c, exprVar (.const c) 0
  var_scale : ∀ c e v, exprVar e v → exprVar (.scale c e) (c * c * v)
  var_sqrtScale : ∀ c e v, c ≥ 0 → exprVar e v → exprVar (.sqrtScale c e) (c * v)
  var_add_indep : ∀ e1 e2 a b, exprIndep e1 e2 → exprVar e1 a → exprVar e2 b →
    exprVar (.add e1 e2) (a + b)
  eqScale_of_var : ∀ e1 e2 v, exprVar e1 v → exprVar e2 v → exprEqScale e1 e2
  not_eqScale_of_var : ∀ e1 e2 a b, exprVar e1 a → exprVar e2 b → a ≠ b → ¬ exprEqScale e1 e2
  iidVec_exchangeable : ∀ n es, n ≥ 1 → es.all Expr.wellFormed = true →
    dgpRowExchangeable (.iidVec n es)
  iidVec_clusterIndep : ∀ n minG es, n ≥ minG → es.all Expr.wellFormed = true →
    dgpClusterIndep (.iidVec n es) minG
  twoSample_exchangeable_of_eqLaw : ∀ n1 n2 e1 e2, n1 ≥ 1 → n2 ≥ 1 →
    e1.wellFormed = true → e2.wellFormed = true → exprEqLaw e1 e2 →
    dgpRowExchangeable (.twoSample n1 n2 e1 e2)
  /-- Swapping an arm-1 row and an arm-2 row equates the two sampling laws. -/
  eqLaw_of_twoSample_exchangeable : ∀ n1 n2 e1 e2, n1 ≥ 1 → n2 ≥ 1 →
    dgpRowExchangeable (.twoSample n1 n2 e1 e2) → exprEqLaw e1 e2
  twoSample_clusterIndep_general : ∀ n1 n2 minG e1 e2, n1 ≥ 1 → n2 ≥ 1 → n1 + n2 ≥ minG →
    e1.wellFormed = true → e2.wellFormed = true →
    dgpClusterIndep (.twoSample n1 n2 e1 e2) minG
  /-- Coefficient `j` (`0` = intercept) of the named population estimand `name` of a
      vector-regression DGP is `v`. -/
  dgpNamedCoef : DGP → String → Nat → Rat → Prop
  /-- `1, x_1, …, x_K` are affinely independent: `d₀ + Σ d_k x_k = 0` almost surely forces
      `d₀ = 0` and `d = 0` (equivalently, `E[x̃ x̃']` is nonsingular for `x̃ = (1, x)` when `x ∈ L²`). -/
  exprsAffIndep : List Expr → Prop
  affIndep_of_check : ∀ xs, affIndepCheck xs = true → exprsAffIndep xs
  -- Tier 2 (regression): local mass, non-degeneracy of injective maps, `linearVec`, and the
  -- identification of the OLS / median / Huber coefficient vector.
  /-- `P(|e - c| < w) > 0` for every `w > 0`: `c` is a point of the support of `e`. -/
  exprLocalMass : Expr → Rat → Prop
  localMass_of_massCenter : ∀ e c, e.massCenter = some c → exprLocalMass e c
  nonDegen_exp : ∀ e, exprNonDegenerate e → exprNonDegenerate (.exp e)
  nonDegen_logistic : ∀ e, exprNonDegenerate e → exprNonDegenerate (.logistic e)
  nonDegen_tanh : ∀ e, exprNonDegenerate e → exprNonDegenerate (.tanh e)
  nonDegen_ncdf : ∀ e, exprNonDegenerate e → exprNonDegenerate (.ncdf e)
  /-- Coefficient `j` of the population Huber regression (threshold `k`) is `v`. -/
  dgpHuberCoef : DGP → Rat → Nat → Rat → Prop
  linearVec_exchangeable : ∀ n xs b0 b u, n ≥ 1 → xs.all Expr.wellFormed = true →
    u.wellFormed = true → dgpRowExchangeable (.linearVec n xs b0 b u)
  linearVec_clusterIndep : ∀ n minG xs b0 b u, n ≥ minG → xs.all Expr.wellFormed = true →
    u.wellFormed = true → dgpClusterIndep (.linearVec n xs b0 b u) minG
  /-- OLS intercept: with regressors and error in `L²`, `1, x` affinely independent and every
      regressor uncorrelated with `u`, the normal equations have the unique solution
      `(beta0 + E[u], beta)`. -/
  olsCoef_zero_iff : ∀ n xs b0 b u m v, n ≥ 1 → b.length = xs.length →
    (∀ x ∈ xs, exprInLp x 2) → exprInLp u 2 → exprsAffIndep xs → (∀ x ∈ xs, exprUncorr x u) →
    exprHasMean u m →
    (dgpNamedCoef (.linearVec n xs b0 b u) "ols_coef" 0 v ↔ v = b0 + m)
  olsCoef_pos_iff : ∀ n xs b0 b u j v, n ≥ 1 → b.length = xs.length →
    (∀ x ∈ xs, exprInLp x 2) → exprInLp u 2 → exprsAffIndep xs → (∀ x ∈ xs, exprUncorr x u) →
    1 ≤ j → j ≤ xs.length →
    (dgpNamedCoef (.linearVec n xs b0 b u) "ols_coef" j v ↔ v = b.getD (j - 1) 0)
  /-- Independent `L²` expressions are uncorrelated (whatever their means). -/
  uncorr_of_disjoint : ∀ x u, exprInLp x 2 → exprInLp u 2 →
    listsDisjoint x.drawIds u.drawIds = true → exprUncorr x u
  /-- Median regression: with regressors in `L¹`, `1, x` affinely independent, `u` independent
      of every regressor, symmetric about `c` with mass near `c`, the (sign-)score equations
      have the unique root `(beta0 + c, beta)`. -/
  medianCoef_iff : ∀ n xs b0 b u c j v, n ≥ 1 → b.length = xs.length →
    (∀ x ∈ xs, exprInLp x 1) → exprsAffIndep xs →
    (∀ x ∈ xs, listsDisjoint u.drawIds x.drawIds = true) → exprSymmetric u c →
    exprLocalMass u c → j ≤ xs.length →
    (dgpNamedCoef (.linearVec n xs b0 b u) "median_coef" j v ↔ v = mestTrue b0 b c j)
  /-- Huber regression with threshold `k > 0`, under the same conditions. -/
  huberCoef_iff : ∀ n xs b0 b u c k j v, n ≥ 1 → b.length = xs.length → 0 < k →
    (∀ x ∈ xs, exprInLp x 1) → exprsAffIndep xs →
    (∀ x ∈ xs, listsDisjoint u.drawIds x.drawIds = true) → exprSymmetric u c →
    exprLocalMass u c → j ≤ xs.length →
    (dgpHuberCoef (.linearVec n xs b0 b u) k j v ↔ v = mestTrue b0 b c j)
  not_namedCoef_linearVec_gt : ∀ n xs b0 b u name j v, xs.length < j →
    ¬ dgpNamedCoef (.linearVec n xs b0 b u) name j v
  not_huberCoef_linearVec_gt : ∀ n xs b0 b u k j v, xs.length < j →
    ¬ dgpHuberCoef (.linearVec n xs b0 b u) k j v
  not_namedCoef_linearVec_singular : ∀ n xs b0 b u name j v, regSingular xs = true →
    ¬ dgpNamedCoef (.linearVec n xs b0 b u) name j v
  not_huberCoef_linearVec_singular : ∀ n xs b0 b u k j v, regSingular xs = true →
    ¬ dgpHuberCoef (.linearVec n xs b0 b u) k j v
  /-- The OLS estimand exists only when the regressors and the response, hence the error, are in
      `L²`; the median and Huber estimands need regressors in `L¹`. -/
  inLp_of_olsCoef : ∀ n xs b0 b u j v, dgpNamedCoef (.linearVec n xs b0 b u) "ols_coef" j v →
    ∀ e ∈ u :: xs, exprInLp e 2
  inLp_of_medianCoef : ∀ n xs b0 b u j v,
    dgpNamedCoef (.linearVec n xs b0 b u) "median_coef" j v → ∀ x ∈ xs, exprInLp x 1
  inLp_of_huberCoef : ∀ n xs b0 b u k j v, dgpHuberCoef (.linearVec n xs b0 b u) k j v →
    ∀ x ∈ xs, exprInLp x 1
  /-- Identification of the GLM coefficients: for bounded affinely independent regressors the
      population score equation of a well-specified `glmVec` has a unique root, namely the true
      coefficient vector. -/
  glmCoef_glmVec : ∀ n fam xs b0 b j v, glmVecValid n fam xs b = true →
    (∀ e ∈ xs, exprBounded e) → exprsAffIndep xs → (b0 :: b)[j]? = some v →
    dgpNamedCoef (.glmVec n fam xs b0 b) "glm_coef" j v
  not_glmCoef_glmVec : ∀ n fam xs b0 b j v w, glmVecValid n fam xs b = true →
    (∀ e ∈ xs, exprBounded e) → exprsAffIndep xs → (b0 :: b)[j]? = some w → w ≠ v →
    ¬ dgpNamedCoef (.glmVec n fam xs b0 b) "glm_coef" j v
  dgpStationary : DGP → Prop
  dgpIndepCensoring : DGP → Prop
  dgpWeightedExchangeable : DGP → Prop

  survivalCox_exchangeable : ∀ n xs b0 b eC, n ≥ 1 → xs.isEmpty = false → b.length = xs.length →
    xs.all Expr.wellFormed = true → eC.wellFormed = true →
    dgpRowExchangeable (.survivalCox n xs b0 b eC)
  survivalCox_clusterIndep : ∀ n minG xs b0 b eC, n ≥ minG → xs.isEmpty = false →
    b.length = xs.length → xs.all Expr.wellFormed = true → eC.wellFormed = true →
    dgpClusterIndep (.survivalCox n xs b0 b eC) minG
  multinomialLogit_exchangeable : ∀ n xs etas, n ≥ 1 → etas.isEmpty = false →
    xs.all Expr.wellFormed = true → etas.all Expr.wellFormed = true →
    dgpRowExchangeable (.multinomialLogit n xs etas)
  multinomialLogit_clusterIndep : ∀ n minG xs etas, n ≥ minG → etas.isEmpty = false →
    xs.all Expr.wellFormed = true → etas.all Expr.wellFormed = true →
    dgpClusterIndep (.multinomialLogit n xs etas) minG
  overlap_multinomialLogit : ∀ n xs etas eta lo, 0 < eta →
    (∀ e ∈ etas, exprSupport e e.support) → multinomialOverlapLo etas = some lo → eta ≤ lo →
    dgpOverlap (.multinomialLogit n xs etas) eta
  not_overlap_multinomialLogit_nonpos : ∀ n xs etas eta, ¬ (0 < eta) →
    ¬ dgpOverlap (.multinomialLogit n xs etas) eta
  not_overlap_multinomialLogit_fullSupport : ∀ n xs e1 eta, 0 < eta → exprFullSupport e1 →
    ¬ dgpOverlap (.multinomialLogit n xs [e1]) eta
  stationary_ar1 : ∀ n phi eps, -1 < phi → phi < 1 → exprInLp eps 2 →
    dgpStationary (.ar1 n phi eps)
  not_stationary_ar1_unitRoot : ∀ n phi eps, ¬ (-1 < phi ∧ phi < 1) →
    ¬ dgpStationary (.ar1 n phi eps)
  not_stationary_ar1_notL2 : ∀ n phi eps, ¬ exprInLp eps 2 →
    ¬ dgpStationary (.ar1 n phi eps)
  indepCensoring_survivalCox : ∀ n xs b0 b eC,
    exprCondIndep [eC] [coxEventTime b0 b xs] xs →
    exprSupport eC eC.support → eC.isNonnegSupport = true →
    exprBounded (linPredExpr b0 b xs) →
    dgpIndepCensoring (.survivalCox n xs b0 b eC)
  not_indepCensoring_survivalCox_unbounded : ∀ n xs b0 b eC,
    ¬ exprBounded (linPredExpr b0 b xs) →
    ¬ dgpIndepCensoring (.survivalCox n xs b0 b eC)
  weightedExchangeable_covShift : ∀ n eX eW,
    exprSupport eW eW.support → eW.isStrictlyPositive = true → exprInLp eW 1 →
    dgpWeightedExchangeable (.weightedCovShift n eX eW)
  not_weightedExchangeable_covShift_notL1 : ∀ n eX eW,
    ¬ exprInLp eW 1 →
    ¬ dgpWeightedExchangeable (.weightedCovShift n eX eW)
  condIndep_of_split : ∀ as bs cs, condIndepSplit as bs cs = true → exprCondIndep as bs cs
  /-- A non-degenerate expression independent of `C` is not conditionally independent of itself. -/
  not_condIndep_shared : ∀ as bs cs a, a ∈ as → a ∈ bs → a.indepOfCs cs = true →
    exprNonDegenerate a → ¬ exprCondIndep as bs cs
  /-- A covariance witness between parts of `a ∈ as` and `b ∈ bs` independent of `C`. -/
  not_condIndep_cov : ∀ as bs cs a b, a ∈ as → b ∈ bs → covRefutePair cs a b = true →
    ¬ exprCondIndep as bs cs
  /-- `E[e | C] = m` a.s. for the values `C` of `cs`. -/
  exprMeanIndep : Expr → List Expr → Rat → Prop
  meanIndep_of_indep : ∀ e cs m, e.indepOfCs cs = true → exprHasMean e m → exprMeanIndep e cs m
  meanIndep_add : ∀ e1 e2 cs a b, exprMeanIndep e1 cs a → exprMeanIndep e2 cs b →
    exprMeanIndep (.add e1 e2) cs (a + b)
  meanIndep_scale : ∀ c e cs a, exprMeanIndep e cs a → exprMeanIndep (.scale c e) cs (c * a)
  meanIndep_mul : ∀ h u cs, (h.residDecls cs).isEmpty = true → u.indepOfCs cs = true →
    exprHasMean u 0 → exprInLp h 1 → exprInLp u 1 → exprMeanIndep (.mul h u) cs 0
  meanIndep_mul_comm : ∀ h u cs m, exprMeanIndep (.mul h u) cs m → exprMeanIndep (.mul u h) cs m
  not_meanIndep_of_ne : ∀ e cs m m', exprMeanIndep e cs m → m ≠ m' → ¬ exprMeanIndep e cs m'
  /-- Within every cluster, the rows are mutually conditionally independent given `cs`. -/
  dgpClusterCondIndep : DGP → List Expr → Prop
  clusterCondIndep_of_split : ∀ q cs, clusterCondIndepSplit q cs = true → dgpClusterCondIndep q cs
  /-- An expression without draws is a constant. -/
  not_nonDegenerate_of_noDraws : ∀ e, e.drawIds = [] → ¬ exprNonDegenerate e
  /-- `a, b ∈ L²` and `Cov(a, b) ≠ 0`. -/
  exprCorrelated : Expr → Expr → Prop
  correlated_of_witness : ∀ a b, correlatedWitness a b = true → exprCorrelated a b
  not_correlated_of_indep : ∀ a b, exprIndep a b → ¬ exprCorrelated a b
  /-- A constant or repeated regressor gives an exact affine dependency. -/
  not_affIndep_of_singular : ∀ xs, regSingular xs = true → ¬ exprsAffIndep xs
  /-- `e - E e` is sub-Gaussian with variance proxy `c ≥ 0`. -/
  exprSubGaussian : Expr → Rat → Prop
  subG_const : ∀ c, exprSubGaussian (.const c) 0
  subG_normal : ∀ id mu s, s > 0 → exprSubGaussian (.draw id (.normal mu s)) (s * s)
  /-- Hoeffding's lemma. -/
  subG_bounded : ∀ e a b, exprSupport e ⟨.fin a, .fin b⟩ →
    exprSubGaussian e ((b - a) * (b - a) / 4)
  subG_scale : ∀ k e c, exprSubGaussian e c → exprSubGaussian (.scale k e) (k * k * c)
  subG_add : ∀ e1 e2 c1 c2, exprIndep e1 e2 → exprSubGaussian e1 c1 → exprSubGaussian e2 c2 →
    exprSubGaussian (.add e1 e2) (c1 + c2)
  subG_mono : ∀ e c c', exprSubGaussian e c → c ≤ c' → exprSubGaussian e c'
  not_subG_of_not_inLp : ∀ e c p, 1 ≤ p → ¬ exprInLp e p → ¬ exprSubGaussian e c
  not_subG_normal : ∀ id mu s c, s > 0 → c < s * s →
    ¬ exprSubGaussian (.draw id (.normal mu s)) c
  /-- The law of `e` has no atoms. -/
  exprNoAtoms : Expr → Prop
  noAtoms_draw : ∀ id d, d.isContinuous = true → exprNoAtoms (.draw id d)
  noAtoms_scale : ∀ c e, c ≠ 0 → exprNoAtoms e → exprNoAtoms (.scale c e)
  noAtoms_sqrtScale : ∀ c e, c > 0 → exprNoAtoms e → exprNoAtoms (.sqrtScale c e)
  noAtoms_add_left : ∀ e1 e2, exprIndep e1 e2 → exprNoAtoms e1 → exprNoAtoms (.add e1 e2)
  noAtoms_add_right : ∀ e1 e2, exprIndep e1 e2 → exprNoAtoms e2 → exprNoAtoms (.add e1 e2)
  noAtoms_mul : ∀ e1 e2, exprIndep e1 e2 → exprNoAtoms e1 → exprNoAtoms e2 →
    exprNoAtoms (.mul e1 e2)
  noAtoms_logistic : ∀ e, exprNoAtoms e → exprNoAtoms (.logistic e)
  noAtoms_tanh : ∀ e, exprNoAtoms e → exprNoAtoms (.tanh e)
  noAtoms_exp : ∀ e, exprNoAtoms e → exprNoAtoms (.exp e)
  noAtoms_abs : ∀ e, exprNoAtoms e → exprNoAtoms (.abs e)
  noAtoms_ncdf : ∀ e, exprNoAtoms e → exprNoAtoms (.ncdf e)
  noAtoms_center : ∀ e, exprNoAtoms e → exprNoAtoms (.center e)
  /-- A finitely valued expression has an atom. -/
  not_noAtoms_finite : ∀ e, e.isFiniteValued = true → ¬ exprNoAtoms e
  /-- `e` is an `L`-Lipschitz function of the values of `xs` (sup norm). -/
  exprLipschitz : Expr → List Expr → Rat → Prop
  lipschitz_of_lip : ∀ e xs l L, e.lipConst xs = some l → l ≤ L → exprLipschitz e xs L

-- ---------------------------------------------------------------------------
-- Primitive-distribution laws, derived from Mathlib (`DGPType.Laws`)
-- ---------------------------------------------------------------------------

namespace ProbSemantics

variable (S : ProbSemantics)

theorem support_primitive (id : String) (d : Dist) (h : d.wellFormed = true) :
    S.exprSupport (.draw id d) d.support :=
  (S.draw_support id d _ h).2 (d.lawSupport h)

/-- A well-formed primitive draw is not supported in `[lo, hi]` when the checker finds
    positive mass outside it (`Dist.supportEscapes`). -/
theorem not_support_draw (id : String) (d : Dist) (lo hi : Rat) (hwf : d.wellFormed = true)
    (h : d.supportEscapes lo hi = true) :
    ¬ S.exprSupport (.draw id d) ⟨.fin lo, .fin hi⟩ :=
  fun hs => Dist.not_lawSupport h ((S.draw_support id d _ hwf).1 hs)

theorem not_bounded_gamma (id : String) (k : Rat) (hk : k > 0) :
    ¬ S.exprBounded (.draw id (.gamma k)) :=
  fun h => not_lawBounded_gamma k hk
    ((S.draw_bounded id _ (by simpa [Dist.wellFormed] using hk)).1 h)

theorem bounded_truncNormal (id : String) (mu sigma a b : Rat) (hσ : sigma > 0) (hab : a < b) :
    S.exprBounded (.draw id (.truncNormal mu sigma a b)) :=
  (S.draw_bounded id _ (by simp [Dist.wellFormed, hσ, hab])).2
    (lawBounded_truncNormal mu sigma a b)

theorem bounded_uniform (id : String) (a b : Rat) (hab : a < b) :
    S.exprBounded (.draw id (.uniform a b)) :=
  (S.draw_bounded id _ (by simp [Dist.wellFormed, hab])).2 (lawBounded_uniform a b)

theorem bounded_bernoulli (id : String) (p : Rat) (h0 : 0 ≤ p) (h1 : p ≤ 1) :
    S.exprBounded (.draw id (.bernoulli p)) :=
  (S.draw_bounded id _ (by simp [Dist.wellFormed, h0, h1])).2 (lawBounded_bernoulli p)

theorem not_bounded_normal (id : String) (mu sigma : Rat) (hσ : sigma > 0) :
    ¬ S.exprBounded (.draw id (.normal mu sigma)) :=
  fun h => not_lawBounded_normal mu sigma hσ
    ((S.draw_bounded id _ (by simpa [Dist.wellFormed] using hσ)).1 h)

theorem not_bounded_studentT (id : String) (nu : Rat) (hν : nu > 0) :
    ¬ S.exprBounded (.draw id (.studentT nu)) :=
  fun h => not_lawBounded_studentT hν
    ((S.draw_bounded id _ (by simpa [Dist.wellFormed] using hν)).1 h)

theorem inLp_normal (id : String) (mu sigma p : Rat) (hσ : sigma > 0) (_ : p ≥ 1) :
    S.exprInLp (.draw id (.normal mu sigma)) p :=
  (S.draw_inLp id _ p (by simpa [Dist.wellFormed] using hσ)).2 (lawInLp_normal mu sigma p)

theorem inLp_studentT (id : String) (nu p : Rat) (hν : nu > 0) (hp : p ≥ 1) (hlt : p < nu) :
    S.exprInLp (.draw id (.studentT nu)) p :=
  (S.draw_inLp id _ p (by simpa [Dist.wellFormed] using hν)).2
    ((lawInLp_studentT_iff hν hp).2 hlt)

theorem not_inLp_studentT (id : String) (nu p : Rat) (hν : nu > 0) (hp : p ≥ 1)
    (hge : ¬ (p < nu)) : ¬ S.exprInLp (.draw id (.studentT nu)) p :=
  fun h => hge ((lawInLp_studentT_iff hν hp).1
    ((S.draw_inLp id _ p (by simpa [Dist.wellFormed] using hν)).1 h))

theorem inLp_gamma (id : String) (k p : Rat) (hk : k > 0) :
    S.exprInLp (.draw id (.gamma k)) p :=
  (S.draw_inLp id _ p (by simpa [Dist.wellFormed] using hk)).2 (lawInLp_gamma k p hk)

theorem hasMean_draw (id : String) (d : Dist) {m : Rat} (h : d.mean = some m) :
    S.exprHasMean (.draw id d) m :=
  S.draw_hasMean id d m (Dist.wellFormed_of_mean h) (d.lawHasMean h)

theorem nonDegen_draw (id : String) (d : Dist) (h : d.nonDegenerate = true) :
    S.exprNonDegenerate (.draw id d) :=
  S.draw_nonDegenerate id d (Dist.wellFormed_of_nonDegenerate h) (d.lawNonDegenerate h)

theorem bounded_categorical (id : String) (qs : List Rat) (h : catWellFormed qs = true) :
    S.exprBounded (.draw id (.categorical qs)) :=
  (S.draw_bounded id (.categorical qs) h).2 (lawBounded_categorical qs h)

end ProbSemantics

def ProbSemantics.satisfies (S : ProbSemantics) (q : DGP) : Contract → Prop
  | .hasSupport lo hi =>
    match q.primaryExpr with
    | some e => S.exprSupport e ⟨.fin lo, .fin hi⟩
    | none => False
  | .inLp p =>
    match q.primaryExpr with
    | some e => S.exprInLp e p
    | none => False
  | .bounded =>
    match q.primaryExpr with
    | some e => S.exprBounded e
    | none => False
  | .rowExchangeable => S.dgpRowExchangeable q
  | .clusterIndep minG => S.dgpClusterIndep q minG
  | .namedTarget name val => S.dgpNamedTarget q name val
  | .designInLp p =>
    match q with
    | .clusterLinear _ _ _ _ x u => S.exprInLp x p ∧ S.exprInLp u p
    | _ => False
  | .component j c' =>
    match q with
    | .iidVec n es =>
      match es[j]? with
      | some e => S.satisfies (.iid n e) c'
      | none => False
    | _ => False
  | .gaussian =>
    match q.primaryExpr with
    | some e => S.exprGaussian e
    | none => False
  | .jointlyGaussian =>
    match q with
    | .iidVec _ es => S.exprJointGaussian es
    | _ => False
  | .equalLaw =>
    match q with
    | .twoSample _ _ e1 e2 => S.exprEqLaw e1 e2
    | _ => False
  | .equalScale =>
    match q with
    | .twoSample _ _ e1 e2 => S.exprEqScale e1 e2
    | _ => False
  | .namedCoef name j v => S.dgpNamedCoef q name j v
  | .conj c1 c2 => S.satisfies q c1 ∧ S.satisfies q c2
  | .overlap eta => S.dgpOverlap q eta
  | .symmetric c =>
    match q.primaryExpr with
    | some e => S.exprSymmetric e c
    | none => False
  | .nullsUniform => S.dgpNullsUniform q
  | .prds => S.dgpPrds q
  | .huberCoef k j v => S.dgpHuberCoef q k j v
  | .stationary => S.dgpStationary q
  | .indepCensoring => S.dgpIndepCensoring q
  | .weightedExchangeable => S.dgpWeightedExchangeable q
  | .condIndep as bs cs => S.exprCondIndep as bs cs
  | .meanIndep e cs m => S.exprMeanIndep e cs m
  | .clusterCondIndep cs => S.dgpClusterCondIndep q cs
  | .nonDegenerate =>
    match q.primaryExpr with
    | some e => S.exprNonDegenerate e
    | none => False
  | .correlated a b => S.exprCorrelated a b
  | .fullRankDesign =>
    match q.regressors with
    | some xs => S.exprsAffIndep xs
    | none => False
  | .subGaussian c =>
    match q.primaryExpr with
    | some e => S.exprSubGaussian e c
    | none => False
  | .noAtoms =>
    match q.primaryExpr with
    | some e => S.exprNoAtoms e
    | none => False
  | .lipschitz e xs L => S.exprLipschitz e xs L
  | .dependent as bs cs => ¬ S.exprCondIndep as bs cs

-- ---------------------------------------------------------------------------
-- Helper soundness lemmas by structural induction
-- ---------------------------------------------------------------------------

theorem exprSupport_sound (S : ProbSemantics) (e : Expr) (hwf : e.wellFormed = true) :
    S.exprSupport e e.support := by
  induction e with
  | draw id d => exact S.support_primitive id d hwf
  | const c => exact S.support_const c
  | add e1 e2 ih1 ih2 =>
    simp only [Expr.wellFormed, Bool.and_eq_true] at hwf
    exact S.support_add e1 e2 e1.support e2.support (ih1 hwf.1) (ih2 hwf.2)
  | scale c e ih =>
    exact S.support_scale c e e.support (ih hwf)
  | mul e1 e2 ih1 ih2 =>
    simp only [Expr.wellFormed, Bool.and_eq_true] at hwf
    exact S.support_mul e1 e2 e1.support e2.support (ih1 hwf.1) (ih2 hwf.2)
  | logistic e ih =>
    exact S.support_logistic e e.support (ih hwf)
  | clip e a b ih =>
    simp only [Expr.wellFormed, Bool.and_eq_true, decide_eq_true_eq] at hwf
    exact S.support_clip e a b e.support hwf.2 (ih hwf.1)
  | tanh e _ => exact S.support_tanh e
  | exp e ih => exact S.support_exp e e.support (ih hwf)
  | sqrtScale c e ih =>
    simp only [Expr.wellFormed, Bool.and_eq_true] at hwf
    exact S.support_sqrtScale c e e.support (ih hwf.2)
  | abs e ih => exact S.support_abs e e.support (ih hwf)
  | ncdf e ih => exact S.support_ncdf e e.support (ih hwf)
  | sin e _ => exact S.support_sin e
  | ind e c _ => exact S.support_ind e c
  | center e ih => exact S.support_center e e.support (ih hwf)

/-- What a verdict claims about the proposition `P`: `P` when certified, `¬ P` when refuted, and
nothing otherwise. Soundness of the checker is `(check q c).Holds (S.satisfies q c)`. -/
def Verdict.Holds (P : Prop) : Verdict → Prop
  | .certified => P
  | .refuted => ¬ P
  | _ => True

theorem Verdict.holds_of {P : Prop} {v : Verdict} (hc : v = .certified → P)
    (hr : v = .refuted → ¬ P) : v.Holds P := by
  cases v
  · exact hc rfl
  · trivial
  · exact hr rfl
  · trivial

theorem Verdict.Holds.cert {P : Prop} {v : Verdict} (h : v.Holds P) (hv : v = .certified) : P := by
  subst hv; exact h

theorem Verdict.Holds.refute {P : Prop} {v : Verdict} (h : v.Holds P) (hv : v = .refuted) : ¬ P := by
  subst hv; exact h

/-- Closes `Verdict.Holds P v` when every branch of `v` is `.unknown` or `.invalidInput`. -/
syntax "no_claim" : tactic
macro_rules
  | `(tactic| no_claim) =>
    `(tactic| first | trivial | (simp only [Verdict.Holds]; done) | (split <;> no_claim))

theorem hasFullSupport_sound (S : ProbSemantics) (e : Expr) :
    e.hasFullSupport = true → S.exprFullSupport e := by
  induction e with
  | draw id d =>
    intro h
    cases d with
    | normal mu sigma =>
      simp only [Expr.hasFullSupport, Dist.hasFullSupport, decide_eq_true_eq] at h
      exact S.draw_fullSupport id _ (by simpa [Dist.wellFormed] using h) (lawFullSupport_normal mu sigma h)
    | studentT nu =>
      simp only [Expr.hasFullSupport, Dist.hasFullSupport, decide_eq_true_eq] at h
      exact S.draw_fullSupport id _ (by simpa [Dist.wellFormed] using h) (lawFullSupport_studentT h)
    | truncNormal _ _ _ _ => simp [Expr.hasFullSupport, Dist.hasFullSupport] at h
    | uniform _ _ => simp [Expr.hasFullSupport, Dist.hasFullSupport] at h
    | bernoulli _ => simp [Expr.hasFullSupport, Dist.hasFullSupport] at h
    | gamma _ => simp [Expr.hasFullSupport, Dist.hasFullSupport] at h
    | categorical _ => simp [Expr.hasFullSupport, Dist.hasFullSupport] at h
  | scale c e ih =>
    intro h
    simp only [Expr.hasFullSupport, Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at h
    exact S.fullSupport_scale c e h.1 (ih h.2)
  | sqrtScale c e ih =>
    intro h
    simp only [Expr.hasFullSupport, Bool.and_eq_true, decide_eq_true_eq] at h
    exact S.fullSupport_sqrtScale c e h.1 (ih h.2)
  | add e1 e2 ih1 ih2 =>
    intro h
    simp only [Expr.hasFullSupport, Bool.and_eq_true, Bool.or_eq_true] at h
    rcases h.2 with h1 | h2
    · exact S.fullSupport_add_left e1 e2 (S.indep_of_disjoint e1 e2 h.1) (ih1 h1)
    · exact S.fullSupport_add_right e1 e2 (S.indep_of_disjoint e1 e2 h.1) (ih2 h2)
  | const _ => intro h; simp [Expr.hasFullSupport] at h
  | mul _ _ _ _ => intro h; simp [Expr.hasFullSupport] at h
  | logistic _ _ => intro h; simp [Expr.hasFullSupport] at h
  | clip _ _ _ _ => intro h; simp [Expr.hasFullSupport] at h
  | tanh _ _ => intro h; simp [Expr.hasFullSupport] at h
  | exp _ _ => intro h; simp [Expr.hasFullSupport] at h
  | abs _ _ => intro h; simp [Expr.hasFullSupport] at h
  | ncdf _ _ => intro h; simp [Expr.hasFullSupport] at h
  | sin _ _ => intro h; simp [Expr.hasFullSupport] at h
  | ind _ _ _ => intro h; simp [Expr.hasFullSupport] at h
  | center e ih => intro h; exact S.fullSupport_center e (ih h)

theorem checkBoundedExpr_holds (S : ProbSemantics) (e : Expr) :
    (checkBoundedExpr e).Holds (S.exprBounded e) := by
  induction e with
  | draw id d =>
    cases d with
    | normal mu sigma =>
      simp only [checkBoundedExpr]; split
      · exact S.not_bounded_normal id mu sigma ‹_›
      · no_claim
    | truncNormal mu sigma a b =>
      simp only [checkBoundedExpr]; split
      · rename_i h; simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        exact S.bounded_truncNormal id mu sigma a b h.1 h.2
      · no_claim
    | studentT nu =>
      simp only [checkBoundedExpr]; split
      · exact S.not_bounded_studentT id nu ‹_›
      · no_claim
    | uniform a b =>
      simp only [checkBoundedExpr]; split
      · exact S.bounded_uniform id a b ‹_›
      · no_claim
    | bernoulli p =>
      simp only [checkBoundedExpr]; split
      · rename_i h; simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        exact S.bounded_bernoulli id p h.1 h.2
      · no_claim
    | gamma k =>
      simp only [checkBoundedExpr]; split
      · exact S.not_bounded_gamma id k ‹_›
      · no_claim
    | categorical qs =>
      simp only [checkBoundedExpr]; split
      · exact S.bounded_categorical id qs ‹_›
      · no_claim
  | const c => simp only [checkBoundedExpr]; exact S.bounded_const c
  | add e1 e2 ih1 ih2 =>
    simp only [checkBoundedExpr]; split
    · rename_i h; simp only [Bool.and_eq_true, beq_iff_eq] at h
      exact S.bounded_add e1 e2 (ih1.cert h.1) (ih2.cert h.2)
    · split
      · rename_i hr
        simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hr
        rcases hr.2 with h1 | h2
        · exact S.not_bounded_add_left e1 e2 (S.indep_of_disjoint e1 e2 hr.1) (ih1.refute h1)
        · exact S.not_bounded_add_right e1 e2 (S.indep_of_disjoint e1 e2 hr.1) (ih2.refute h2)
      · no_claim
  | scale c e ih =>
    simp only [checkBoundedExpr]; split
    · rename_i h; simp only [beq_iff_eq] at h; subst h; exact S.bounded_scale_zero e
    · rename_i hc; simp only [beq_iff_eq] at hc
      split
      · exact S.bounded_scale c e (ih.cert ‹_›)
      · exact S.not_bounded_scale c e hc (ih.refute ‹_›)
      · no_claim
  | mul e1 e2 ih1 ih2 =>
    simp only [checkBoundedExpr]; split
    · rename_i h; simp only [Bool.and_eq_true, beq_iff_eq] at h
      exact S.bounded_mul e1 e2 (ih1.cert h.1) (ih2.cert h.2)
    · no_claim
  | logistic e _ =>
    simp only [checkBoundedExpr]; split
    · exact S.bounded_logistic e ‹_›
    · no_claim
  | clip e a b _ =>
    simp only [checkBoundedExpr]; split
    · rename_i h; simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      exact S.bounded_clip e a b h.1 h.2
    · no_claim
  | tanh e _ =>
    simp only [checkBoundedExpr]; split
    · exact S.bounded_tanh e
    · no_claim
  | exp e _ =>
    simp only [checkBoundedExpr]; split
    · rename_i b hb
      split
      · exact S.bounded_exp e e.support b (exprSupport_sound S e ‹_›) hb
      · no_claim
    · split
      · rename_i hr
        simp only [Bool.and_eq_true] at hr
        exact S.not_bounded_exp_of_fullSupport e (hasFullSupport_sound S e hr.2)
      · no_claim
  | sqrtScale c e ih =>
    simp only [checkBoundedExpr]; split
    · no_claim
    · rename_i hcond
      split
      · rename_i h; simp only [beq_iff_eq] at h; subst h
        exact S.bounded_sqrtScale_zero e
      · rename_i hc; simp only [beq_iff_eq] at hc
        split
        · exact S.bounded_sqrtScale c e (ih.cert ‹_›)
        · have hc0 : ¬ c < 0 := hcond
          have hcpos : c > 0 := lt_of_le_of_ne (not_lt.mp hc0) (Ne.symm hc)
          exact S.not_bounded_sqrtScale c e hcpos (ih.refute ‹_›)
        · no_claim
  | abs e ih =>
    simp only [checkBoundedExpr]
    exact Verdict.holds_of (fun h => S.bounded_abs e (ih.cert h)) (fun h => S.not_bounded_abs e (ih.refute h))
  | ncdf e _ =>
    simp only [checkBoundedExpr]; split
    · exact S.bounded_ncdf e
    · no_claim
  | sin e _ =>
    simp only [checkBoundedExpr]; split
    · exact S.bounded_sin e
    · no_claim
  | ind e c _ =>
    simp only [checkBoundedExpr]; split
    · exact S.bounded_ind e c
    · no_claim
  | center e ih =>
    simp only [checkBoundedExpr]
    exact Verdict.holds_of (fun h => S.bounded_center e (ih.cert h))
      (fun h => S.not_bounded_center e (ih.refute h))

theorem checkBoundedExpr_sound (S : ProbSemantics) (e : Expr) :
    checkBoundedExpr e = .certified → S.exprBounded e :=
  (checkBoundedExpr_holds S e).cert

theorem checkBoundedExpr_refute_sound (S : ProbSemantics) (e : Expr) :
    checkBoundedExpr e = .refuted → ¬ S.exprBounded e :=
  (checkBoundedExpr_holds S e).refute

private theorem of_not_or_not {p : Prop} [Decidable p] {b : Bool}
    (h : ¬ ((!decide p || !b) = true)) : p ∧ b = true := by
  cases hb : b <;> by_cases hp : p <;> simp [hb, hp] at h ⊢

theorem LpTab.get_const (v : Verdict) (j : Nat) : (LpTab.const v).get j = v := by
  simp [LpTab.get, LpTab.const]

theorem LpTab.get_ofFn (m : Nat) (f : Nat → Verdict) (tail : Verdict) (j : Nat) :
    (LpTab.ofFn m f tail).get j = if j < m then f j else tail := by
  unfold LpTab.get LpTab.ofFn
  by_cases h : j < m
  · simp [Array.getD_eq_getD_getElem?, h]
  · simp [Array.getD_eq_getD_getElem?, h]

theorem LpTab.get_tail {t : LpTab} {j : Nat} (h : t.head.size ≤ j) : t.get j = t.tail := by
  simp [LpTab.get, Array.getD_eq_getD_getElem?, h]

theorem LpTab.get_comb (g : Verdict → Verdict → Verdict → Verdict → Verdict) (t1 t2 : LpTab)
    (j : Nat) :
    (LpTab.comb g t1 t2).get j = g (t1.get j) (t2.get j) (t1.get (j + 1)) (t2.get (j + 1)) := by
  unfold LpTab.comb
  rw [LpTab.get_ofFn]
  split
  · rfl
  · rename_i h
    have h1 : t1.head.size ≤ j := by omega
    have h2 : t2.head.size ≤ j := by omega
    rw [LpTab.get_tail h1, LpTab.get_tail h2, LpTab.get_tail (by omega : t1.head.size ≤ j + 1),
      LpTab.get_tail (by omega : t2.head.size ≤ j + 1)]

theorem lpDoublings_iff (nu : Rat) : ∀ (k : Nat) (p : Rat) (j : Nat), 0 < p →
    (∀ i, k ≤ i → nu ≤ p * 2 ^ i) → (j < lpDoublings nu k p ↔ p * 2 ^ j < nu) := by
  intro k
  induction k with
  | zero =>
    intro p j hp hk
    have := hk j (Nat.zero_le _)
    simp only [lpDoublings]
    exact ⟨fun h => by omega, fun h => absurd h (not_lt.2 this)⟩
  | succ k ih =>
    intro p j hp hk
    simp only [lpDoublings]
    split
    · rename_i hlt
      cases j with
      | zero => simpa using hlt
      | succ j =>
        have := ih (2 * p) j (by positivity) (fun i hi => by
          have := hk (i + 1) (by omega)
          calc nu ≤ p * 2 ^ (i + 1) := this
            _ = 2 * p * 2 ^ i := by ring)
        have e : p * 2 ^ (j + 1) = 2 * p * 2 ^ j := by ring
        rw [Nat.add_lt_add_iff_right, this, e]
    · rename_i hge
      have h1 : (1 : Rat) ≤ 2 ^ j := one_le_pow₀ (by norm_num)
      constructor
      · intro h; omega
      · intro h; exfalso; nlinarith

theorem isExpInAllLp_sound (S : ProbSemantics) (e : Expr) :
    e.isExpInAllLp = true → S.exprExpAllLp e := by
  induction e with
  | const c => intro _; exact S.expAllLp_const c
  | draw id d =>
    intro h
    cases d with
    | normal mu sigma =>
      simp only [Expr.isExpInAllLp, decide_eq_true_eq] at h
      exact S.draw_expAllLp id _ (by simpa [Dist.wellFormed] using h) (lawExpAllLp_normal mu sigma)
    | truncNormal mu sigma a b =>
      simp only [Expr.isExpInAllLp, Bool.and_eq_true, decide_eq_true_eq] at h
      exact S.expAllLp_of_bounded _ (S.bounded_truncNormal id mu sigma a b h.1 h.2)
    | uniform a b =>
      simp only [Expr.isExpInAllLp, decide_eq_true_eq] at h
      exact S.expAllLp_of_bounded _ (S.bounded_uniform id a b h)
    | bernoulli p =>
      simp only [Expr.isExpInAllLp, Bool.and_eq_true, decide_eq_true_eq] at h
      exact S.expAllLp_of_bounded _ (S.bounded_bernoulli id p h.1 h.2)
    | studentT _ => simp [Expr.isExpInAllLp] at h
    | gamma _ => simp [Expr.isExpInAllLp] at h
    | categorical qs =>
      simp only [Expr.isExpInAllLp] at h
      exact S.expAllLp_of_bounded _ (S.bounded_categorical id qs h)
  | scale c e ih =>
    intro h; simp only [Expr.isExpInAllLp] at h
    exact S.expAllLp_scale c e (ih h)
  | sqrtScale c e ih =>
    intro h; simp only [Expr.isExpInAllLp, Bool.and_eq_true, decide_eq_true_eq] at h
    exact S.expAllLp_sqrtScale c e h.1 (ih h.2)
  | add e1 e2 ih1 ih2 =>
    intro h; simp only [Expr.isExpInAllLp, Bool.and_eq_true] at h
    exact S.expAllLp_add e1 e2 (ih1 h.1) (ih2 h.2)
  | logistic e _ =>
    intro h; simp only [Expr.isExpInAllLp] at h
    exact S.expAllLp_of_bounded _ (S.bounded_logistic e h)
  | tanh e _ =>
    intro _; exact S.expAllLp_of_bounded _ (S.bounded_tanh e)
  | clip e a b _ =>
    intro h; simp only [Expr.isExpInAllLp, Bool.and_eq_true, decide_eq_true_eq] at h
    exact S.expAllLp_of_bounded _ (S.bounded_clip e a b h.1 h.2)
  | mul _ _ _ _ => intro h; simp [Expr.isExpInAllLp] at h
  | exp _ _ => intro h; simp [Expr.isExpInAllLp] at h
  | abs _ _ => intro h; simp [Expr.isExpInAllLp] at h
  | ncdf e _ => intro _; exact S.expAllLp_of_bounded _ (S.bounded_ncdf e)
  | sin e _ => intro _; exact S.expAllLp_of_bounded _ (S.bounded_sin e)
  | ind e c _ => intro _; exact S.expAllLp_of_bounded _ (S.bounded_ind e c)
  | center e ih => intro h; exact S.expAllLp_center e (ih h)

theorem lpDoublings_fuel (nu p : Rat) (hp : 1 ≤ p) :
    ∀ i, nu.num.toNat ≤ i → nu ≤ p * 2 ^ i := by
  intro i hi
  have h1 : nu ≤ ((nu.num.toNat : Nat) : Rat) := by
    rcases le_or_gt nu 0 with h | h
    · exact h.trans (Nat.cast_nonneg _)
    · have hnum : 0 < nu.num := Rat.num_pos.2 h
      have e : ((nu.num.toNat : Nat) : Rat) = (nu.num : Rat) := by
        exact_mod_cast Int.toNat_of_nonneg hnum.le
      rw [e]
      calc nu = (nu.num : Rat) / (nu.den : Rat) := (Rat.num_div_den nu).symm
        _ ≤ (nu.num : Rat) :=
          div_le_self (by exact_mod_cast hnum.le) (by exact_mod_cast nu.den_pos)
  have h2 : (i : Rat) < 2 ^ i := by exact_mod_cast Nat.lt_two_pow_self
  have h3 : ((nu.num.toNat : Nat) : Rat) ≤ i := by exact_mod_cast hi
  have h4 : (2 : Rat) ^ i ≤ p * 2 ^ i := by nlinarith [pow_pos (by norm_num : (0:Rat) < 2) i]
  linarith

private theorem lpCert {S : ProbSemantics} {e : Expr} {q : Rat} (hP : S.exprInLp e q) (j : Nat) :
    ((LpTab.const .certified).get j = .certified → S.exprInLp e q) ∧
    ((LpTab.const .certified).get j = .refuted → ¬ S.exprInLp e q) :=
  ⟨fun _ => hP, fun h => by rw [LpTab.get_const] at h; cases h⟩

private theorem lpUnk {S : ProbSemantics} {e : Expr} {q : Rat} (j : Nat) :
    ((LpTab.const .unknown).get j = .certified → S.exprInLp e q) ∧
    ((LpTab.const .unknown).get j = .refuted → ¬ S.exprInLp e q) :=
  ⟨fun h => (by rw [LpTab.get_const] at h; cases h), fun h => by rw [LpTab.get_const] at h; cases h⟩

/-- Soundness of the tabulated `L^p` verdicts: entry `j` is the verdict at `p · 2ʲ`. -/
theorem inLpLevels_sound (S : ProbSemantics) :
    ∀ (e : Expr), e.wellFormed = true → ∀ (p : Rat), 1 ≤ p → ∀ (j : Nat),
      ((inLpLevels e p).get j = .certified → S.exprInLp e (p * 2 ^ j)) ∧
      ((inLpLevels e p).get j = .refuted → ¬ S.exprInLp e (p * 2 ^ j)) := by
  intro e
  induction e with
  | draw id d =>
    intro hwf p hp j
    have hq : 1 ≤ p * 2 ^ j :=
      one_le_mul_of_one_le_of_one_le hp (one_le_pow₀ (by norm_num))
    cases d with
    | normal mu sigma =>
      simp only [Expr.wellFormed, Dist.wellFormed, decide_eq_true_eq] at hwf
      simp only [inLpLevels]
      exact lpCert (S.inLp_normal id mu sigma _ hwf hq) j
    | truncNormal mu sigma a b =>
      simp only [Expr.wellFormed, Dist.wellFormed, Bool.and_eq_true, decide_eq_true_eq] at hwf
      simp only [inLpLevels]
      exact lpCert
        (S.inLp_of_bounded _ _ hq (S.bounded_truncNormal id mu sigma a b hwf.1 hwf.2)) j
    | uniform a b =>
      simp only [Expr.wellFormed, Dist.wellFormed, decide_eq_true_eq] at hwf
      simp only [inLpLevels]
      exact lpCert (S.inLp_of_bounded _ _ hq (S.bounded_uniform id a b hwf)) j
    | bernoulli pr =>
      simp only [Expr.wellFormed, Dist.wellFormed, Bool.and_eq_true, decide_eq_true_eq] at hwf
      simp only [inLpLevels]
      exact lpCert (S.inLp_of_bounded _ _ hq (S.bounded_bernoulli id pr hwf.1 hwf.2)) j
    | gamma k =>
      simp only [Expr.wellFormed, Dist.wellFormed, decide_eq_true_eq] at hwf
      simp only [inLpLevels]
      exact lpCert (S.inLp_gamma id k _ hwf) j
    | categorical qs =>
      simp only [Expr.wellFormed, Dist.wellFormed] at hwf
      simp only [inLpLevels]
      exact lpCert (S.inLp_of_bounded _ _ hq (S.bounded_categorical id qs hwf)) j
    | studentT nu =>
      simp only [Expr.wellFormed, Dist.wellFormed, decide_eq_true_eq] at hwf
      have hnu : (0 : Rat) < nu := hwf
      have hiff := lpDoublings_iff nu nu.num.toNat p j (by linarith) (lpDoublings_fuel nu p hp)
      simp only [inLpLevels, LpTab.get_ofFn]
      by_cases hj : j < lpDoublings nu nu.num.toNat p
      · simp only [hj, if_true]
        exact ⟨fun _ => S.inLp_studentT id nu _ hwf hq (hiff.1 hj), fun h => by cases h⟩
      · simp only [hj, if_false]
        exact ⟨fun h => (by cases h),
          fun _ => S.not_inLp_studentT id nu _ hwf hq (fun hl => hj (hiff.2 hl))⟩
  | const c =>
    intro hwf p hp j
    have hq : 1 ≤ p * 2 ^ j :=
      one_le_mul_of_one_le_of_one_le hp (one_le_pow₀ (by norm_num))
    simp only [inLpLevels]
    exact lpCert (S.inLp_of_bounded _ _ hq (S.bounded_const c)) j
  | add e1 e2 ih1 ih2 =>
    intro hwf p hp j
    have hq : 1 ≤ p * 2 ^ j :=
      one_le_mul_of_one_le_of_one_le hp (one_le_pow₀ (by norm_num))
    simp only [Expr.wellFormed, Bool.and_eq_true] at hwf
    have i1 := ih1 hwf.1 p hp j
    have i2 := ih2 hwf.2 p hp j
    simp only [inLpLevels, LpTab.get_comb]
    split
    · rename_i hb
      simp only [Bool.and_eq_true, beq_iff_eq] at hb
      exact ⟨fun _ => S.inLp_add e1 e2 _ hq (i1.1 hb.1) (i2.1 hb.2), fun h => by cases h⟩
    · split
      · rename_i _ hr
        simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hr
        refine ⟨fun h => (by cases h), fun _ => ?_⟩
        rcases hr.2 with h1 | h2
        · exact S.not_inLp_add_left e1 e2 _ hq (S.indep_of_disjoint e1 e2 hr.1) (i1.2 h1)
        · exact S.not_inLp_add_right e1 e2 _ hq (S.indep_of_disjoint e1 e2 hr.1) (i2.2 h2)
      · exact ⟨fun h => (by cases h), fun h => by cases h⟩
  | scale c e1 ih =>
    intro hwf p hp j
    have hq : 1 ≤ p * 2 ^ j :=
      one_le_mul_of_one_le_of_one_le hp (one_le_pow₀ (by norm_num))
    simp only [inLpLevels]
    split
    · rename_i hc; simp only [beq_iff_eq] at hc; subst hc
      exact lpCert (S.inLp_of_bounded _ _ hq (S.bounded_scale_zero e1)) j
    · rename_i hc; simp only [beq_iff_eq] at hc
      have i := ih hwf p hp j
      exact ⟨fun h => S.inLp_scale c e1 _ hq (i.1 h),
        fun h => S.not_inLp_scale c e1 _ hc hq (i.2 h)⟩
  | mul e1 e2 ih1 ih2 =>
    intro hwf p hp j
    have hq : 1 ≤ p * 2 ^ j :=
      one_le_mul_of_one_le_of_one_le hp (one_le_pow₀ (by norm_num))
    simp only [Expr.wellFormed, Bool.and_eq_true] at hwf
    have i1 := ih1 hwf.1 p hp j
    have i2 := ih2 hwf.2 p hp j
    have i1' := ih1 hwf.1 p hp (j + 1)
    have i2' := ih2 hwf.2 p hp (j + 1)
    have h2 : p * 2 ^ (j + 1) = 2 * (p * 2 ^ j) := by ring
    rw [h2] at i1' i2'
    simp only [inLpLevels, LpTab.get_comb, mulInLp]
    split
    · rename_i hb
      simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hb
      refine ⟨fun _ => ?_, fun h => by cases h⟩
      rcases hb with ((⟨hc1, ha2⟩ | ⟨hc2, ha1⟩) | ⟨⟨hd, ha1⟩, ha2⟩) | ⟨hb1, hb2⟩
      · exact S.inLp_mul_bounded_left e1 e2 _ hq (checkBoundedExpr_sound S e1 hc1) (i2.1 ha2)
      · exact S.inLp_mul_bounded_right e1 e2 _ hq (i1.1 ha1) (checkBoundedExpr_sound S e2 hc2)
      · exact S.inLp_mul_indep e1 e2 _ hq (S.indep_of_disjoint e1 e2 hd) (i1.1 ha1) (i2.1 ha2)
      · exact S.inLp_mul_holder e1 e2 _ hq (i1'.1 hb1) (i2'.1 hb2)
    · split
      · rename_i _ hr
        simp only [Bool.and_eq_true, beq_iff_eq] at hr
        obtain ⟨rfl, hb1⟩ := hr
        exact ⟨fun h => (by cases h), fun _ => S.not_inLp_mul_self e1 _ hq (i1'.2 hb1)⟩
      · exact ⟨fun h => (by cases h), fun h => by cases h⟩
  | logistic e1 _ =>
    intro hwf p hp j
    have hq : 1 ≤ p * 2 ^ j :=
      one_le_mul_of_one_le_of_one_le hp (one_le_pow₀ (by norm_num))
    simp only [inLpLevels]
    exact lpCert (S.inLp_of_bounded _ _ hq (S.bounded_logistic e1 hwf)) j
  | clip e1 a b _ =>
    intro hwf p hp j
    have hq : 1 ≤ p * 2 ^ j :=
      one_le_mul_of_one_le_of_one_le hp (one_le_pow₀ (by norm_num))
    simp only [Expr.wellFormed, Bool.and_eq_true, decide_eq_true_eq] at hwf
    simp only [inLpLevels]
    exact lpCert (S.inLp_of_bounded _ _ hq (S.bounded_clip e1 a b hwf.1 hwf.2)) j
  | tanh e1 _ =>
    intro hwf p hp j
    have hq : 1 ≤ p * 2 ^ j :=
      one_le_mul_of_one_le_of_one_le hp (one_le_pow₀ (by norm_num))
    simp only [inLpLevels]
    exact lpCert (S.inLp_of_bounded _ _ hq (S.bounded_tanh e1)) j
  | exp e1 _ =>
    intro hwf p hp j
    have hq : 1 ≤ p * 2 ^ j :=
      one_le_mul_of_one_le_of_one_le hp (one_le_pow₀ (by norm_num))
    simp only [Expr.wellFormed] at hwf
    simp only [inLpLevels]
    split
    · rename_i hexp
      exact lpCert (S.inLp_exp_of_expAllLp e1 _ hq (isExpInAllLp_sound S e1 hexp)) j
    · split
      · rename_i b hb
        exact lpCert (S.inLp_of_bounded _ _ hq
          (S.bounded_exp e1 e1.support b (exprSupport_sound S e1 hwf) hb)) j
      · exact lpUnk j
  | sqrtScale c e1 ih =>
    intro hwf p hp j
    have hq : 1 ≤ p * 2 ^ j :=
      one_le_mul_of_one_le_of_one_le hp (one_le_pow₀ (by norm_num))
    simp only [Expr.wellFormed, Bool.and_eq_true, decide_eq_true_eq] at hwf
    simp only [inLpLevels]
    split
    · rename_i hc; simp only [beq_iff_eq] at hc; subst hc
      exact lpCert (S.inLp_of_bounded _ _ hq (S.bounded_sqrtScale_zero e1)) j
    · rename_i hc; simp only [beq_iff_eq] at hc
      have i := ih hwf.2 p hp j
      exact ⟨fun h => S.inLp_sqrtScale c e1 _ hq (i.1 h),
        fun h => S.not_inLp_sqrtScale c e1 _ (lt_of_le_of_ne hwf.1 (Ne.symm hc)) hq (i.2 h)⟩
  | abs e1 ih =>
    intro hwf p hp j
    have hq : 1 ≤ p * 2 ^ j :=
      one_le_mul_of_one_le_of_one_le hp (one_le_pow₀ (by norm_num))
    simp only [inLpLevels]
    have i := ih hwf p hp j
    exact ⟨fun h => S.inLp_abs e1 _ hq (i.1 h), fun h => S.not_inLp_abs e1 _ hq (i.2 h)⟩
  | ncdf e1 _ =>
    intro _ p hp j
    have hq : 1 ≤ p * 2 ^ j :=
      one_le_mul_of_one_le_of_one_le hp (one_le_pow₀ (by norm_num))
    simp only [inLpLevels]
    exact lpCert (S.inLp_of_bounded _ _ hq (S.bounded_ncdf e1)) j
  | sin e1 _ =>
    intro _ p hp j
    have hq : 1 ≤ p * 2 ^ j :=
      one_le_mul_of_one_le_of_one_le hp (one_le_pow₀ (by norm_num))
    simp only [inLpLevels]
    exact lpCert (S.inLp_of_bounded _ _ hq (S.bounded_sin e1)) j
  | ind e1 c _ =>
    intro _ p hp j
    have hq : 1 ≤ p * 2 ^ j :=
      one_le_mul_of_one_le_of_one_le hp (one_le_pow₀ (by norm_num))
    simp only [inLpLevels]
    exact lpCert (S.inLp_of_bounded _ _ hq (S.bounded_ind e1 c)) j
  | center e1 ih =>
    intro hwf p hp j
    have hq : 1 ≤ p * 2 ^ j :=
      one_le_mul_of_one_le_of_one_le hp (one_le_pow₀ (by norm_num))
    simp only [inLpLevels]
    have i := ih hwf p hp j
    exact ⟨fun h => S.inLp_center e1 _ hq (i.1 h), fun h => S.not_inLp_center e1 _ hq (i.2 h)⟩

private theorem checkInLpExpr_levels (S : ProbSemantics) (e : Expr) (p : Rat) :
    (checkInLpExpr e p = .certified → S.exprInLp e p) ∧
    (checkInLpExpr e p = .refuted → ¬ S.exprInLp e p) := by
  unfold checkInLpExpr
  split
  · exact ⟨fun h => (by cases h), fun h => by cases h⟩
  · rename_i hcond
    obtain ⟨hp, hwf⟩ := of_not_or_not hcond
    simpa using inLpLevels_sound S e hwf p hp 0

theorem checkInLpExpr_sound (S : ProbSemantics) (e : Expr) :
    ∀ p, checkInLpExpr e p = .certified → S.exprInLp e p :=
  fun p => (checkInLpExpr_levels S e p).1

theorem checkInLpExpr_refute_sound (S : ProbSemantics) (e : Expr) :
    ∀ p, checkInLpExpr e p = .refuted → ¬ S.exprInLp e p :=
  fun p => (checkInLpExpr_levels S e p).2

theorem isSymZero_sound (S : ProbSemantics) (e : Expr) :
    e.isSymZero = true → S.exprSymZero e := by
  induction e with
  | draw id d =>
    intro h
    have hwf : d.wellFormed = true := by
      cases d <;> simp [Expr.isSymZero, Dist.isSymZero, Dist.wellFormed] at h ⊢
      · exact h.1
      · exact ⟨h.1.1.1, h.1.1.2⟩
      · exact h
      · exact h.1
    exact S.draw_symZero id d hwf (Dist.lawSymZero d h)
  | const c =>
    intro h
    simp only [Expr.isSymZero, beq_iff_eq, decide_eq_true_eq] at h
    subst h; exact S.symZero_const_zero
  | scale c e ih => intro h; exact S.symZero_scale c e (ih h)
  | sqrtScale c e ih =>
    intro h; simp only [Expr.isSymZero, Bool.and_eq_true, decide_eq_true_eq] at h
    exact S.symZero_sqrtScale c e h.1 (ih h.2)
  | add e1 e2 ih1 ih2 =>
    intro h; simp only [Expr.isSymZero, Bool.and_eq_true] at h
    exact S.symZero_add e1 e2 (S.indep_of_disjoint e1 e2 h.1.1) (ih1 h.1.2) (ih2 h.2)
  | sin e ih => intro h; exact S.symZero_sin e (ih h)
  | tanh e ih => intro h; exact S.symZero_tanh e (ih h)
  | mul _ _ _ _ => intro h; simp [Expr.isSymZero] at h
  | logistic _ _ => intro h; simp [Expr.isSymZero] at h
  | clip _ _ _ _ => intro h; simp [Expr.isSymZero] at h
  | exp _ _ => intro h; simp [Expr.isSymZero] at h
  | abs _ _ => intro h; simp [Expr.isSymZero] at h
  | ncdf _ _ => intro h; simp [Expr.isSymZero] at h
  | ind _ _ _ => intro h; simp [Expr.isSymZero] at h
  | center _ _ => intro h; simp [Expr.isSymZero] at h

theorem mean_sound (S : ProbSemantics) (e : Expr) :
    ∀ m, e.mean = some m → S.exprHasMean e m := by
  induction e with
  | draw id d => intro m h; exact S.hasMean_draw id d h
  | const c =>
    intro m h
    have hc : c = m := Option.some.inj h
    subst hc; exact S.hasMean_const c
  | add e1 e2 ih1 ih2 =>
    intro m h
    simp only [Expr.mean] at h
    cases h1 : e1.mean with
    | none => simp [h1] at h
    | some a =>
      cases h2 : e2.mean with
      | none => simp [h1, h2] at h
      | some b =>
        simp only [h1, h2, Option.some.injEq] at h
        subst h
        exact S.hasMean_add e1 e2 a b (ih1 a h1) (ih2 b h2)
  | scale c e ih =>
    intro m h
    simp only [Expr.mean] at h
    cases h1 : e.mean with
    | none => simp [h1] at h
    | some a =>
      simp only [h1, Option.map_some, Option.some.injEq] at h
      subst h
      exact S.hasMean_scale c e a (ih a h1)
  | sqrtScale c e ih =>
    intro m h
    simp only [Expr.mean] at h
    split at h
    · rename_i hb
      have hm : 0 = m := Option.some.inj h
      subst hm
      exact S.hasMean_sqrtScale c e (ih 0 (beq_iff_eq.mp hb))
    · cases h
  | mul e1 e2 ih1 ih2 =>
    intro m h
    simp only [Expr.mean] at h
    split at h
    · rename_i heq
      simp only [beq_iff_eq] at heq
      subst heq
      cases e1 with
      | draw id d =>
        have hwf : d.wellFormed = true := by
          cases d <;> simp [Dist.secondMoment, Dist.wellFormed] at h ⊢
          · exact h.1
          · linarith
          · exact h.1
          · exact h.1
          · exact h.1
          all_goals exact h.1
        exact S.draw_hasSecondMean id d m hwf (Dist.lawHasSecondMean d h)
      | _ => simp at h
    · split at h
      · rename_i _ hdisj
        cases h1 : e1.mean with
        | none => simp [h1] at h
        | some a =>
          cases h2 : e2.mean with
          | none => simp [h1, h2] at h
          | some b =>
            simp only [h1, h2, Option.some.injEq] at h
            subst h
            exact S.hasMean_mul_indep e1 e2 a b (S.indep_of_disjoint e1 e2 hdisj)
              (ih1 a h1) (ih2 b h2)
      · cases h
  | logistic _ _ => intro m h; simp [Expr.mean] at h
  | clip _ _ _ _ => intro m h; simp [Expr.mean] at h
  | tanh e _ =>
    intro m h
    simp only [Expr.mean] at h
    split at h
    · rename_i hc
      have hm : 0 = m := Option.some.inj h
      subst hm
      simp only [Bool.and_eq_true] at hc
      exact S.hasMean_tanh_symZero e (isSymZero_sound S e hc.2)
    · cases h
  | exp _ _ => intro m h; simp [Expr.mean] at h
  | abs _ _ => intro m h; simp [Expr.mean] at h
  | ncdf _ _ => intro m h; simp [Expr.mean] at h
  | sin e _ =>
    intro m h
    simp only [Expr.mean] at h
    split at h
    · rename_i hc
      have hm : 0 = m := Option.some.inj h
      subst hm
      simp only [Bool.and_eq_true] at hc
      exact S.hasMean_sin_symZero e (isSymZero_sound S e hc.2)
    · cases h
  | ind _ _ _ => intro m h; simp [Expr.mean] at h
  | center e _ =>
    intro m h
    simp only [Expr.mean] at h
    split at h
    · rename_i hlp
      have hm : 0 = m := Option.some.inj h
      subst hm
      simp only [beq_iff_eq] at hlp
      exact S.hasMean_center e (checkInLpExpr_sound S e 1 hlp)
    · cases h

theorem isZeroMean_sound (S : ProbSemantics) (e : Expr) :
    e.isZeroMean = true → S.exprHasMean e 0 := by
  intro h
  exact mean_sound S e 0 (beq_iff_eq.mp h)

theorem diffMean_sound (S : ProbSemantics) (y1 y0 : Expr) (val : Rat) :
    Expr.diffMean y1 y0 = some val → S.exprHasMean (.add y1 (.scale (-1) y0)) val := by
  intro h
  unfold Expr.diffMean at h
  split at h
  · rename_i hc
    simp only [Bool.and_eq_true, beq_iff_eq] at hc
    obtain ⟨heq, hlp⟩ := hc
    have hv : 0 = val := Option.some.inj h
    subst hv
    rw [heq]
    exact S.hasMean_sub_self y0 (checkInLpExpr_sound S y0 1 hlp)
  · have fallback : ∀ e1 : Expr,
        (match e1.mean, y0.mean with | some m1, some m0 => some (m1 - m0) | _, _ => none) = some val →
        S.exprHasMean (.add e1 (.scale (-1) y0)) val := by
      intro e1 hf
      cases hm1 : e1.mean with
      | none => simp [hm1] at hf
      | some m1 =>
        cases hm0 : y0.mean with
        | none => simp [hm1, hm0] at hf
        | some m0 =>
          simp only [hm1, hm0, Option.some.injEq] at hf
          subst hf
          have hsub := S.hasMean_add e1 (.scale (-1) y0) m1 (-1 * m0)
            (mean_sound S e1 m1 hm1) (S.hasMean_scale (-1) y0 m0 (mean_sound S y0 m0 hm0))
          have heq : m1 + -1 * m0 = m1 - m0 := by ring
          rwa [heq] at hsub
    cases y1 with
    | add a b =>
      simp only at h
      split at h
      · rename_i hc
        simp only [Bool.and_eq_true, beq_iff_eq] at hc
        obtain ⟨heq, hlp⟩ := hc
        rw [heq]
        exact S.hasMean_sub_add_left y0 b val (checkInLpExpr_sound S y0 1 hlp) (mean_sound S b val h)
      · split at h
        · rename_i hc
          simp only [Bool.and_eq_true, beq_iff_eq] at hc
          obtain ⟨heq, hlp⟩ := hc
          rw [heq]
          exact S.hasMean_sub_add_right a y0 val (checkInLpExpr_sound S y0 1 hlp) (mean_sound S a val h)
        · exact fallback (.add a b) h
    | draw _ _ => exact fallback _ h
    | const _ => exact fallback _ h
    | scale _ _ => exact fallback _ h
    | mul _ _ => exact fallback _ h
    | logistic _ => exact fallback _ h
    | clip _ _ _ => exact fallback _ h
    | tanh _ => exact fallback _ h
    | exp _ => exact fallback _ h
    | sqrtScale _ _ => exact fallback _ h
    | abs _ => exact fallback _ h
    | ncdf _ => exact fallback _ h
    | sin _ => exact fallback _ h
    | ind _ _ => exact fallback _ h
    | center _ => exact fallback _ h

theorem diffMean_inLp (S : ProbSemantics) (y1 y0 : Expr) (val : Rat) :
    Expr.diffMean y1 y0 = some val → S.exprInLp y1 1 ∧ S.exprInLp y0 1 := by
  intro h
  unfold Expr.diffMean at h
  split at h
  · rename_i hc
    simp only [Bool.and_eq_true, beq_iff_eq] at hc
    obtain ⟨heq, hlp⟩ := hc
    have h0 := checkInLpExpr_sound S y0 1 hlp
    rw [heq]; exact ⟨h0, h0⟩
  · have fallback : ∀ e1 : Expr,
        (match e1.mean, y0.mean with | some m1, some m0 => some (m1 - m0) | _, _ => none) = some val →
        S.exprInLp e1 1 ∧ S.exprInLp y0 1 := by
      intro e1 hf
      cases hm1 : e1.mean with
      | none => simp [hm1] at hf
      | some m1 =>
        cases hm0 : y0.mean with
        | none => simp [hm1, hm0] at hf
        | some m0 =>
          exact ⟨S.hasMean_inLp e1 m1 (mean_sound S e1 m1 hm1),
            S.hasMean_inLp y0 m0 (mean_sound S y0 m0 hm0)⟩
    cases y1 with
    | add a b =>
      simp only at h
      split at h
      · rename_i hc
        simp only [Bool.and_eq_true, beq_iff_eq] at hc
        obtain ⟨heq, hlp⟩ := hc
        have h0 := checkInLpExpr_sound S y0 1 hlp
        have hb := S.hasMean_inLp b val (mean_sound S b val h)
        rw [heq]
        exact ⟨S.inLp_add y0 b 1 (le_refl 1) h0 hb, h0⟩
      · split at h
        · rename_i hc
          simp only [Bool.and_eq_true, beq_iff_eq] at hc
          obtain ⟨heq, hlp⟩ := hc
          have h0 := checkInLpExpr_sound S y0 1 hlp
          have ha := S.hasMean_inLp a val (mean_sound S a val h)
          rw [heq]
          exact ⟨S.inLp_add a y0 1 (le_refl 1) ha h0, h0⟩
        · exact fallback (.add a b) h
    | draw _ _ => exact fallback _ h
    | const _ => exact fallback _ h
    | scale _ _ => exact fallback _ h
    | mul _ _ => exact fallback _ h
    | logistic _ => exact fallback _ h
    | clip _ _ _ => exact fallback _ h
    | tanh _ => exact fallback _ h
    | exp _ => exact fallback _ h
    | sqrtScale _ _ => exact fallback _ h
    | abs _ => exact fallback _ h
    | ncdf _ => exact fallback _ h
    | sin _ => exact fallback _ h
    | ind _ _ => exact fallback _ h
    | center _ => exact fallback _ h

theorem isNonDegenerate_sound (S : ProbSemantics) (e : Expr) :
    e.isNonDegenerate = true → S.exprNonDegenerate e := by
  induction e with
  | draw id d => intro h; exact S.nonDegen_draw id d h
  | scale c e ih =>
    intro h; simp only [Expr.isNonDegenerate, Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at h
    exact S.nonDegen_scale c e h.1 (ih h.2)
  | sqrtScale c e ih =>
    intro h; simp only [Expr.isNonDegenerate, Bool.and_eq_true, decide_eq_true_eq] at h
    exact S.nonDegen_sqrtScale c e h.1 (ih h.2)
  | add e1 e2 ih1 ih2 =>
    intro h
    simp only [Expr.isNonDegenerate, Bool.and_eq_true, Bool.or_eq_true] at h
    obtain ⟨hd, h1 | h2⟩ := h
    · exact S.nonDegen_add_left e1 e2 (S.indep_of_disjoint e1 e2 hd) (ih1 h1)
    · exact S.nonDegen_add_right e1 e2 (S.indep_of_disjoint e1 e2 hd) (ih2 h2)
  | const _ => intro h; simp [Expr.isNonDegenerate] at h
  | mul _ _ _ _ => intro h; simp [Expr.isNonDegenerate] at h
  | logistic e ih => intro h; exact S.nonDegen_logistic e (ih h)  -- t2reg
  | clip _ _ _ _ => intro h; simp [Expr.isNonDegenerate] at h
  | tanh e ih => intro h; exact S.nonDegen_tanh e (ih h)  -- t2reg
  | exp e ih => intro h; exact S.nonDegen_exp e (ih h)  -- t2reg
  | abs _ _ => intro h; simp [Expr.isNonDegenerate] at h
  | ncdf e ih => intro h; exact S.nonDegen_ncdf e (ih h)  -- t2reg
  | sin _ _ => intro h; simp [Expr.isNonDegenerate] at h
  | ind e c _ => intro h; exact S.nonDegen_ind e c (hasFullSupport_sound S e h)
  | center e ih => intro h; exact S.nonDegen_center e (ih h)

private theorem exogPair_sound (S : ProbSemantics) (x : Expr) (hx : S.exprInLp x 2) (t : Expr)
    (h : exogPair x.drawIds (.const 1) t = true) : S.exprUncorr x t := by
  simp only [exogPair, Expr.isZeroMean, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨hz, he⟩, _⟩, hd⟩ := h
  have h0 : (Expr.const 1).drawIds = [] := rfl
  simp only [h0, List.append_nil] at hd
  exact S.uncorr_indep x t hx (checkInLpExpr_sound S t 2 he) (mean_sound S t 0 hz) hd

private theorem exogTerm_sound (S : ProbSemantics) (x : Expr) (hx : S.exprInLp x 2) (t : Expr)
    (h : exogTerm x.drawIds t = true) : S.exprUncorr x t := by
  cases t with
  | mul h' eps =>
    simp only [exogTerm, Bool.or_eq_true] at h
    rcases h with h | h
    · simp only [exogPair, Expr.isZeroMean, Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨⟨⟨hz, he⟩, hh⟩, hd⟩ := h
      exact S.uncorr_mul_left x h' eps hx (checkInLpExpr_sound S h' 2 hh)
        (checkInLpExpr_sound S eps 2 he) (mean_sound S eps 0 hz) hd
    · simp only [exogPair, Expr.isZeroMean, Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨⟨⟨hz, hh⟩, he⟩, hd⟩ := h
      exact S.uncorr_mul_right x eps h' hx (checkInLpExpr_sound S eps 2 he)
        (checkInLpExpr_sound S h' 2 hh) (mean_sound S h' 0 hz) hd
  | _ => exact exogPair_sound S x hx _ h

/-- Soundness of the mean-independence rules (`meanGiven`). -/
theorem meanGiven_sound (S : ProbSemantics) (cs : List Expr) :
    ∀ e m, meanGiven cs e = some m → S.exprMeanIndep e cs m := by
  have base : ∀ e m, meanIndepBase cs e = some m → S.exprMeanIndep e cs m := by
    intro e m h; unfold meanIndepBase at h; split at h
    · exact S.meanIndep_of_indep e cs m ‹_› (mean_sound S e m h)
    · cases h
  have mulz : ∀ h u, mulMeanZero cs h u = true → S.exprMeanIndep (.mul h u) cs 0 := by
    intro h u hz
    simp only [mulMeanZero, Bool.and_eq_true, beq_iff_eq] at hz
    obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := hz
    exact S.meanIndep_mul h u cs h1 h2 (mean_sound S u 0 h3) (checkInLpExpr_sound S h 1 h4)
      (checkInLpExpr_sound S u 1 h5)
  intro e
  induction e with
  | add e1 e2 ih1 ih2 =>
    intro m h; simp only [meanGiven] at h
    split at h
    · exact S.meanIndep_of_indep _ cs m ‹_› (mean_sound S _ m h)
    · split at h
      · rename_i a b h1 h2
        cases h
        exact S.meanIndep_add e1 e2 cs a b (ih1 a h1) (ih2 b h2)
      · cases h
  | scale c e1 ih =>
    intro m h; simp only [meanGiven] at h
    split at h
    · exact S.meanIndep_of_indep _ cs m ‹_› (mean_sound S _ m h)
    · split at h
      · rename_i a h1
        cases h
        exact S.meanIndep_scale c e1 cs a (ih a h1)
      · cases h
  | mul h u _ _ =>
    intro m hm; simp only [meanGiven] at hm
    split at hm
    · exact S.meanIndep_of_indep _ cs m ‹_› (mean_sound S _ m hm)
    · split at hm
      · rename_i hz
        cases hm
        simp only [Bool.or_eq_true] at hz
        rcases hz with hz | hz
        · exact mulz h u hz
        · exact S.meanIndep_mul_comm u h cs 0 (mulz u h hz)
      · cases hm
  | draw id d => intro m h; exact base _ m h
  | const c => intro m h; exact base _ m h
  | logistic e _ => intro m h; exact base _ m h
  | clip e a b _ => intro m h; exact base _ m h
  | tanh e _ => intro m h; exact base _ m h
  | exp e _ => intro m h; exact base _ m h
  | sqrtScale c e _ => intro m h; exact base _ m h
  | abs e _ => intro m h; exact base _ m h
  | ncdf e _ => intro m h; exact base _ m h
  | sin e _ => intro m h; exact base _ m h
  | ind e c _ => intro m h; exact base _ m h
  | center e _ => intro m h; exact base _ m h

theorem subGProxy_sound (S : ProbSemantics) :
    ∀ e c, e.subGProxy = some c → S.exprSubGaussian e c := by
  have hoeff : ∀ e c, e.hoeffding = some c → S.exprSubGaussian e c := by
    intro e c h
    unfold Expr.hoeffding at h
    split at h
    · rename_i hwf
      have hsup := exprSupport_sound S e hwf
      split at h
      · rename_i a b hs
        rw [hs] at hsup
        cases h
        exact S.subG_bounded e a b hsup
      · cases h
    · cases h
  intro e
  induction e with
  | const c => intro c' h; simp only [Expr.subGProxy, Option.some.injEq] at h; subst h; exact S.subG_const c
  | draw id d =>
    intro c h
    simp only [Expr.subGProxy] at h
    split at h
    · split at h
      · cases h; exact S.subG_normal id _ _ ‹_›
      · exact hoeff _ c h
    · exact hoeff _ c h
  | scale k e1 ih =>
    intro c h
    simp only [Expr.subGProxy] at h
    cases h1 : e1.subGProxy with
    | none => simp only [h1] at h; exact hoeff _ c h
    | some c1 =>
      simp only [h1, Option.some.injEq] at h; subst h
      exact S.subG_scale k e1 c1 (ih c1 h1)
  | add e1 e2 ih1 ih2 =>
    intro c h
    simp only [Expr.subGProxy] at h
    split at h
    · rename_i hd
      cases h1 : e1.subGProxy with
      | none => simp only [h1] at h; exact hoeff _ c h
      | some c1 =>
        cases h2 : e2.subGProxy with
        | none => simp only [h1, h2] at h; exact hoeff _ c h
        | some c2 =>
          simp only [h1, h2, Option.some.injEq] at h; subst h
          exact S.subG_add e1 e2 c1 c2 (S.indep_of_disjoint e1 e2 hd) (ih1 c1 h1) (ih2 c2 h2)
    · exact hoeff _ c h
  | mul e1 e2 _ _ => intro c h; simp only [Expr.subGProxy] at h; exact hoeff _ c h
  | logistic e _ => intro c h; simp only [Expr.subGProxy] at h; exact hoeff _ c h
  | clip e a b _ => intro c h; simp only [Expr.subGProxy] at h; exact hoeff _ c h
  | tanh e _ => intro c h; simp only [Expr.subGProxy] at h; exact hoeff _ c h
  | exp e _ => intro c h; simp only [Expr.subGProxy] at h; exact hoeff _ c h
  | sqrtScale k e _ => intro c h; simp only [Expr.subGProxy] at h; exact hoeff _ c h
  | abs e _ => intro c h; simp only [Expr.subGProxy] at h; exact hoeff _ c h
  | ncdf e _ => intro c h; simp only [Expr.subGProxy] at h; exact hoeff _ c h
  | sin e _ => intro c h; simp only [Expr.subGProxy] at h; exact hoeff _ c h
  | ind e k _ => intro c h; simp only [Expr.subGProxy] at h; exact hoeff _ c h
  | center e _ => intro c h; simp only [Expr.subGProxy] at h; exact hoeff _ c h

theorem subGRefuted_sound (S : ProbSemantics) (e : Expr) (c : Rat) (h : subGRefuted e c = true) :
    ¬ S.exprSubGaussian e c := by
  simp only [subGRefuted, Bool.or_eq_true, List.any_eq_true, List.mem_range, beq_iff_eq] at h
  rcases h with ⟨k, -, hk⟩ | h
  · exact S.not_subG_of_not_inLp e c _ (one_le_pow₀ (by norm_num))
      (checkInLpExpr_refute_sound S e _ hk)
  · split at h
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      exact S.not_subG_normal _ _ _ c h.1 h.2
    · cases h

theorem isAtomless_sound (S : ProbSemantics) : ∀ e, e.isAtomless = true → S.exprNoAtoms e := by
  intro e
  induction e with
  | draw id d => intro h; exact S.noAtoms_draw id d h
  | scale c e ih =>
    intro h; simp only [Expr.isAtomless, Bool.and_eq_true, decide_eq_true_eq] at h
    exact S.noAtoms_scale c e h.1 (ih h.2)
  | sqrtScale c e ih =>
    intro h; simp only [Expr.isAtomless, Bool.and_eq_true, decide_eq_true_eq] at h
    exact S.noAtoms_sqrtScale c e h.1 (ih h.2)
  | add e1 e2 ih1 ih2 =>
    intro h; simp only [Expr.isAtomless, Bool.and_eq_true, Bool.or_eq_true] at h
    rcases h.2 with h1 | h2
    · exact S.noAtoms_add_left e1 e2 (S.indep_of_disjoint e1 e2 h.1) (ih1 h1)
    · exact S.noAtoms_add_right e1 e2 (S.indep_of_disjoint e1 e2 h.1) (ih2 h2)
  | mul e1 e2 ih1 ih2 =>
    intro h; simp only [Expr.isAtomless, Bool.and_eq_true] at h
    exact S.noAtoms_mul e1 e2 (S.indep_of_disjoint e1 e2 h.1.1) (ih1 h.1.2) (ih2 h.2)
  | logistic e ih => intro h; exact S.noAtoms_logistic e (ih (by simpa [Expr.isAtomless] using h))
  | tanh e ih => intro h; exact S.noAtoms_tanh e (ih (by simpa [Expr.isAtomless] using h))
  | exp e ih => intro h; exact S.noAtoms_exp e (ih (by simpa [Expr.isAtomless] using h))
  | abs e ih => intro h; exact S.noAtoms_abs e (ih (by simpa [Expr.isAtomless] using h))
  | ncdf e ih => intro h; exact S.noAtoms_ncdf e (ih (by simpa [Expr.isAtomless] using h))
  | center e ih => intro h; exact S.noAtoms_center e (ih (by simpa [Expr.isAtomless] using h))
  | const c => intro h; simp [Expr.isAtomless] at h
  | clip e a b _ => intro h; simp [Expr.isAtomless] at h
  | sin e _ => intro h; simp [Expr.isAtomless] at h
  | ind e c _ => intro h; simp [Expr.isAtomless] at h

/-- The refutation rules of `condIndep` (a shared non-degenerate expression independent of `C`, or a
covariance witness) prove conditional dependence. -/
theorem condIndepRefuted_sound (S : ProbSemantics) (as bs cs : List Expr)
    (hr : (condIndepRefute as bs cs || covRefute as bs cs) = true) : ¬ S.exprCondIndep as bs cs := by
  simp only [Bool.or_eq_true] at hr
  rcases hr with hr | hr
  · simp only [condIndepRefute, List.any_eq_true, Bool.and_eq_true] at hr
    obtain ⟨a, ha, ⟨hb, hi⟩, hnd⟩ := hr
    exact S.not_condIndep_shared as bs cs a ha (by simpa using hb) hi (isNonDegenerate_sound S a hnd)
  · simp only [covRefute, List.any_eq_true] at hr
    obtain ⟨a, ha, b, hb, hab⟩ := hr
    exact S.not_condIndep_cov as bs cs a b ha hb hab

theorem exogenous_sound (S : ProbSemantics) (x u : Expr) (hx : S.exprInLp x 2) :
    exogenous x u = true → S.exprUncorr x u := by
  induction u with
  | add u1 u2 ih1 ih2 =>
    intro h
    simp only [exogenous, Expr.summands, List.all_append, Bool.and_eq_true] at h
    exact S.uncorr_add x u1 u2 (ih1 h.1) (ih2 h.2)
  | _ =>
    intro h
    exact exogTerm_sound S x hx _ (by simpa [exogenous, Expr.summands] using h)

private theorem covTermViaDraw_sound (S : ProbSemantics) (up : Bool) (x t : Expr)
    (ht : S.exprInLp t 2) (h : covTermViaDraw up x t = true) : S.exprCovSign up x t := by
  unfold covTermViaDraw at h
  split at h
  · simp at h
  · rename_i id d _ _
    simp only [Bool.and_eq_true, List.any_eq_true (l := [true, false])] at h
    obtain ⟨hd, p, _, ⟨htb, hany⟩, hall⟩ := h
    have key : ∀ x : Expr,
        (x.summands.all fun s => checkInLpExpr s 2 == .certified &&
          (s.monoIn (.draw id d) (p == up) || listsDisjoint t.drawIds s.drawIds)) = true →
        (x.summands.any (·.monoIn (.draw id d) (p == up)) = true → S.exprCovSign up t x) ∧
        (S.exprCovSign up t x ∨ S.exprUncorr t x) := by
      intro x
      have leaf : ∀ s : Expr, (checkInLpExpr s 2 == .certified &&
          (s.monoIn (.draw id d) (p == up) || listsDisjoint t.drawIds s.drawIds)) = true →
          (s.monoIn (.draw id d) (p == up) = true → S.exprCovSign up t s) ∧
          (S.exprCovSign up t s ∨ S.exprUncorr t s) := by
        intro s hs
        simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq (b := Verdict.certified)] at hs
        have hs2 := checkInLpExpr_sound S s 2 hs.1
        have hm : s.monoIn (.draw id d) (p == up) = true → S.exprCovSign up t s := by
          intro hm
          have := S.covSign_of_monoIn _ t s p (p == up) (S.nonDegen_draw id d hd) ht hs2 htb hm
          have e : (p == (p == up)) = up := by cases p <;> cases up <;> rfl
          rwa [e] at this
        exact ⟨hm, hs.2.imp hm (S.uncorr_of_disjoint t s ht hs2)⟩
      induction x with
      | add x1 x2 ih1 ih2 =>
        intro h
        simp only [Expr.summands, List.all_append, Bool.and_eq_true] at h
        have h1 := ih1 h.1
        have h2 := ih2 h.2
        have hsum : S.exprCovSign up t x1 ∨ S.exprCovSign up t x2 →
            S.exprCovSign up t (.add x1 x2) := S.covSign_add up t x1 x2 h1.2 h2.2
        refine ⟨fun ha => ?_, ?_⟩
        · simp only [Expr.summands, List.any_append, Bool.or_eq_true] at ha
          exact hsum (ha.imp h1.1 h2.1)
        · rcases h1.2 with c1 | u1
          · exact Or.inl (hsum (Or.inl c1))
          · rcases h2.2 with c2 | u2
            · exact Or.inl (hsum (Or.inr c2))
            · exact Or.inr (S.uncorr_add t x1 x2 u1 u2)
      | _ =>
        intro h
        simp only [Expr.summands, List.all_cons, List.all_nil, Bool.and_true] at h
        simpa only [Expr.summands, List.any_cons, List.any_nil, Bool.or_false] using leaf _ h
    exact S.covSign_comm up t x ((key x hall).1 hany)

theorem covSignError_sound (S : ProbSemantics) (up : Bool) (x u : Expr) (hx : S.exprInLp x 2)
    (hnd : S.exprNonDegenerate x) (h : covSignError up x u = true) : S.exprCovSign up x u := by
  have leaf : ∀ t, covTerm up x t = true → S.exprCovSign up x t := by
    intro t ht
    simp only [covTerm, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at ht
    have ht2 := checkInLpExpr_sound S t 2 ht.1
    rcases ht.2 with hm | hd
    · have hxx : x.monoIn x true = true := by cases x <;> simp [Expr.monoIn]
      have := S.covSign_of_monoIn x x t true up hnd hx ht2 hxx hm
      simpa using this
    · exact covTermViaDraw_sound S up x t ht2 hd
  simp only [covSignError, Bool.and_eq_true, Bool.not_eq_true'] at h
  obtain ⟨hex, hall⟩ := h
  induction u with
  | add u1 u2 ih1 ih2 =>
    simp only [Expr.summands, List.all_append, Bool.and_eq_true] at hall
    have side : ∀ u, (exogenous x u = false → S.exprCovSign up x u) →
        S.exprCovSign up x u ∨ S.exprUncorr x u := by
      intro u hu
      cases he : exogenous x u with
      | false => exact Or.inl (hu he)
      | true => exact Or.inr (exogenous_sound S x u hx he)
    have c1 := fun he => ih1 he hall.1
    have c2 := fun he => ih2 he hall.2
    refine S.covSign_add up x u1 u2 (side u1 c1) (side u2 c2) ?_
    simp only [exogenous, Expr.summands, List.all_append, Bool.and_eq_false_iff] at hex
    exact hex.imp c1 c2
  | _ =>
    simp only [Expr.summands, List.all_cons, List.all_nil, Bool.and_true, Bool.or_eq_true] at hall
    simp only [exogenous, Expr.summands, List.all_cons, List.all_nil, Bool.and_true] at hex
    exact leaf _ (hall.resolve_left (by simp [hex]))

/-- A refuted slope: `Cov(x, u)` has a sign and `v` is `b1` or on the other side of it. -/
theorem refutesOlsSlope_sound (S : ProbSemantics) (x u : Expr) (b1 v : Rat)
    (h : refutesOlsSlope x u b1 v = true) : S.exprNonDegenerate x ∧
      ∃ up : Bool, S.exprCovSign up x u ∧ if up then v ≤ b1 else b1 ≤ v := by
  simp only [refutesOlsSlope, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq,
    decide_eq_true_eq] at h
  obtain ⟨⟨hx, hnd⟩, h⟩ := h
  have hx2 := checkInLpExpr_sound S x 2 hx
  have hnd' := isNonDegenerate_sound S x hnd
  refine ⟨hnd', ?_⟩
  rcases h with ⟨hv, h⟩ | ⟨hv, h⟩
  · exact ⟨true, covSignError_sound S true x u hx2 hnd' h, by simpa using hv⟩
  · exact ⟨false, covSignError_sound S false x u hx2 hnd' h, by simpa using hv⟩

theorem exchDiff_sound (S : ProbSemantics) (e1 e2 : Expr) (h : Expr.isExchDiff e1 e2 = true) :
    S.exprSymmetric (.add e1 e2) 0 := by
  unfold Expr.isExchDiff at h
  split at h
  · rename_i a d c b d'
    simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq, beq_iff_eq] at h
    obtain ⟨⟨hc, hab⟩, hd⟩ := h
    subst hc; subst hd
    exact S.symmetric_exchDiff a b d hab
  · rename_i c b d' a d
    simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq, beq_iff_eq] at h
    obtain ⟨⟨hc, hab⟩, hd⟩ := h
    subst hc; subst hd
    exact S.symmetric_exchDiff' a b d hab
  · cases h

/-- Soundness of the symmetry-centre derivation (`Expr.symCenter`). -/
theorem symCenter_sound (S : ProbSemantics) (e : Expr) :
    ∀ c, e.symCenter = some c → S.exprSymmetric e c := by
  induction e with
  | draw id d => intro c h; exact S.draw_symmetric id d c h
  | const c' =>
    intro c h
    simp only [Expr.symCenter, Option.some.injEq] at h
    subst h; exact S.symmetric_const c'
  | scale k e ih =>
    intro c h
    simp only [Expr.symCenter, Option.map_eq_some_iff] at h
    obtain ⟨c0, hc0, rfl⟩ := h
    exact S.symmetric_scale k e c0 (ih c0 hc0)
  | sqrtScale k e ih =>
    intro c h
    simp only [Expr.symCenter] at h
    split at h
    · rename_i hb
      have h0 := Option.some.inj h
      subst h0
      exact S.symmetric_sqrtScale k e (ih 0 (beq_iff_eq.1 hb))
    · cases h
  | add e1 e2 ih1 ih2 =>
    intro c h
    simp only [Expr.symCenter] at h
    split at h
    · rename_i hx
      have h0 := Option.some.inj h
      subst h0
      exact exchDiff_sound S e1 e2 hx
    · split at h
      · rename_i hd
        split at h
        · rename_i a b h1 h2
          have h0 := Option.some.inj h
          subst h0
          exact S.symmetric_add e1 e2 a b (S.indep_of_disjoint e1 e2 hd) (ih1 a h1) (ih2 b h2)
        · cases h
      · cases h
  | sin e ih =>
    intro c h
    simp only [Expr.symCenter] at h
    split at h
    · rename_i hb
      have h0 := Option.some.inj h
      subst h0
      exact S.symmetric_sin e (ih 0 (beq_iff_eq.1 hb))
    · cases h
  | tanh e ih =>
    intro c h
    simp only [Expr.symCenter] at h
    split at h
    · rename_i hb
      have h0 := Option.some.inj h
      subst h0
      exact S.symmetric_tanh e (ih 0 (beq_iff_eq.1 hb))
    · cases h
  | logistic e ih =>
    intro c h
    simp only [Expr.symCenter] at h
    split at h
    · rename_i hb
      have h0 := Option.some.inj h
      subst h0
      exact S.symmetric_logistic e (ih 0 (beq_iff_eq.1 hb))
    · cases h
  | ncdf e ih =>
    intro c h
    simp only [Expr.symCenter] at h
    split at h
    · rename_i hb
      have h0 := Option.some.inj h
      subst h0
      exact S.symmetric_ncdf e (ih 0 (beq_iff_eq.1 hb))
    · cases h
  | clip e a b ih =>
    intro c h
    simp only [Expr.symCenter] at h
    split at h
    · rename_i hb
      have h0 := Option.some.inj h
      subst h0
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hb
      exact S.symmetric_clip e a b hb.1.2 hb.2 (ih 0 hb.1.1)
    · cases h
  | mul _ _ _ _ => intro c h; simp [Expr.symCenter] at h
  | exp _ _ => intro c h; simp [Expr.symCenter] at h
  | abs _ _ => intro c h; simp [Expr.symCenter] at h
  | ind _ _ _ => intro c h; simp [Expr.symCenter] at h
  | center _ _ => intro c h; simp [Expr.symCenter] at h
-- ---------------------------------------------------------------------------
-- Tier 1: soundness of the Gaussian / equal-law / equal-scale rules
-- ---------------------------------------------------------------------------

theorem isAffNormal_sound (S : ProbSemantics) (e : Expr) :
    e.isAffNormal = true → S.exprAffNormal e := by
  induction e with
  | draw id d =>
    cases d with
    | normal mu sigma =>
      intro h
      simp only [Expr.isAffNormal, decide_eq_true_eq] at h
      exact S.affNormal_draw id mu sigma h
    | truncNormal _ _ _ _ => intro h; simp [Expr.isAffNormal] at h
    | studentT _ => intro h; simp [Expr.isAffNormal] at h
    | uniform _ _ => intro h; simp [Expr.isAffNormal] at h
    | bernoulli _ => intro h; simp [Expr.isAffNormal] at h
    | gamma _ => intro h; simp [Expr.isAffNormal] at h
    | categorical _ => intro h; simp [Expr.isAffNormal] at h
  | const c => intro _; exact S.affNormal_const c
  | add e1 e2 ih1 ih2 =>
    intro h
    simp only [Expr.isAffNormal, Bool.and_eq_true] at h
    exact S.affNormal_add e1 e2 (ih1 h.1) (ih2 h.2)
  | scale c e ih => intro h; exact S.affNormal_scale c e (ih (by simpa [Expr.isAffNormal] using h))
  | sqrtScale c e ih =>
    intro h
    simp only [Expr.isAffNormal, Bool.and_eq_true, decide_eq_true_eq] at h
    exact S.affNormal_sqrtScale c e h.1 (ih h.2)
  | mul _ _ _ _ => intro h; simp [Expr.isAffNormal] at h
  | logistic _ _ => intro h; simp [Expr.isAffNormal] at h
  | clip _ _ _ _ => intro h; simp [Expr.isAffNormal] at h
  | tanh _ _ => intro h; simp [Expr.isAffNormal] at h
  | exp _ _ => intro h; simp [Expr.isAffNormal] at h
  | abs _ _ => intro h; simp [Expr.isAffNormal] at h
  | ncdf _ _ => intro h; simp [Expr.isAffNormal] at h
  | sin _ _ => intro h; simp [Expr.isAffNormal] at h
  | ind _ _ _ => intro h; simp [Expr.isAffNormal] at h
  | center _ _ => intro h; simp [Expr.isAffNormal] at h

theorem affVar_sound (S : ProbSemantics) (e : Expr) :
    ∀ v, e.affVar = some v → S.exprVar e v := by
  induction e with
  | draw id d =>
    intro v h
    cases d with
    | normal mu sigma =>
      by_cases hs : sigma > 0
      · simp only [Expr.affVar, hs, if_true, Option.some.injEq] at h
        subst h
        exact S.var_draw_normal id mu sigma hs
      · simp [Expr.affVar, hs] at h
    | truncNormal _ _ _ _ => simp [Expr.affVar] at h
    | studentT _ => simp [Expr.affVar] at h
    | uniform _ _ => simp [Expr.affVar] at h
    | bernoulli _ => simp [Expr.affVar] at h
    | gamma _ => simp [Expr.affVar] at h
    | categorical _ => simp [Expr.affVar] at h
  | const c =>
    intro v h
    simp only [Expr.affVar, Option.some.injEq] at h
    subst h; exact S.var_const c
  | add e1 e2 ih1 ih2 =>
    intro v h
    simp only [Expr.affVar] at h
    split at h
    · rename_i hd
      cases h1 : e1.affVar with
      | none => simp [h1] at h
      | some a =>
        cases h2 : e2.affVar with
        | none => simp [h1, h2] at h
        | some b =>
          simp only [h1, h2, Option.some.injEq] at h
          subst h
          exact S.var_add_indep e1 e2 a b (S.indep_of_disjoint e1 e2 hd) (ih1 a h1) (ih2 b h2)
    · cases h
  | scale c e ih =>
    intro v h
    simp only [Expr.affVar, Option.map_eq_some_iff] at h
    obtain ⟨a, ha, rfl⟩ := h
    exact S.var_scale c e a (ih a ha)
  | sqrtScale c e ih =>
    intro v h
    by_cases hc : c ≥ 0
    · simp only [Expr.affVar, hc, if_true, Option.map_eq_some_iff] at h
      obtain ⟨a, ha, rfl⟩ := h
      exact S.var_sqrtScale c e a hc (ih a ha)
    · simp [Expr.affVar, hc] at h
  | mul _ _ _ _ => intro v h; simp [Expr.affVar] at h
  | logistic _ _ => intro v h; simp [Expr.affVar] at h
  | clip _ _ _ _ => intro v h; simp [Expr.affVar] at h
  | tanh _ _ => intro v h; simp [Expr.affVar] at h
  | exp _ _ => intro v h; simp [Expr.affVar] at h
  | abs _ _ => intro v h; simp [Expr.affVar] at h
  | ncdf _ _ => intro v h; simp [Expr.affVar] at h
  | sin _ _ => intro v h; simp [Expr.affVar] at h
  | ind _ _ _ => intro v h; simp [Expr.affVar] at h
  | center _ _ => intro v h; simp [Expr.affVar] at h

theorem checkGaussianExpr_sound (S : ProbSemantics) (e : Expr) :
    checkGaussianExpr e = .certified → S.exprGaussian e := by
  intro h
  unfold checkGaussianExpr at h
  split at h
  · rename_i ha; exact S.gaussian_of_affNormal e (isAffNormal_sound S e ha)
  · split at h <;> cases h

theorem checkGaussianExpr_refute_sound (S : ProbSemantics) (e : Expr) :
    checkGaussianExpr e = .refuted → ¬ S.exprGaussian e := by
  intro h
  unfold checkGaussianExpr at h
  split at h
  · cases h
  · split at h
    · rename_i hc
      simp only [Bool.and_eq_true, beq_iff_eq] at hc
      exact S.not_gaussian_of_bounded e (checkBoundedExpr_sound S e hc.1)
        (isNonDegenerate_sound S e hc.2)
    · cases h

theorem checkJointGaussian_sound (S : ProbSemantics) (es : List Expr) :
    checkJointGaussian es = .certified → S.exprJointGaussian es := by
  intro h
  unfold checkJointGaussian at h
  split at h
  · rename_i ha
    refine S.jointGaussian_of_affNormal es fun e he => isAffNormal_sound S e ?_
    simp only [List.all_eq_true] at ha
    exact ha e he
  · split at h <;> cases h

theorem checkJointGaussian_refute_sound (S : ProbSemantics) (es : List Expr) :
    checkJointGaussian es = .refuted → ¬ S.exprJointGaussian es := by
  intro h
  unfold checkJointGaussian at h
  split at h
  · cases h
  · split at h
    · rename_i hany
      simp only [List.any_eq_true, beq_iff_eq] at hany
      obtain ⟨e, he, hr⟩ := hany
      exact S.not_jointGaussian_of_component es e he (checkGaussianExpr_refute_sound S e hr)
    · cases h

theorem equalLawRename_sound (S : ProbSemantics) (e1 e2 : Expr) :
    e1.equalLawRename e2 = true → S.exprEqLaw e1 e2 := by
  intro h
  simp only [Expr.equalLawRename] at h
  generalize renameFn (Expr.renamePairs e1 e2 []) = f at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨h1, h2⟩ := h
  subst h1
  refine S.eqLaw_rename f e1 ?_
  intro x hx y hy hxy
  simp only [injOnIds, List.all_eq_true] at h2
  simpa [hxy] using h2 x hx y hy

theorem meansDiffer_sound (e1 e2 : Expr) (h : meansDiffer e1 e2 = true) :
    ∃ a b, e1.mean = some a ∧ e2.mean = some b ∧ a ≠ b := by
  unfold meansDiffer at h
  cases h1 : e1.mean with
  | none => simp [h1] at h
  | some a =>
    cases h2 : e2.mean with
    | none => simp [h1, h2] at h
    | some b =>
      simp only [h1, h2, bne_iff_ne, ne_eq] at h
      exact ⟨a, b, rfl, rfl, h⟩

theorem varsDiffer_sound (e1 e2 : Expr) (h : varsDiffer e1 e2 = true) :
    ∃ a b, e1.affVar = some a ∧ e2.affVar = some b ∧ a ≠ b := by
  unfold varsDiffer at h
  cases h1 : e1.affVar with
  | none => simp [h1] at h
  | some a =>
    cases h2 : e2.affVar with
    | none => simp [h1, h2] at h
    | some b =>
      simp only [h1, h2, bne_iff_ne, ne_eq] at h
      exact ⟨a, b, rfl, rfl, h⟩

theorem checkEqualLaw_sound (S : ProbSemantics) (e1 e2 : Expr) :
    checkEqualLaw e1 e2 = .certified → S.exprEqLaw e1 e2 := by
  intro h
  unfold checkEqualLaw at h
  split at h
  · rename_i hr; exact equalLawRename_sound S e1 e2 hr
  · split at h
    · cases h
    · split at h <;> cases h

theorem checkEqualLaw_refute_sound (S : ProbSemantics) (e1 e2 : Expr) :
    checkEqualLaw e1 e2 = .refuted → ¬ S.exprEqLaw e1 e2 := by
  intro h
  unfold checkEqualLaw at h
  split at h
  · cases h
  · split at h
    · rename_i hm
      obtain ⟨a, b, h1, h2, hne⟩ := meansDiffer_sound e1 e2 hm
      exact S.not_eqLaw_of_hasMean e1 e2 a b (mean_sound S e1 a h1) (mean_sound S e2 b h2) hne
    · split at h
      · rename_i hv
        obtain ⟨a, b, h1, h2, hne⟩ := varsDiffer_sound e1 e2 hv
        exact S.not_eqLaw_of_var e1 e2 a b (affVar_sound S e1 a h1) (affVar_sound S e2 b h2) hne
      · cases h

theorem checkEqualScale_sound (S : ProbSemantics) (e1 e2 : Expr) :
    checkEqualScale e1 e2 = .certified → S.exprEqScale e1 e2 := by
  intro h
  unfold checkEqualScale at h
  cases h1 : e1.affVar with
  | none => simp [h1] at h
  | some a =>
    cases h2 : e2.affVar with
    | none => simp [h1, h2] at h
    | some b =>
      simp only [h1, h2] at h
      split at h
      · rename_i hab
        simp only [beq_iff_eq] at hab
        subst hab
        exact S.eqScale_of_var e1 e2 a (affVar_sound S e1 a h1) (affVar_sound S e2 a h2)
      · cases h

theorem checkEqualScale_refute_sound (S : ProbSemantics) (e1 e2 : Expr) :
    checkEqualScale e1 e2 = .refuted → ¬ S.exprEqScale e1 e2 := by
  intro h
  unfold checkEqualScale at h
  cases h1 : e1.affVar with
  | none => simp [h1] at h
  | some a =>
    cases h2 : e2.affVar with
    | none => simp [h1, h2] at h
    | some b =>
      simp only [h1, h2] at h
      split at h
      · cases h
      · rename_i hab
        simp only [beq_iff_eq] at hab
        exact S.not_eqScale_of_var e1 e2 a b (affVar_sound S e1 a h1) (affVar_sound S e2 b h2) hab

-- ---------------------------------------------------------------------------
-- Regression coefficients (OLS / median / Huber) of `linearVec`
-- ---------------------------------------------------------------------------

theorem exogenousX_sound (S : ProbSemantics) (x u : Expr) (hx : S.exprInLp x 2)
    (h : exogenousX x u = true) : S.exprUncorr x u := by
  simp only [exogenousX, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
  rcases h with h | ⟨hd, hu⟩
  · exact exogenous_sound S x u hx h
  · exact S.uncorr_of_disjoint x u hx (checkInLpExpr_sound S u 2 hu) hd

theorem olsIdent_spec (S : ProbSemantics) (n : Nat) (xs : List Expr) (b : List Rat) (u : Expr)
    (h : olsIdent n xs b u = true) :
    n ≥ 1 ∧ b.length = xs.length ∧ (∀ x ∈ xs, S.exprInLp x 2) ∧ S.exprInLp u 2 ∧
      S.exprsAffIndep xs ∧ (∀ x ∈ xs, S.exprUncorr x u) := by
  simp only [olsIdent, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨hn, hb⟩, _⟩, _⟩, hu⟩, hx⟩, hai⟩ := h
  have hx2 : ∀ x ∈ xs, S.exprInLp x 2 := fun x hx' => checkInLpExpr_sound S x 2 (hx x hx').1
  exact ⟨hn, hb, hx2, checkInLpExpr_sound S u 2 hu, S.affIndep_of_check xs hai,
    fun x hx' => exogenousX_sound S x u (hx2 x hx') (hx x hx').2⟩

theorem mestIdent_spec (S : ProbSemantics) (n : Nat) (xs : List Expr) (b : List Rat) (u : Expr)
    (h : mestIdent n xs b u = true) :
    n ≥ 1 ∧ b.length = xs.length ∧ (∀ x ∈ xs, S.exprInLp x 1) ∧
      (∀ x ∈ xs, listsDisjoint u.drawIds x.drawIds = true) ∧ S.exprsAffIndep xs := by
  simp only [mestIdent, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨hn, hb⟩, _⟩, _⟩, hx⟩, hai⟩ := h
  exact ⟨hn, hb, fun x hx' => checkInLpExpr_sound S x 1 (hx x hx').1, fun x hx' => (hx x hx').2,
    S.affIndep_of_check xs hai⟩

theorem mestCentre_spec (S : ProbSemantics) (u : Expr) (c : Rat) (h : mestCentre u = some c) :
    S.exprSymmetric u c ∧ S.exprLocalMass u c := by
  cases hs : u.symCenter with
  | none => simp [mestCentre, hs] at h
  | some c1 =>
    cases hm : u.massCenter with
    | none => simp [mestCentre, hs, hm] at h
    | some c2 =>
      simp only [mestCentre, hs, hm] at h
      split at h
      · rename_i he
        have h12 : c1 = c2 := beq_iff_eq.1 he
        subst h12
        have hc : c1 = c := Option.some.inj h
        subst hc
        exact ⟨symCenter_sound S u _ hs, S.localMass_of_massCenter u _ hm⟩
      · cases h

theorem anyNotInLp_spec (S : ProbSemantics) {es : List Expr} {p : Rat}
    (h : anyNotInLp es p = true) : ¬ ∀ e ∈ es, S.exprInLp e p := by
  simp only [anyNotInLp, List.any_eq_true, beq_iff_eq] at h
  obtain ⟨e, he, hr⟩ := h
  exact fun hall => checkInLpExpr_refute_sound S e p hr (hall e he)

theorem checkOlsCoef_sound (S : ProbSemantics) (n : Nat) (xs : List Expr) (b0 : Rat)
    (b : List Rat) (u : Expr) (j : Nat) (v : Rat) :
    checkOlsCoef n xs b0 b u j v = .certified →
      S.dgpNamedCoef (.linearVec n xs b0 b u) "ols_coef" j v := by
  intro h
  unfold checkOlsCoef at h
  split at h
  · cases h
  · rename_i hj
    split at h
    · rename_i hid
      obtain ⟨hn, hb, hx, hu, hai, hex⟩ := olsIdent_spec S n xs b u hid
      split at h
      · rename_i t ht
        split at h
        · rename_i hv
          have hv' : t = v := beq_iff_eq.1 hv
          subst hv'
          by_cases h0 : j = 0
          · subst h0
            simp only [olsTrue, beq_self_eq_true, if_true, Option.map_eq_some_iff] at ht
            obtain ⟨m, hm, rfl⟩ := ht
            exact (S.olsCoef_zero_iff n xs b0 b u m _ hn hb hx hu hai hex (mean_sound S u m hm)).2 rfl
          · have hj0 : (j == 0) = false := by simpa using h0
            simp only [olsTrue, hj0, Bool.false_eq_true, if_false, Option.some.injEq] at ht
            subst ht
            exact (S.olsCoef_pos_iff n xs b0 b u j _ hn hb hx hu hai hex (Nat.pos_of_ne_zero h0)
              (not_lt.1 hj)).2 rfl
        · cases h
      · cases h
    · split at h
      · cases h
      · split at h <;> cases h

theorem checkOlsCoef_refute_sound (S : ProbSemantics) (n : Nat) (xs : List Expr) (b0 : Rat)
    (b : List Rat) (u : Expr) (j : Nat) (v : Rat) :
    checkOlsCoef n xs b0 b u j v = .refuted →
      ¬ S.dgpNamedCoef (.linearVec n xs b0 b u) "ols_coef" j v := by
  intro h
  unfold checkOlsCoef at h
  split at h
  · rename_i hj
    exact S.not_namedCoef_linearVec_gt n xs b0 b u _ j v hj
  · rename_i hj
    split at h
    · rename_i hid
      obtain ⟨hn, hb, hx, hu, hai, hex⟩ := olsIdent_spec S n xs b u hid
      split at h
      · rename_i t ht
        split at h
        · cases h
        · rename_i hv
          intro hP
          apply hv
          by_cases h0 : j = 0
          · subst h0
            simp only [olsTrue, beq_self_eq_true, if_true, Option.map_eq_some_iff] at ht
            obtain ⟨m, hm, rfl⟩ := ht
            have := (S.olsCoef_zero_iff n xs b0 b u m v hn hb hx hu hai hex
              (mean_sound S u m hm)).1 hP
            exact beq_iff_eq.2 this.symm
          · have hj0 : (j == 0) = false := by simpa using h0
            simp only [olsTrue, hj0, Bool.false_eq_true, if_false, Option.some.injEq] at ht
            subst ht
            have := (S.olsCoef_pos_iff n xs b0 b u j v hn hb hx hu hai hex (Nat.pos_of_ne_zero h0)
              (not_lt.1 hj)).1 hP
            exact beq_iff_eq.2 this.symm
      · cases h
    · split at h
      · rename_i hs
        exact S.not_namedCoef_linearVec_singular n xs b0 b u _ j v hs
      · split at h
        · rename_i hlp
          exact fun hP => anyNotInLp_spec S hlp (S.inLp_of_olsCoef n xs b0 b u j v hP)
        · cases h

/-- The verdict logic of `checkMestCoef` for an arbitrary coefficient predicate `P`. -/
theorem checkMestCoef_sound_gen (S : ProbSemantics) (n : Nat) (xs : List Expr) (b0 : Rat)
    (b : List Rat) (u : Expr) (P : Nat → Rat → Prop)
    (hiff : n ≥ 1 → b.length = xs.length → (∀ x ∈ xs, S.exprInLp x 1) → S.exprsAffIndep xs →
      (∀ x ∈ xs, listsDisjoint u.drawIds x.drawIds = true) → ∀ c, S.exprSymmetric u c →
      S.exprLocalMass u c → ∀ j v, j ≤ xs.length → (P j v ↔ v = mestTrue b0 b c j))
    (j : Nat) (v : Rat) : checkMestCoef n xs b0 b u j v = .certified → P j v := by
  intro h
  unfold checkMestCoef at h
  split at h
  · cases h
  · rename_i hj
    split at h
    · rename_i hid
      split at h
      · rename_i c hc
        split at h
        · rename_i hv
          obtain ⟨hn, hb, hx, hd, hai⟩ := mestIdent_spec S n xs b u hid
          obtain ⟨hsym, hlm⟩ := mestCentre_spec S u c hc
          exact (hiff hn hb hx hai hd c hsym hlm j v (not_lt.1 hj)).2 (beq_iff_eq.1 hv).symm
        · cases h
      · cases h
    · split at h
      · cases h
      · split at h <;> cases h

theorem checkMestCoef_refute_gen (S : ProbSemantics) (n : Nat) (xs : List Expr) (b0 : Rat)
    (b : List Rat) (u : Expr) (P : Nat → Rat → Prop)
    (hgt : ∀ j v, xs.length < j → ¬ P j v)
    (hsing : regSingular xs = true → ∀ j v, ¬ P j v)
    (hlp : ∀ j v, P j v → ∀ x ∈ xs, S.exprInLp x 1)
    (hiff : n ≥ 1 → b.length = xs.length → (∀ x ∈ xs, S.exprInLp x 1) → S.exprsAffIndep xs →
      (∀ x ∈ xs, listsDisjoint u.drawIds x.drawIds = true) → ∀ c, S.exprSymmetric u c →
      S.exprLocalMass u c → ∀ j v, j ≤ xs.length → (P j v ↔ v = mestTrue b0 b c j))
    (j : Nat) (v : Rat) : checkMestCoef n xs b0 b u j v = .refuted → ¬ P j v := by
  intro h
  unfold checkMestCoef at h
  split at h
  · rename_i hj
    exact hgt j v hj
  · rename_i hj
    split at h
    · rename_i hid
      split at h
      · rename_i c hc
        split at h
        · cases h
        · rename_i hv
          obtain ⟨hn, hb, hx, hd, hai⟩ := mestIdent_spec S n xs b u hid
          obtain ⟨hsym, hlm⟩ := mestCentre_spec S u c hc
          intro hP
          apply hv
          exact beq_iff_eq.2 ((hiff hn hb hx hai hd c hsym hlm j v (not_lt.1 hj)).1 hP).symm
      · cases h
    · split at h
      · rename_i hs
        exact hsing hs j v
      · split at h
        · rename_i hn
          exact fun hP => anyNotInLp_spec S hn (hlp j v hP)
        · cases h

theorem checkMedianCoef_sound (S : ProbSemantics) (n : Nat) (xs : List Expr) (b0 : Rat)
    (b : List Rat) (u : Expr) (j : Nat) (v : Rat) :
    checkMestCoef n xs b0 b u j v = .certified →
      S.dgpNamedCoef (.linearVec n xs b0 b u) "median_coef" j v :=
  checkMestCoef_sound_gen S n xs b0 b u
    (fun j v => S.dgpNamedCoef (.linearVec n xs b0 b u) "median_coef" j v)
    (fun hn hb hx hai hd c hs hl j v hj => S.medianCoef_iff n xs b0 b u c j v hn hb hx hai hd hs hl hj)
    j v

theorem checkMedianCoef_refute_sound (S : ProbSemantics) (n : Nat) (xs : List Expr) (b0 : Rat)
    (b : List Rat) (u : Expr) (j : Nat) (v : Rat) :
    checkMestCoef n xs b0 b u j v = .refuted →
      ¬ S.dgpNamedCoef (.linearVec n xs b0 b u) "median_coef" j v :=
  checkMestCoef_refute_gen S n xs b0 b u
    (fun j v => S.dgpNamedCoef (.linearVec n xs b0 b u) "median_coef" j v)
    (fun j v h => S.not_namedCoef_linearVec_gt n xs b0 b u _ j v h)
    (fun h j v => S.not_namedCoef_linearVec_singular n xs b0 b u _ j v h)
    (fun j v => S.inLp_of_medianCoef n xs b0 b u j v)
    (fun hn hb hx hai hd c hs hl j v hj => S.medianCoef_iff n xs b0 b u c j v hn hb hx hai hd hs hl hj)
    j v

theorem checkHuberCoef_sound (S : ProbSemantics) (k : Rat) (hk : 0 < k) (n : Nat)
    (xs : List Expr) (b0 : Rat) (b : List Rat) (u : Expr) (j : Nat) (v : Rat) :
    checkMestCoef n xs b0 b u j v = .certified →
      S.dgpHuberCoef (.linearVec n xs b0 b u) k j v :=
  checkMestCoef_sound_gen S n xs b0 b u (fun j v => S.dgpHuberCoef (.linearVec n xs b0 b u) k j v)
    (fun hn hb hx hai hd c hs hl j v hj =>
      S.huberCoef_iff n xs b0 b u c k j v hn hb hk hx hai hd hs hl hj)
    j v

theorem checkHuberCoef_refute_sound (S : ProbSemantics) (k : Rat) (hk : 0 < k) (n : Nat)
    (xs : List Expr) (b0 : Rat) (b : List Rat) (u : Expr) (j : Nat) (v : Rat) :
    checkMestCoef n xs b0 b u j v = .refuted →
      ¬ S.dgpHuberCoef (.linearVec n xs b0 b u) k j v :=
  checkMestCoef_refute_gen S n xs b0 b u (fun j v => S.dgpHuberCoef (.linearVec n xs b0 b u) k j v)
    (fun j v h => S.not_huberCoef_linearVec_gt n xs b0 b u k j v h)
    (fun h j v => S.not_huberCoef_linearVec_singular n xs b0 b u k j v h)
    (fun j v => S.inLp_of_huberCoef n xs b0 b u k j v)
    (fun hn hb hx hai hd c hs hl j v hj =>
      S.huberCoef_iff n xs b0 b u c k j v hn hb hk hx hai hd hs hl hj)
    j v

-- ---------------------------------------------------------------------------
-- Main soundness theorems for `DGPType.check`
-- ---------------------------------------------------------------------------

/-- `valueVerdict` is right for an estimand `P` with at most one value, when the computed value
    is one. -/
theorem valueVerdict_holds {P : Rat → Prop} {t : Option Rat} (v : Rat)
    (huniq : ∀ a b, P a → P b → a = b) (h : ∀ a, t = some a → P a) :
    (valueVerdict t v).Holds (P v) := by
  cases t with
  | none => trivial
  | some a =>
    by_cases hav : a = v
    · subst hav
      simpa [valueVerdict, Verdict.Holds] using h a rfl
    · simpa [valueVerdict, hav, Verdict.Holds] using fun hv => hav (huniq a v (h a rfl) hv)

/-- Certified and refuted verdicts of `checkAtomic` are proved in one pass over its branches. -/
theorem checkAtomic_holds (S : ProbSemantics) (q : DGP) (c : Contract) :
    (checkAtomic q c).Holds (S.satisfies q c) := by
  cases c with
  | hasSupport lo hi =>
    simp only [checkAtomic, ProbSemantics.satisfies]
    cases q.primaryExpr with
    | none => no_claim
    | some e =>
      simp only
      split
      · no_claim
      · split
        · no_claim
        · rename_i hwf
          have hwf' : e.wellFormed = true := by
            cases he : e.wellFormed <;> simp [he] at hwf ⊢
          split
          · exact S.support_mono e e.support lo hi (exprSupport_sound S e hwf') ‹_›
          · split
            · split
              · rename_i hstrict
                simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hstrict
                exact S.not_support_logistic_of_fullSupport _ lo hi
                  (hasFullSupport_sound S _ hstrict.1) hstrict.2
              · no_claim
            · split
              · simp only [Expr.wellFormed] at hwf'
                exact S.not_support_draw _ _ lo hi hwf' ‹_›
              · no_claim
            · no_claim
  | inLp p =>
    simp only [checkAtomic, ProbSemantics.satisfies]
    cases q.primaryExpr with
    | none => no_claim
    | some e => exact Verdict.holds_of (checkInLpExpr_sound S e p) (checkInLpExpr_refute_sound S e p)
  | bounded =>
    simp only [checkAtomic, ProbSemantics.satisfies]
    cases q.primaryExpr with
    | none => no_claim
    | some e => exact Verdict.holds_of (checkBoundedExpr_sound S e) (checkBoundedExpr_refute_sound S e)
  | rowExchangeable =>
    simp only [checkAtomic, ProbSemantics.satisfies]
    cases q with
    | iid n e =>
      simp only; split
      · rename_i hc; simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
        exact S.iid_exchangeable n e hc.1 hc.2
      · no_claim
    | constantBroadcast G m d =>
      simp only; split
      · rename_i hc; simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
        exact S.constBroadcast_exchangeable G m d hc.1.1 hc.1.2 hc.2
      · no_claim
    | potentialOutcomes n eX eProp eY0 eY1 =>
      simp only; split
      · rename_i hc; simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
        exact S.potentialOutcomes_exchangeable n eX eProp eY0 eY1
          hc.1.1.1.1 hc.1.1.1.2 hc.1.1.2 hc.1.2 hc.2
      · no_claim
    | twoSample n1 n2 e1 e2 =>
      simp only; split
      · rename_i hc; simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
        obtain ⟨⟨⟨hn1, hn2⟩, rfl⟩, hwf⟩ := hc
        exact S.twoSample_exchangeable n1 n2 e1 hn1 hn2 hwf
      · split
        · rename_i hc; simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
          obtain ⟨⟨⟨⟨hn1, hn2⟩, hw1⟩, hw2⟩, hel⟩ := hc
          exact S.twoSample_exchangeable_of_eqLaw n1 n2 e1 e2 hn1 hn2 hw1 hw2
            (checkEqualLaw_sound S e1 e2 hel)
        · split
          · rename_i hc; simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
            exact fun hex => checkEqualLaw_refute_sound S e1 e2 hc.2
              (S.eqLaw_of_twoSample_exchangeable n1 n2 e1 e2 hc.1.1 hc.1.2 hex)
          · no_claim
    | glm n eX eEta b1 =>
      simp only; split
      · rename_i hc; simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
        exact S.glm_exchangeable n eX eEta b1 hc.1.1 hc.1.2 hc.2
      · no_claim
    | banditOPE n eProp eReward =>
      simp only; split
      · rename_i hc; simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
        exact S.banditOPE_exchangeable n eProp eReward hc.1.1 hc.1.2 hc.2
      · no_claim
    | iidVec n es =>
      simp only; split
      · rename_i hc; simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
        exact S.iidVec_exchangeable n es hc.1 hc.2
      · no_claim
    | linearVec n xs b0 b u =>
      simp only; split
      · rename_i hc; simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
        exact S.linearVec_exchangeable n xs b0 b u hc.1.1 hc.1.2 hc.2
      · no_claim
    | survivalCox n xs b0 b eC =>
      simp only; split
      · rename_i hc
        simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, beq_iff_eq] at hc
        exact S.survivalCox_exchangeable n xs b0 b eC hc.1.1.1.1 hc.1.1.1.2 hc.1.1.2 hc.1.2 hc.2
      · no_claim
    | multinomialLogit n xs etas =>
      simp only; split
      · rename_i hc
        simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hc
        exact S.multinomialLogit_exchangeable n xs etas hc.1.1.1 hc.1.1.2 hc.1.2 hc.2
      · no_claim
    | _ => no_claim
  | clusterIndep minG =>
    simp only [checkAtomic, ProbSemantics.satisfies]
    split
    · exact S.not_clusterIndep_of_few q minG ‹_›
    cases q with
    | iid n e =>
      simp only; split
      · rename_i hc; simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
        exact S.iid_clusterIndep n minG e hc.1 hc.2
      · no_claim
    | clustered G m xl eC eR =>
      simp only; split
      · rename_i hc; simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
        exact S.clustered_clusterIndep G m minG xl eC eR hc.1.1.1 hc.1.1.2 hc.1.2 hc.2
      · no_claim
    | linearClustered G m xl b0 b1 eX eU eE =>
      simp only; split
      · rename_i hc; simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
        exact S.linearClustered_clusterIndep G m minG xl b0 b1 eX eU eE
          hc.1.1.1.1 hc.1.1.1.2 hc.1.1.2 hc.1.2 hc.2
      · no_claim
    | constantBroadcast G m d =>
      simp only; split
      · rename_i hc; simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
        exact S.constBroadcast_not_clusterIndep G m minG d hc.1.1 hc.1.2 hc.2
      · no_claim
    | clusterLinear sizes cids b0 b1 x u =>
      simp only; split
      · rename_i hc; simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
        exact S.clusterLinear_clusterIndep sizes cids b0 b1 x u minG hc.1.1 hc.1.2 hc.2
      · no_claim
    | potentialOutcomes n eX eProp eY0 eY1 =>
      simp only; split
      · rename_i hc; simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
        exact S.potentialOutcomes_clusterIndep n minG eX eProp eY0 eY1
          hc.1.1.1.1 hc.1.1.1.2 hc.1.1.2 hc.1.2 hc.2
      · no_claim
    | twoSample n1 n2 e1 e2 =>
      simp only; split
      · rename_i hc; simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
        obtain ⟨⟨⟨⟨hn1, hn2⟩, rfl⟩, hsum⟩, hwf⟩ := hc
        exact S.twoSample_clusterIndep n1 n2 minG e1 hn1 hn2 hsum hwf
      · split
        · rename_i hc; simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
          obtain ⟨⟨⟨⟨hn1, hn2⟩, hsum⟩, hw1⟩, hw2⟩ := hc
          exact S.twoSample_clusterIndep_general n1 n2 minG e1 e2 hn1 hn2 hsum hw1 hw2
        · no_claim
    | glm n eX eEta b1 =>
      simp only; split
      · rename_i hc; simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
        exact S.glm_clusterIndep n minG eX eEta b1 hc.1.1 hc.1.2 hc.2
      · no_claim
    | banditOPE n eProp eReward =>
      simp only; split
      · rename_i hc; simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
        exact S.banditOPE_clusterIndep n minG eProp eReward hc.1.1 hc.1.2 hc.2
      · no_claim
    | iidVec n es =>
      simp only; split
      · rename_i hc; simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
        exact S.iidVec_clusterIndep n minG es hc.1 hc.2
      · no_claim
    | linearVec n xs b0 b u =>
      simp only; split
      · rename_i hc; simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
        exact S.linearVec_clusterIndep n minG xs b0 b u hc.1.1 hc.1.2 hc.2
      · no_claim
    | survivalCox n xs b0 b eC =>
      simp only; split
      · rename_i hc
        simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, beq_iff_eq] at hc
        exact S.survivalCox_clusterIndep n minG xs b0 b eC hc.1.1.1.1 hc.1.1.1.2 hc.1.1.2 hc.1.2 hc.2
      · no_claim
    | multinomialLogit n xs etas =>
      simp only; split
      · rename_i hc
        simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hc
        exact S.multinomialLogit_clusterIndep n minG xs etas hc.1.1.1 hc.1.1.2 hc.1.2 hc.2
      · no_claim
    | _ => no_claim
  | namedTarget name val =>
    simp only [checkAtomic, ProbSemantics.satisfies]
    cases q with
    | iid n e =>
      simp only; split
      · rename_i hc
        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
        obtain ⟨⟨hname, hn⟩, _⟩ := hc
        subst hname
        exact valueVerdict_holds val (S.namedTarget_unique _ _)
          fun m hm => S.mean_iid n e m hn (mean_sound S e m hm)
      · no_claim
    | linearClustered G m xl b0 b1 eX eU eE =>
      cases xl with
      | withinCluster => no_claim
      | cluster =>
        simp only; split
        · rename_i hc
          simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
          rcases hc with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hname, hG⟩, hm⟩, _⟩, _⟩, _⟩, hXlp⟩, hXnd⟩, hUlp⟩, hUzm⟩, hElp⟩, hEzm⟩, hXU⟩, hXE⟩
          subst hname
          refine valueVerdict_holds val (S.namedTarget_unique _ _) fun v hv => ?_
          obtain rfl := Option.some.inj hv
          exact S.olsSlope_linearClustered G m b0 _ eX eU eE hG hm
            (checkInLpExpr_sound S eX 2 hXlp) (isNonDegenerate_sound S eX hXnd)
            (checkInLpExpr_sound S eU 2 hUlp) (isZeroMean_sound S eU hUzm)
            (checkInLpExpr_sound S eE 2 hElp) (isZeroMean_sound S eE hEzm)
            (S.indep_of_disjoint eX eU hXU) (S.indep_of_disjoint eX eE hXE)
        · split
          · rename_i hr
            simp only [Bool.and_eq_true, beq_iff_eq] at hr
            obtain ⟨rfl, hr⟩ := hr
            obtain ⟨hnd, up, hc, hv⟩ := refutesOlsSlope_sound S _ _ _ _ hr
            exact S.not_olsSlope_linearClustered G m b0 _ eX eU eE up val hnd hc hv
          · no_claim
    | clusterLinear sizes cids b0 b1 x u =>
      simp only; split
      · rename_i hc
        simp only [Bool.and_eq_true, beq_iff_eq] at hc
        obtain ⟨⟨⟨⟨⟨hname, _⟩, _⟩, hxlp⟩, hxnd⟩, hex⟩ := hc
        subst hname
        refine valueVerdict_holds val (S.namedTarget_unique _ _) fun v hv => ?_
        obtain rfl := Option.some.inj hv
        exact S.olsSlope_clusterLinear sizes cids b0 _ x u
          (checkInLpExpr_sound S x 2 hxlp) (isNonDegenerate_sound S x hxnd)
          (exogenous_sound S x u (checkInLpExpr_sound S x 2 hxlp) hex)
      · split
        · rename_i hr
          simp only [Bool.and_eq_true, beq_iff_eq] at hr
          obtain ⟨rfl, hr⟩ := hr
          obtain ⟨hnd, up, hc, hv⟩ := refutesOlsSlope_sound S _ _ _ _ hr
          exact S.not_olsSlope_clusterLinear sizes cids b0 _ x u up val hnd hc hv
        · no_claim
    | potentialOutcomes n eX eProp eY0 eY1 =>
      simp only; split
      · rename_i hc1
        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc1
        obtain ⟨⟨⟨⟨⟨hname, hn⟩, _⟩, hp_wf⟩, _⟩, _⟩ := hc1
        subst hname
        split
        · rename_i href
          cases eProp with
          | logistic e1 =>
            simp only [Expr.refutesStrictOverlap] at href
            exact S.not_ate_potentialOutcomes_of_fullSupport n eX e1 eY0 eY1 val
              (hasFullSupport_sound S e1 href)
          | _ => simp [Expr.refutesStrictOverlap] at href
        · split
          · rename_i hov
            have hsupp := exprSupport_sound S eProp hp_wf
            unfold Expr.hasStrictOverlap at hov
            cases hs : eProp.support with
            | mk lo_e hi_e =>
              rw [hs] at hov hsupp
              cases lo_e <;> cases hi_e <;> simp at hov
              rename_i lo hi
              exact valueVerdict_holds val (S.namedTarget_unique _ _) fun v hdm =>
                S.ate_potentialOutcomes n eX eProp eY0 eY1 lo hi v hn hov.1 hov.2
                  hsupp (diffMean_sound S eY1 eY0 v hdm)
          · no_claim
      · no_claim
    | twoSample n1 n2 e1 e2 =>
      simp only; split
      · rename_i hc
        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
        obtain ⟨⟨⟨⟨hname, hn1⟩, hn2⟩, _⟩, _⟩ := hc
        subst hname
        refine valueVerdict_holds val (S.namedTarget_unique _ _) fun v hdm => ?_
        have ⟨h1, h2⟩ := diffMean_inLp S e1 e2 v hdm
        exact S.meanDiff_twoSample n1 n2 e1 e2 v hn1 hn2 h1 h2 (diffMean_sound S e1 e2 v hdm)
      · no_claim
    | glm n eX eEta b1 =>
      simp only; split
      · rename_i hc
        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
        obtain ⟨⟨⟨hname, hn⟩, _⟩, _⟩ := hc
        subst hname
        split
        · rename_i hb
          refine valueVerdict_holds val (S.namedTarget_unique _ _) fun v hv => ?_
          obtain rfl := Option.some.inj hv
          exact S.glmSlope_glm n eX eEta _ hn (checkBoundedExpr_sound S eEta hb)
        · exact S.not_glmSlope_glm_of_unbounded n eX eEta _ _ (checkBoundedExpr_refute_sound S eEta ‹_›)
        · no_claim
      · no_claim
    | banditOPE n eProp eReward =>
      simp only; split
      · rename_i hc1
        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc1
        obtain ⟨⟨⟨hname, hn⟩, hp_wf⟩, _⟩ := hc1
        subst hname
        split
        · rename_i href
          cases eProp with
          | logistic e1 =>
            simp only [Expr.refutesStrictOverlap] at href
            exact S.not_policyValue_banditOPE_of_fullSupport n e1 eReward val
              (hasFullSupport_sound S e1 href)
          | _ => simp [Expr.refutesStrictOverlap] at href
        · split
          · rename_i hov
            have hsupp := exprSupport_sound S eProp hp_wf
            unfold Expr.hasStrictOverlap at hov
            cases hs : eProp.support with
            | mk lo_e hi_e =>
              rw [hs] at hov hsupp
              cases lo_e <;> cases hi_e <;> simp at hov
              rename_i lo hi
              exact valueVerdict_holds val (S.namedTarget_unique _ _) fun v hm =>
                S.policyValue_banditOPE n eProp eReward lo hi v hn hov.1 hov.2
                  hsupp (mean_sound S eReward v hm)
          · no_claim
      · no_claim
    | bandit n qs mu pi m =>
      simp only; split
      · rename_i hc
        simp only [Bool.and_eq_true, beq_iff_eq] at hc
        obtain ⟨hname, hwf⟩ := hc
        subst hname
        split
        · rename_i hpos
          split
          · rename_i hv
            simp only [beq_iff_eq] at hv
            exact S.policyValue_bandit n qs mu pi m val hwf hpos hv
          · rename_i hv
            simp only [beq_iff_eq] at hv
            exact S.not_policyValue_bandit_value n qs mu pi m val hwf hpos hv
        · split
          · exact S.not_policyValue_bandit_zeroProp n qs mu pi m val hwf ‹_›
          · no_claim
      · no_claim
    | _ => no_claim
  | component _ _ => no_claim
  | conj _ _ => no_claim
  | designInLp p =>
    simp only [checkAtomic, ProbSemantics.satisfies]
    cases q with
    | clusterLinear sizes cids b0 b1 x u =>
      simp only
      apply Verdict.holds_of
      · intro h
        cases hx : checkInLpExpr x p <;> cases hu : checkInLpExpr u p <;> simp [hx, hu] at h
        exact ⟨checkInLpExpr_sound S x p hx, checkInLpExpr_sound S u p hu⟩
      · intro h hs
        have key : checkInLpExpr x p = .refuted ∨ checkInLpExpr u p = .refuted := by
          cases hx : checkInLpExpr x p <;> cases hu : checkInLpExpr u p <;> simp [hx, hu] at h ⊢
        rcases key with k | k
        · exact checkInLpExpr_refute_sound S x p k hs.1
        · exact checkInLpExpr_refute_sound S u p k hs.2
    | _ => no_claim
  | overlap eta =>
    simp only [checkAtomic, ProbSemantics.satisfies]
    cases q with
    | bandit n qs mu pi m =>
      simp only; split
      · rename_i hwf
        split
        · rename_i hc
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
          exact S.overlap_bandit n qs mu pi m eta hwf hc.1 hc.2
        · rename_i hc
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
          exact S.not_overlap_bandit n qs mu pi m eta hwf hc
      · no_claim
    | multinomialLogit n xs etas =>
      simp only; split
      · rename_i hwf
        simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, List.all_eq_true] at hwf
        split
        · rename_i hnp
          exact S.not_overlap_multinomialLogit_nonpos n xs etas eta (by simpa using hnp)
        · rename_i hpos
          have hpos' : 0 < eta := by simpa using hpos
          cases hml : multinomialOverlapLo etas with
          | some lo =>
            simp only; split
            · exact S.overlap_multinomialLogit n xs etas eta lo hpos'
                (fun e he => exprSupport_sound S e (hwf.2 e he)) hml ‹_›
            · no_claim
          | none =>
            simp only
            cases etas with
            | nil => no_claim
            | cons e1 rest =>
              cases rest with
              | nil =>
                simp only; split
                · exact S.not_overlap_multinomialLogit_fullSupport n xs e1 eta hpos'
                    (hasFullSupport_sound S e1 ‹_›)
                · no_claim
              | cons _ _ => no_claim
      · no_claim
    | _ => no_claim
  | symmetric c =>
    simp only [checkAtomic, ProbSemantics.satisfies]
    cases q.primaryExpr with
    | none => no_claim
    | some e =>
      simp only
      cases hs : e.symCenter with
      | none => no_claim
      | some c' =>
        simp only; split
        · rename_i hc
          have h0 := beq_iff_eq.1 hc
          subst h0
          exact symCenter_sound S e _ hs
        · rename_i hne
          exact fun hsym => hne (beq_iff_eq.2
            (S.symmetric_unique e c' c (symCenter_sound S e c' hs) hsym))
  | nullsUniform =>
    simp only [checkAtomic, ProbSemantics.satisfies]
    cases q with
    | gaussianPValues m mu bs rho =>
      simp only; split
      · exact S.nullsUniform_gaussianPValues m mu bs rho ‹_›
      · no_claim
    | _ => no_claim
  | prds =>
    simp only [checkAtomic, ProbSemantics.satisfies]
    cases q with
    | gaussianPValues m mu bs rho =>
      simp only; split
      · rename_i hv
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hv
        exact S.prds_gaussianPValues m mu bs rho hv.1 hv.2
      · split
        · rename_i hv
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hv
          obtain ⟨⟨hvalid, hneg⟩, hw⟩ := hv
          simp only [prdsNegWitness, List.any_eq_true, List.mem_range, Bool.and_eq_true,
            beq_iff_eq, bne_iff_ne, ne_eq] at hw
          obtain ⟨i, hi, hmu, j, hj, hij, hblk⟩ := hw
          exact S.not_prds_gaussianPValues m mu bs rho i j hvalid hneg hi hj hij hmu hblk
        · no_claim
    | _ => no_claim
  | stationary =>
    simp only [checkAtomic, ProbSemantics.satisfies]
    cases q with
    | ar1 n phi eps =>
      simp only; split
      · split
        · rename_i hphi
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hphi
          split
          · exact S.stationary_ar1 n phi eps hphi.1 hphi.2 (checkInLpExpr_sound S eps 2 ‹_›)
          · exact S.not_stationary_ar1_notL2 n phi eps (checkInLpExpr_refute_sound S eps 2 ‹_›)
          · no_claim
        · rename_i hphi
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hphi
          exact S.not_stationary_ar1_unitRoot n phi eps hphi
      · no_claim
    | _ => no_claim
  | indepCensoring =>
    simp only [checkAtomic, ProbSemantics.satisfies]
    cases q with
    | survivalCox n xs b0 b eC =>
      simp only; split
      · rename_i hwf
        simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, beq_iff_eq] at hwf
        split
        · rename_i hbd
          split
          · rename_i hdisj
            simp only [Bool.and_eq_true] at hdisj
            exact S.indepCensoring_survivalCox n xs b0 b eC
              (S.condIndep_of_split _ _ _ hdisj.1)
              (exprSupport_sound S eC hwf.2) hdisj.2 (checkBoundedExpr_sound S _ hbd)
          · no_claim
        · exact S.not_indepCensoring_survivalCox_unbounded n xs b0 b eC
            (checkBoundedExpr_refute_sound S _ ‹_›)
        · no_claim
      · no_claim
    | _ => no_claim
  | weightedExchangeable =>
    simp only [checkAtomic, ProbSemantics.satisfies]
    cases q with
    | weightedCovShift n eX eW =>
      simp only; split
      · rename_i hwf
        simp only [Bool.and_eq_true] at hwf
        split
        · rename_i hlp
          split
          · exact S.weightedExchangeable_covShift n eX eW
              (exprSupport_sound S eW hwf.2) ‹_› (checkInLpExpr_sound S eW 1 hlp)
          · no_claim
        · exact S.not_weightedExchangeable_covShift_notL1 n eX eW
            (checkInLpExpr_refute_sound S eW 1 ‹_›)
        · no_claim
      · no_claim
    | _ => no_claim
  | condIndep as bs cs =>
    simp only [checkAtomic, ProbSemantics.satisfies]
    split
    · exact S.condIndep_of_split as bs cs ‹_›
    · split
      · exact condIndepRefuted_sound S as bs cs ‹_›
      · no_claim
  | meanIndep e cs m =>
    simp only [checkAtomic, ProbSemantics.satisfies]
    split
    · rename_i m' hm
      split
      · rename_i heq
        have hmm : m' = m := by simpa using heq
        subst hmm
        exact meanGiven_sound S cs e m' hm
      · rename_i hne
        exact S.not_meanIndep_of_ne e cs m' m (meanGiven_sound S cs e m' hm) (by simpa using hne)
    · no_claim
  | clusterCondIndep cs =>
    simp only [checkAtomic, ProbSemantics.satisfies]
    split
    · exact S.clusterCondIndep_of_split q cs ‹_›
    · no_claim
  | nonDegenerate =>
    simp only [checkAtomic, ProbSemantics.satisfies]
    cases q.primaryExpr with
    | none => no_claim
    | some e =>
      simp only; split
      · exact isNonDegenerate_sound S e ‹_›
      · split
        · exact S.not_nonDegenerate_of_noDraws e (List.isEmpty_iff.1 ‹_›)
        · no_claim
  | correlated a b =>
    simp only [checkAtomic, ProbSemantics.satisfies]
    split
    · exact S.correlated_of_witness a b ‹_›
    · split
      · exact S.not_correlated_of_indep a b (S.indep_of_disjoint a b ‹_›)
      · no_claim
  | fullRankDesign =>
    simp only [checkAtomic, ProbSemantics.satisfies]
    cases q.regressors with
    | none => no_claim
    | some xs =>
      simp only; split
      · exact S.affIndep_of_check xs ‹_›
      · split
        · exact S.not_affIndep_of_singular xs ‹_›
        · no_claim
  | subGaussian c =>
    simp only [checkAtomic, ProbSemantics.satisfies]
    cases q.primaryExpr with
    | none => no_claim
    | some e =>
      simp only; split
      · rename_i p hp
        split
        · exact S.subG_mono e p c (subGProxy_sound S e p hp) ‹_›
        · split
          · exact subGRefuted_sound S e c ‹_›
          · no_claim
      · split
        · exact subGRefuted_sound S e c ‹_›
        · no_claim
  | noAtoms =>
    simp only [checkAtomic, ProbSemantics.satisfies]
    cases q.primaryExpr with
    | none => no_claim
    | some e =>
      simp only; split
      · exact isAtomless_sound S e ‹_›
      · split
        · exact S.not_noAtoms_finite e ‹_›
        · no_claim
  | lipschitz e xs L =>
    simp only [checkAtomic, ProbSemantics.satisfies]
    split
    · rename_i l hl
      split
      · exact S.lipschitz_of_lip e xs l L hl ‹_›
      · no_claim
    · no_claim
  | dependent as bs cs =>
    simp only [checkAtomic, ProbSemantics.satisfies]
    split
    · exact condIndepRefuted_sound S as bs cs ‹_›
    · split
      · exact fun hn => hn (S.condIndep_of_split as bs cs ‹_›)
      · no_claim
  | gaussian =>
    simp only [checkAtomic, ProbSemantics.satisfies]
    cases q.primaryExpr with
    | none => no_claim
    | some e => exact Verdict.holds_of (checkGaussianExpr_sound S e) (checkGaussianExpr_refute_sound S e)
  | jointlyGaussian =>
    simp only [checkAtomic, ProbSemantics.satisfies]
    cases q with
    | iidVec n es => exact Verdict.holds_of (checkJointGaussian_sound S es) (checkJointGaussian_refute_sound S es)
    | _ => no_claim
  | equalLaw =>
    simp only [checkAtomic, ProbSemantics.satisfies]
    cases q with
    | twoSample n1 n2 e1 e2 => exact Verdict.holds_of (checkEqualLaw_sound S e1 e2) (checkEqualLaw_refute_sound S e1 e2)
    | _ => no_claim
  | equalScale =>
    simp only [checkAtomic, ProbSemantics.satisfies]
    cases q with
    | twoSample n1 n2 e1 e2 =>
      exact Verdict.holds_of (checkEqualScale_sound S e1 e2) (checkEqualScale_refute_sound S e1 e2)
    | _ => no_claim
  | namedCoef name j v =>
    simp only [checkAtomic, ProbSemantics.satisfies]
    cases q with
    | linearVec n xs b0 b u =>
      simp only; split
      · rename_i hn
        obtain rfl := beq_iff_eq.1 hn
        exact Verdict.holds_of (checkOlsCoef_sound S n xs b0 b u j v)
          (checkOlsCoef_refute_sound S n xs b0 b u j v)
      · split
        · rename_i hn
          obtain rfl := beq_iff_eq.1 hn
          exact Verdict.holds_of (checkMedianCoef_sound S n xs b0 b u j v)
            (checkMedianCoef_refute_sound S n xs b0 b u j v)
        · no_claim
    | glmVec n fam xs b0 b =>
      simp only; split
      · rename_i hc
        simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hc
        obtain ⟨⟨⟨hname, hvalid⟩, hbd⟩, hai⟩ := hc
        subst hname
        cases hj : (b0 :: b)[j]? with
        | none => no_claim
        | some w =>
          simp only; split
          · rename_i hw
            have hw' := beq_iff_eq.1 hw
            subst hw'
            exact S.glmCoef_glmVec n fam xs b0 b j w hvalid
              (fun e he => checkBoundedExpr_sound S e (hbd e he))
              (S.affIndep_of_check xs hai) hj
          · rename_i hw
            exact S.not_glmCoef_glmVec n fam xs b0 b j v w hvalid
              (fun e he => checkBoundedExpr_sound S e (hbd e he))
              (S.affIndep_of_check xs hai) hj (by simpa using hw)
      · no_claim
    | _ => no_claim
  | huberCoef k j v =>
    simp only [checkAtomic, ProbSemantics.satisfies]
    cases q with
    | linearVec n xs b0 b u =>
      simp only; split
      · rename_i hk
        exact Verdict.holds_of (checkHuberCoef_sound S k (of_decide_eq_true hk) n xs b0 b u j v)
          (checkHuberCoef_refute_sound S k (of_decide_eq_true hk) n xs b0 b u j v)
      · no_claim
    | _ => no_claim

theorem checkValid_holds (S : ProbSemantics) (q : DGP) (c : Contract) :
    (checkValid q c).Holds (S.satisfies q c) := by
  induction c generalizing q with
  | conj c1 c2 ih1 ih2 =>
    have h1 := ih1 q
    have h2 := ih2 q
    simp only [checkValid, ProbSemantics.satisfies]
    revert h1 h2
    cases checkValid q c1 <;> cases checkValid q c2 <;> simp [Verdict.Holds] <;> tauto
  | component j c' ih =>
    cases q with
    | iidVec n es =>
      simp only [checkValid, ProbSemantics.satisfies]
      cases es[j]? with
      | none => no_claim
      | some e => exact ih (.iid n e)
    | _ => no_claim
  | _ => exact checkAtomic_holds S q _

theorem check_holds (S : ProbSemantics) (q : DGP) (c : Contract) :
    (check q c).Holds (S.satisfies q c) := by
  unfold check
  split
  · no_claim
  · split <;> first | no_claim | exact checkValid_holds S q c

/-- Main soundness theorem: if `DGPType.check` returns `.certified`, then `q.valid = true`
    and the mathematical denotation satisfies the contract. -/
theorem check_sound (S : ProbSemantics) (q : DGP) (c : Contract) :
    check q c = .certified → S.satisfies q c := by
  intro h
  have := check_holds S q c
  rw [h] at this
  exact this

/-- Dual refutation soundness theorem: if `DGPType.check` returns `.refuted`,
    then `q.valid = true` and the mathematical denotation violates the contract. -/
theorem check_refute_sound (S : ProbSemantics) (q : DGP) (c : Contract) :
    check q c = .refuted → ¬ S.satisfies q c := by
  intro h
  have := check_holds S q c
  rw [h] at this
  exact this

end DGPType

