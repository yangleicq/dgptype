import DGPType.Model.CondIndepLaws
import DGPType.Model.RegLaws

/-!
# DGPType.Model.PropLaws

Concrete semantics and laws of six distributional contracts:

* `nonDegenerate`: an expression without draws is constant.
* `correlated`: `a, b ∈ L²` and `Cov(a, b) ≠ 0`, certified by the covariance witness and refuted by
  independence.
* `fullRankDesign`: affine independence of `1, x_1, …, x_K` (`ExprsAffIndep`); a constant or repeated
  regressor refutes it.
* `subGaussian`: `e - E e` has a sub-Gaussian MGF (Mathlib's `HasSubgaussianMGF`): Gaussian draws,
  Hoeffding's lemma, scaling, independent sums; refuted when `exp e ∉ L¹` or for a normal draw
  whose variance exceeds the proxy.
* `noAtoms`: `P(e = c) = 0` for every `c`: continuous draws, injective maps, independent sums and
  products (Fubini); a finitely valued expression has an atom.
* `lipschitz`: `|e(ω) - e(ω')| ≤ L · max_i |x_i(ω) - x_i(ω')|`, by a compositional calculus on the
  evaluation with holes `evalH`.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace DGPType.Model

-- ---------------------------------------------------------------------------
-- Non-degeneracy
-- ---------------------------------------------------------------------------

theorem not_nonDegenerate_of_noDraws (e : Expr) (h : e.drawIds = []) : ¬ ExprNonDegenerate e := by
  intro hnd
  apply hnd (evalE e fun _ => 0)
  refine ae_of_all _ fun ω => evalE_congr e fun k hk => ?_
  have : k.1 ∈ e.drawIds := by
    rw [drawIds_eq_map]
    exact List.mem_map_of_mem (by simpa [keys] using hk)
  simp [h] at this

-- ---------------------------------------------------------------------------
-- Correlation
-- ---------------------------------------------------------------------------

/-- `a, b ∈ L²` and `Cov(a, b) ≠ 0`. -/
def ExprCorrelated (a b : Expr) : Prop :=
  MemLp (evalE a) 2 PE ∧ MemLp (evalE b) 2 PE ∧ cov[evalE a, evalE b; PE] ≠ 0

theorem correlated_of_witness (a b : Expr) (h : correlatedWitness a b = true) :
    ExprCorrelated a b := by
  simp only [correlatedWitness, Bool.and_eq_true] at h
  obtain ⟨⟨⟨ha, hb⟩, hl2⟩, hs⟩ := h
  exact cov_ne_zero_of_witness a b ha hb hl2 hs

theorem not_correlated_of_indep (a b : Expr) (h : ExprIndep a b) : ¬ ExprCorrelated a b :=
  fun ⟨ha, hb, hc⟩ => hc (h.covariance_eq_zero ha hb)

-- ---------------------------------------------------------------------------
-- Full-rank design
-- ---------------------------------------------------------------------------

theorem not_affIndep_of_singular (xs : List Expr) (h : regSingular xs = true) :
    ¬ ExprsAffIndep xs := by
  intro hai
  obtain ⟨δ, hδ, hlin⟩ := exists_dep_of_singular xs h
  have hae : ∀ᵐ ω ∂PE, δ 0 + ∑ k, δ k.succ * evalE (xs.get k) ω = 0 :=
    ae_of_all _ fun ω => by
      have := hlin ω
      simpa [lin, Fin.sum_univ_succ, regX] using this
  obtain ⟨h0, h1⟩ := hai (δ 0) (fun k => δ k.succ) hae
  apply hδ
  funext i
  refine Fin.cases ?_ (fun k => ?_) i
  · simpa using h0
  · simpa using congrFun h1 k

-- ---------------------------------------------------------------------------
-- Sub-Gaussian tails
-- ---------------------------------------------------------------------------

/-- `e - E e` is sub-Gaussian with variance proxy `c ≥ 0` (Mathlib's `HasSubgaussianMGF`). -/
def ExprSubGaussian (e : Expr) (c : ℚ) : Prop :=
  0 ≤ c ∧ Integrable (evalE e) PE ∧
    HasSubgaussianMGF (fun ω => evalE e ω - ∫ ω', evalE e ω' ∂PE) (Real.toNNReal c) PE

theorem subG_const (c : ℚ) : ExprSubGaussian (.const c) 0 := by
  refine ⟨le_rfl, integrable_const _, ?_⟩
  have : (fun ω => evalE (.const c) ω - ∫ ω', evalE (.const c) ω' ∂PE) = fun _ => (0 : ℝ) := by
    funext ω; simp [evalE]
  rw [this]
  simpa using (HasSubgaussianMGF.fun_zero (μ := PE))

/-- A centred `N(0, v)` variable is sub-Gaussian with proxy `v`. -/
lemma hasSubgaussianMGF_gaussianReal_zero (v : ℝ≥0) :
    HasSubgaussianMGF id v (gaussianReal 0 v) where
  integrable_exp_mul t := integrable_exp_mul_gaussianReal t
  mgf_le t := by rw [mgf_id_gaussianReal]; simp

/-- The centred coordinate of a normal draw has law `N(0, σ²)`, and the coordinate has mean `μ`. -/
lemma normal_coord (i : String) (mu s : ℚ) (hs : s > 0) :
    ∫ ω, evalE (.draw i (.normal mu s)) ω ∂PE = mu ∧
      PE.map (fun ω => evalE (.draw i (.normal mu s)) ω - mu) = gaussianReal 0 (ratVar s) := by
  have hwf : (Dist.normal mu s).wellFormed = true := by simp [Dist.wellFormed, hs]
  have hlaw : PE.map (fun ω : Key → ℝ => ω (i, .normal mu s)) = gaussianReal mu (ratVar s) := by
    rw [map_eval_PE, pLaw_of_wellFormed hwf]; rfl
  have hm : Measurable fun ω : Key → ℝ => ω (i, .normal mu s) :=
    measurable_pi_apply (i, Dist.normal mu s)
  have hX : HasLaw (fun ω : Key → ℝ => ω (i, .normal mu s)) (gaussianReal mu (ratVar s)) PE :=
    ⟨hm.aemeasurable, hlaw⟩
  refine ⟨?_, ?_⟩
  · show ∫ ω, ω (i, .normal mu s) ∂PE = mu
    rw [hX.integral_eq, integral_id_gaussianReal]
  · show PE.map ((fun x => x - (mu : ℝ)) ∘ fun ω : Key → ℝ => ω (i, .normal mu s)) = _
    rw [← Measure.map_map (measurable_id'.sub_const _) hm, hlaw, gaussianReal_map_sub_const]
    simp

theorem subG_normal (i : String) (mu s : ℚ) (hs : s > 0) :
    ExprSubGaussian (.draw i (.normal mu s)) (s * s) := by
  obtain ⟨hint, hmap⟩ := normal_coord i mu s hs
  have hm : Measurable fun ω => evalE (.draw i (.normal mu s)) ω - (mu : ℝ) :=
    (measurable_evalE _).sub_const _
  refine ⟨mul_self_nonneg s, ?_, ?_⟩
  · have hwf : (Dist.normal mu s).wellFormed = true := by simp [Dist.wellFormed, hs]
    have h2 : MemLp (fun ω : Key → ℝ => ω (i, .normal mu s)) 2 PE :=
      memLp_coord_two hwf (m := mu * mu + s * s) (by simp [Dist.secondMoment, hs])
    exact h2.integrable one_le_two
  · rw [hint]
    have h0 := hasSubgaussianMGF_gaussianReal_zero (ratVar s)
    rw [← hmap] at h0
    have h1 := (HasSubgaussianMGF.id_map_iff hm.aemeasurable).1 h0
    convert h1 using 1
    ext
    rw [Real.coe_toNNReal _ (by positivity)]
    show _ = (s : ℝ) ^ 2
    push_cast
    ring

theorem subG_bounded (e : Expr) (a b : ℚ) (h : ExprSupport e ⟨.fin a, .fin b⟩) :
    ExprSubGaussian e ((b - a) * (b - a) / 4) := by
  have hb : ∀ᵐ ω ∂PE, evalE e ω ∈ Set.Icc (a : ℝ) b := by
    filter_upwards [h] with ω hω
    simpa [Interval.Contains, ExtRat.LeR, ExtRat.GeR] using hω
  have hm : AEMeasurable (evalE e) PE := (measurable_evalE e).aemeasurable
  refine ⟨div_nonneg (mul_self_nonneg _) (by norm_num), Integrable.of_mem_Icc a b hm hb, ?_⟩
  have := hasSubgaussianMGF_of_mem_Icc hm hb
  convert this using 1
  ext
  have hnn : (0 : ℝ) ≤ ((b : ℝ) - a) * ((b : ℝ) - a) / 4 :=
    div_nonneg (mul_self_nonneg _) (by norm_num)
  push_cast
  rw [Real.coe_toNNReal _ hnn]
  simp only [NNReal.coe_pow, NNReal.coe_div, coe_nnnorm, Real.norm_eq_abs, NNReal.coe_ofNat]
  rw [div_pow, sq_abs]
  ring

theorem subG_scale (k : ℚ) (e : Expr) (c : ℚ) (h : ExprSubGaussian e c) :
    ExprSubGaussian (.scale k e) (k * k * c) := by
  obtain ⟨hc, hi, hs⟩ := h
  refine ⟨mul_nonneg (mul_self_nonneg _) hc, ?_, ?_⟩
  · exact hi.const_mul (k : ℝ)
  have := hs.const_mul (k : ℝ)
  convert this using 1
  · funext ω
    simp only [evalE]
    rw [integral_const_mul]
    ring
  · ext
    have hc' : (0 : ℝ) ≤ c := by exact_mod_cast hc
    push_cast
    rw [Real.coe_toNNReal _ (mul_nonneg (mul_self_nonneg _) hc')]
    show (k : ℝ) * k * c = (k : ℝ) ^ 2 * (((c : ℝ).toNNReal : ℝ≥0) : ℝ)
    rw [Real.coe_toNNReal _ hc']
    ring

theorem subG_add (e1 e2 : Expr) (c1 c2 : ℚ) (hind : ExprIndep e1 e2)
    (h1 : ExprSubGaussian e1 c1) (h2 : ExprSubGaussian e2 c2) :
    ExprSubGaussian (.add e1 e2) (c1 + c2) := by
  obtain ⟨hc1, hi1, hs1⟩ := h1
  obtain ⟨hc2, hi2, hs2⟩ := h2
  refine ⟨add_nonneg hc1 hc2, hi1.add hi2, ?_⟩
  have hind' : IndepFun (fun ω => evalE e1 ω - ∫ ω', evalE e1 ω' ∂PE)
      (fun ω => evalE e2 ω - ∫ ω', evalE e2 ω' ∂PE) PE :=
    hind.comp (measurable_id'.sub_const _) (measurable_id'.sub_const _)
  have := hs1.add_of_indepFun hs2 hind'
  convert this using 1
  · funext ω
    simp only [evalE]
    rw [integral_add hi1 hi2]
    ring
  · push_cast
    exact Real.toNNReal_add (by exact_mod_cast hc1) (by exact_mod_cast hc2)

theorem subG_mono (e : Expr) (c c' : ℚ) (h : ExprSubGaussian e c) (hcc : c ≤ c') :
    ExprSubGaussian e c' := by
  obtain ⟨hc, hi, hs⟩ := h
  refine ⟨hc.trans hcc, hi, ⟨hs.integrable_exp_mul, fun t => (hs.mgf_le t).trans ?_⟩⟩
  gcongr

/-- A sub-Gaussian variable has all moments. -/
theorem not_subG_of_not_inLp (e : Expr) (c p : ℚ) (hp : 1 ≤ p) (h : ¬ ExprInLp e p) :
    ¬ ExprSubGaussian e c := by
  rintro ⟨-, -, hs⟩
  apply h
  have h2 := (hs.memLp (Real.toNNReal p)).add (memLp_const (∫ ω', evalE e ω' ∂PE))
  unfold ExprInLp
  convert h2 using 1
  all_goals try rfl
  funext ω
  simp

theorem not_subG_normal (i : String) (mu s c : ℚ) (hs : s > 0) (hc : c < s * s) :
    ¬ ExprSubGaussian (.draw i (.normal mu s)) c := by
  rintro ⟨hc0, -, hsub⟩
  obtain ⟨hint, hmap⟩ := normal_coord i mu s hs
  rw [hint] at hsub
  have hm : Measurable fun ω => evalE (.draw i (.normal mu s)) ω - (mu : ℝ) :=
    (measurable_evalE _).sub_const _
  have hle := hsub.mgf_le 1
  rw [← mgf_id_map hm.aemeasurable, hmap, mgf_id_gaussianReal] at hle
  simp only [zero_mul, zero_add, one_pow, mul_one] at hle
  have := Real.exp_le_exp.1 hle
  rw [Real.coe_toNNReal _ (by exact_mod_cast hc0)] at this
  have hv : ((ratVar s : ℝ≥0) : ℝ) = (s : ℝ) * s := by
    show (s : ℝ) ^ 2 = _
    ring
  rw [hv] at this
  have : ((s * s : ℚ) : ℝ) ≤ c := by push_cast; linarith
  exact absurd (by exact_mod_cast this) (not_le.2 hc)

-- ---------------------------------------------------------------------------
-- No atoms
-- ---------------------------------------------------------------------------

/-- The law of `e` has no atoms. -/
def ExprNoAtoms (e : Expr) : Prop := ∀ c : ℝ, PE {ω | evalE e ω = c} = 0

lemma Dist.law_singleton_zero (d : Dist) (h : d.isContinuous = true) (c : ℝ) : d.law {c} = 0 := by
  cases d with
  | normal mu s =>
    simp only [Dist.isContinuous, decide_eq_true_eq] at h
    haveI := nullSingletonClass_gaussianReal (μ := (mu : ℝ)) (ratVar_ne_zero h)
    show gaussianReal (mu : ℝ) (ratVar s) {c} = 0
    exact measure_singleton c
  | truncNormal mu s a b =>
    simp only [Dist.isContinuous, Bool.and_eq_true, decide_eq_true_eq] at h
    haveI := nullSingletonClass_gaussianReal (μ := (mu : ℝ)) (ratVar_ne_zero h.1)
    show (gaussianReal (mu : ℝ) (ratVar s))[|Set.Icc (a : ℝ) b] {c} = 0
    exact cond_absolutelyContinuous (measure_singleton c)
  | studentT nu =>
    simp only [Dist.isContinuous, decide_eq_true_eq] at h
    have hν : (0 : ℝ) < √(nu : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast h)
    show studentTLaw (nu : ℝ) {c} = 0
    have hmeas : Measurable fun y : ℝ => √(nu : ℝ) * y := by fun_prop
    rw [studentTLaw, Measure.map_apply hmeas (measurableSet_singleton c)]
    refine measure_mono_null (t := {c / √(nu : ℝ)}) (fun y hy => ?_) ?_
    · simp only [Set.mem_preimage, Set.mem_singleton_iff] at hy ⊢
      rw [← hy]
      field_simp
    · exact cond_absolutelyContinuous
        (withDensity_absolutelyContinuous _ _ (Real.volume_singleton (a := c / √(nu : ℝ))))
  | uniform a b =>
    show (volume : Measure ℝ)[|Set.Icc (a : ℝ) b] {c} = 0
    exact cond_absolutelyContinuous (Real.volume_singleton (a := c))
  | bernoulli p => simp [Dist.isContinuous] at h
  | gamma k => exact withDensity_absolutelyContinuous _ _ (Real.volume_singleton (a := c))
  | categorical qs => simp [Dist.isContinuous] at h

lemma Dist.wellFormed_of_isContinuous (d : Dist) (h : d.isContinuous = true) :
    d.wellFormed = true := by
  cases d <;> simp_all [Dist.isContinuous, Dist.wellFormed]

theorem noAtoms_draw (i : String) (d : Dist) (h : d.isContinuous = true) :
    ExprNoAtoms (.draw i d) := by
  intro c
  have hk := map_eval_PE (i, d)
  rw [pLaw_of_wellFormed (Dist.wellFormed_of_isContinuous d h)] at hk
  have hm : Measurable fun ω : Key → ℝ => ω (i, d) := measurable_pi_apply (i, d)
  have : PE {ω : Key → ℝ | evalE (.draw i d) ω = c} = d.law {c} := by
    rw [← hk, Measure.map_apply hm (measurableSet_singleton c)]
    rfl
  rw [this]
  exact Dist.law_singleton_zero d h c

/-- An injective function of an atomless expression is atomless. -/
lemma noAtoms_comp {e : Expr} (h : ExprNoAtoms e) {f : ℝ → ℝ} (hf : Function.Injective f) (a : ℝ) :
    PE {ω | f (evalE e ω) = a} = 0 := by
  by_cases ha : ∃ x, f x = a
  · obtain ⟨x, rfl⟩ := ha
    exact measure_mono_null (fun ω hω => hf hω) (h x)
  · exact measure_mono_null (fun ω hω => (ha ⟨_, hω⟩).elim) measure_empty

theorem noAtoms_scale (c : ℚ) (e : Expr) (hc : c ≠ 0) (h : ExprNoAtoms e) :
    ExprNoAtoms (.scale c e) := fun a =>
  noAtoms_comp h (f := fun x => (c : ℝ) * x) (mul_right_injective₀ (by exact_mod_cast hc)) a

theorem noAtoms_sqrtScale (c : ℚ) (e : Expr) (hc : c > 0) (h : ExprNoAtoms e) :
    ExprNoAtoms (.sqrtScale c e) := fun a =>
  noAtoms_comp h (f := fun x => Real.sqrt c * x)
    (mul_right_injective₀ (Real.sqrt_pos.2 (by exact_mod_cast hc)).ne') a

theorem noAtoms_logistic (e : Expr) (h : ExprNoAtoms e) : ExprNoAtoms (.logistic e) := fun a =>
  noAtoms_comp h Real.sigmoid_injective a

theorem noAtoms_tanh (e : Expr) (h : ExprNoAtoms e) : ExprNoAtoms (.tanh e) := fun a =>
  noAtoms_comp h Real.tanh_injective a

theorem noAtoms_exp (e : Expr) (h : ExprNoAtoms e) : ExprNoAtoms (.exp e) := fun a =>
  noAtoms_comp h Real.exp_injective a

theorem noAtoms_ncdf (e : Expr) (h : ExprNoAtoms e) : ExprNoAtoms (.ncdf e) := fun a =>
  noAtoms_comp h ncdf_injective a

theorem noAtoms_center (e : Expr) (h : ExprNoAtoms e) : ExprNoAtoms (.center e) := fun a =>
  noAtoms_comp h (f := fun x => x - ∫ ω', evalE e ω' ∂PE) (sub_left_injective) a

theorem noAtoms_abs (e : Expr) (h : ExprNoAtoms e) : ExprNoAtoms (.abs e) := by
  intro a
  refine measure_mono_null (t := {ω | evalE e ω = a} ∪ {ω | evalE e ω = -a}) (fun ω hω => ?_)
    (measure_union_null (h a) (h (-a)))
  simp only [evalE, Set.mem_setOf_eq] at hω
  rcases abs_eq_abs.1 (hω.trans (abs_of_nonneg ((abs_nonneg _).trans_eq hω)).symm) with h1 | h1
  · exact Or.inl h1
  · exact Or.inr h1

/-- Law of an independent pair, as a product. -/
lemma map_pair_prod {e1 e2 : Expr} (hind : ExprIndep e1 e2) :
    PE.map (fun ω => (evalE e1 ω, evalE e2 ω)) = (PE.map (evalE e1)).prod (PE.map (evalE e2)) :=
  (indepFun_iff_map_prod_eq_prod_map_map (measurable_evalE e1).aemeasurable
    (measurable_evalE e2).aemeasurable).1 hind

lemma prob_pair {e1 e2 : Expr} {S : Set (ℝ × ℝ)} (hS : MeasurableSet S) :
    PE {ω | (evalE e1 ω, evalE e2 ω) ∈ S} = PE.map (fun ω => (evalE e1 ω, evalE e2 ω)) S := by
  rw [Measure.map_apply ((measurable_evalE e1).prodMk (measurable_evalE e2)) hS]
  rfl

theorem noAtoms_add_left (e1 e2 : Expr) (hind : ExprIndep e1 e2) (h : ExprNoAtoms e1) :
    ExprNoAtoms (.add e1 e2) := by
  intro a
  have hS : MeasurableSet {p : ℝ × ℝ | p.1 + p.2 = a} :=
    measurableSet_eq_fun (measurable_fst.add measurable_snd) measurable_const
  have := prob_pair (e1 := e1) (e2 := e2) hS
  simp only [Set.mem_setOf_eq] at this
  show PE {ω | evalE e1 ω + evalE e2 ω = a} = 0
  rw [this, map_pair_prod hind, Measure.prod_apply_symm hS]
  have h0 : ∀ y : ℝ, (PE.map (evalE e1)) ((fun x => (x, y)) ⁻¹' {p : ℝ × ℝ | p.1 + p.2 = a}) = 0 := by
    intro y
    rw [Measure.map_apply (measurable_evalE e1) (measurable_prodMk_right hS)]
    convert h (a - y) using 2
    ext ω
    simp only [Set.mem_preimage, Set.mem_setOf_eq]
    constructor <;> intro hh <;> linarith
  simp only [h0, lintegral_zero]

theorem noAtoms_add_right (e1 e2 : Expr) (hind : ExprIndep e1 e2) (h : ExprNoAtoms e2) :
    ExprNoAtoms (.add e1 e2) := by
  intro a
  have hS : MeasurableSet {p : ℝ × ℝ | p.1 + p.2 = a} :=
    measurableSet_eq_fun (measurable_fst.add measurable_snd) measurable_const
  have := prob_pair (e1 := e1) (e2 := e2) hS
  simp only [Set.mem_setOf_eq] at this
  show PE {ω | evalE e1 ω + evalE e2 ω = a} = 0
  rw [this, map_pair_prod hind, Measure.prod_apply hS]
  have h0 : ∀ x : ℝ, (PE.map (evalE e2)) (Prod.mk x ⁻¹' {p : ℝ × ℝ | p.1 + p.2 = a}) = 0 := by
    intro x
    rw [Measure.map_apply (measurable_evalE e2) (measurable_prodMk_left hS)]
    convert h (a - x) using 2
    ext ω
    simp only [Set.mem_preimage, Set.mem_setOf_eq]
    constructor <;> intro hh <;> linarith
  simp only [h0, lintegral_zero]

theorem noAtoms_mul (e1 e2 : Expr) (hind : ExprIndep e1 e2) (h1 : ExprNoAtoms e1)
    (h2 : ExprNoAtoms e2) : ExprNoAtoms (.mul e1 e2) := by
  intro a
  have hS : MeasurableSet {p : ℝ × ℝ | p.1 * p.2 = a} :=
    measurableSet_eq_fun (measurable_fst.mul measurable_snd) measurable_const
  have := prob_pair (e1 := e1) (e2 := e2) hS
  simp only [Set.mem_setOf_eq] at this
  show PE {ω | evalE e1 ω * evalE e2 ω = a} = 0
  rw [this, map_pair_prod hind, Measure.prod_apply_symm hS]
  have hy0 : ∀ᵐ y ∂(PE.map (evalE e2)), y ≠ 0 := by
    rw [ae_iff]
    simp only [ne_eq, not_not]
    rw [Set.setOf_eq_eq_singleton,
      Measure.map_apply (measurable_evalE e2) (measurableSet_singleton 0)]
    exact h2 0
  refine (lintegral_congr_ae ?_).trans lintegral_zero
  filter_upwards [hy0] with y hy
  rw [Measure.map_apply (measurable_evalE e1) (measurable_prodMk_right hS)]
  convert h1 (a / y) using 2
  ext ω
  simp only [Set.mem_preimage, Set.mem_setOf_eq]
  exact (eq_div_iff hy).symm

/-- A finitely valued expression lies a.s. in a finite set. -/
theorem finite_values : ∀ e : Expr, e.isFiniteValued = true →
    ∃ F : Finset ℝ, ∀ᵐ ω ∂PE, evalE e ω ∈ F := by
  have unary : ∀ (e : Expr) (f : ℝ → ℝ), (∃ F : Finset ℝ, ∀ᵐ ω ∂PE, evalE e ω ∈ F) →
      ∃ F : Finset ℝ, ∀ᵐ ω ∂PE, f (evalE e ω) ∈ F := by
    rintro e f ⟨F, hF⟩
    exact ⟨F.image f, by filter_upwards [hF] with ω hω using Finset.mem_image_of_mem f hω⟩
  have binary : ∀ (e1 e2 : Expr) (f : ℝ → ℝ → ℝ), (∃ F : Finset ℝ, ∀ᵐ ω ∂PE, evalE e1 ω ∈ F) →
      (∃ F : Finset ℝ, ∀ᵐ ω ∂PE, evalE e2 ω ∈ F) →
      ∃ F : Finset ℝ, ∀ᵐ ω ∂PE, f (evalE e1 ω) (evalE e2 ω) ∈ F := by
    rintro e1 e2 f ⟨F1, h1⟩ ⟨F2, h2⟩
    refine ⟨(F1 ×ˢ F2).image fun p => f p.1 p.2, ?_⟩
    filter_upwards [h1, h2] with ω hω1 hω2
    exact Finset.mem_image.2 ⟨(evalE e1 ω, evalE e2 ω), Finset.mem_product.2 ⟨hω1, hω2⟩, rfl⟩
  intro e
  induction e with
  | draw i d =>
    intro h
    -- the values of the coordinate lie in a finite set under its law
    have hfin : ∃ F : Finset ℝ, pLaw d ((F : Set ℝ)ᶜ) = 0 := by
      cases d with
      | bernoulli p =>
        refine ⟨{0, 1}, ?_⟩
        unfold pLaw
        split_ifs
        · simp [Dist.law, bernoulliLaw, Measure.dirac_apply']
        · simp [Measure.dirac_apply']
      | categorical qs =>
        refine ⟨insert 0 ((Finset.range qs.length).image fun i : ℕ => (i : ℝ)), ?_⟩
        unfold pLaw
        split_ifs
        · show catLaw qs _ = 0
          rw [catLaw_apply]
          refine Finset.sum_eq_zero fun j hj => ?_
          have hmem : ((j : ℕ) : ℝ) ∉ ((insert 0 ((Finset.range qs.length).image
              fun i : ℕ => (i : ℝ)) : Finset ℝ) : Set ℝ)ᶜ := by
            simp only [Set.mem_compl_iff, not_not, Finset.coe_insert, Finset.coe_image,
              Set.mem_insert_iff, Set.mem_image, Finset.mem_coe]
            exact Or.inr ⟨j, hj, rfl⟩
          rw [Set.indicator_of_notMem hmem, mul_zero]
        · simp [Measure.dirac_apply']
      | _ => simp [Expr.isFiniteValued, Dist.isFiniteValued] at h
    obtain ⟨F, hF⟩ := hfin
    refine ⟨F, ?_⟩
    have hk := map_eval_PE (i, d)
    have hm : Measurable fun ω : Key → ℝ => ω (i, d) := measurable_pi_apply (i, d)
    rw [← hk, Measure.map_apply hm (Finset.measurableSet F).compl] at hF
    rw [ae_iff]
    convert hF using 2
    ext ω
    simp [evalE]
  | const c => intro _; exact ⟨{(c : ℝ)}, ae_of_all _ fun ω => by simp [evalE]⟩
  | add e1 e2 ih1 ih2 =>
    intro h; simp only [Expr.isFiniteValued, Bool.and_eq_true] at h
    exact binary e1 e2 (fun a b => a + b) (ih1 h.1) (ih2 h.2)
  | mul e1 e2 ih1 ih2 =>
    intro h; simp only [Expr.isFiniteValued, Bool.and_eq_true] at h
    exact binary e1 e2 (fun a b => a * b) (ih1 h.1) (ih2 h.2)
  | scale c e ih => intro h; exact unary e (fun x => (c : ℝ) * x) (ih h)
  | sqrtScale c e ih => intro h; exact unary e (fun x => Real.sqrt c * x) (ih h)
  | logistic e ih => intro h; exact unary e Real.sigmoid (ih h)
  | clip e a b ih => intro h; exact unary e (fun x => max (a : ℝ) (min (b : ℝ) x)) (ih h)
  | tanh e ih => intro h; exact unary e Real.tanh (ih h)
  | exp e ih => intro h; exact unary e Real.exp (ih h)
  | abs e ih => intro h; exact unary e (fun x => |x|) (ih h)
  | ncdf e ih => intro h; exact unary e (fun x => (gaussianReal 0 1 (Set.Iic x)).toReal) (ih h)
  | sin e ih => intro h; exact unary e Real.sin (ih h)
  | center e ih => intro h; exact unary e (fun x => x - ∫ ω', evalE e ω' ∂PE) (ih h)
  | ind e c _ =>
    intro _
    refine ⟨{0, 1}, ae_of_all _ fun ω => ?_⟩
    simp only [evalE]
    split_ifs <;> simp

theorem not_noAtoms_finite (e : Expr) (h : e.isFiniteValued = true) : ¬ ExprNoAtoms e := by
  intro hna
  obtain ⟨F, hF⟩ := finite_values e h
  have hc : PE {ω | evalE e ω ∉ F} = 0 := ae_iff.1 hF
  have hin : PE {ω | evalE e ω ∈ F} = 0 := by
    have : {ω | evalE e ω ∈ F} = ⋃ c ∈ (F : Set ℝ), {ω | evalE e ω = c} := by
      ext ω; simp
    rw [this]
    exact (measure_biUnion_null_iff F.countable_toSet).2 fun c _ => hna c
  have hu : (Set.univ : Set (Key → ℝ)) = {ω | evalE e ω ∈ F} ∪ {ω | evalE e ω ∉ F} := by
    ext ω; simp [em]
  have := measure_union_le (μ := PE) {ω | evalE e ω ∈ F} {ω | evalE e ω ∉ F}
  rw [← hu, measure_univ, hin, hc, add_zero] at this
  exact absurd this (by norm_num)

-- ---------------------------------------------------------------------------
-- Lipschitz continuity
-- ---------------------------------------------------------------------------

/-- `e` is an `L`-Lipschitz function of the values of `xs` for the sup norm. -/
def ExprLipschitz (e : Expr) (xs : List Expr) (L : ℚ) : Prop :=
  ∀ (ω ω' : Key → ℝ) (δ : ℝ), 0 ≤ δ → (∀ i < xs.length, |evalV xs ω i - evalV xs ω' i| ≤ δ) →
    |evalE e ω - evalE e ω'| ≤ L * δ

lemma abs_sigmoid_sub_le (a b : ℝ) : |Real.sigmoid a - Real.sigmoid b| ≤ |a - b| / 4 := by
  have hdiff : Differentiable ℝ Real.sigmoid := fun x => (Real.hasDerivAt_sigmoid x).differentiableAt
  have hbound : ∀ x, ‖deriv Real.sigmoid x‖₊ ≤ (1 / 4 : ℝ≥0) := by
    intro x
    rw [← NNReal.coe_le_coe, coe_nnnorm, Real.deriv_sigmoid, Real.norm_eq_abs]
    have h0 := Real.sigmoid_pos x
    have h1 := Real.sigmoid_lt_one x
    rw [abs_of_nonneg (mul_nonneg h0.le (by linarith))]
    push_cast
    nlinarith [sq_nonneg (Real.sigmoid x - 1 / 2)]
  have hl := (lipschitzWith_of_nnnorm_deriv_le hdiff hbound).dist_le_mul a b
  simp only [Real.dist_eq] at hl
  push_cast at hl
  linarith

lemma tanh_eq_sigmoid (x : ℝ) : Real.tanh x = 2 * Real.sigmoid (2 * x) - 1 := by
  rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq, Real.sigmoid_def]
  have hx : 0 < Real.exp x := Real.exp_pos x
  have h2 : Real.exp (-(2 * x)) = (Real.exp x)⁻¹ * (Real.exp x)⁻¹ := by
    rw [← Real.exp_neg, ← Real.exp_add]; ring_nf
  rw [h2, Real.exp_neg]
  field_simp
  ring

lemma abs_tanh_sub_le (a b : ℝ) : |Real.tanh a - Real.tanh b| ≤ |a - b| := by
  rw [tanh_eq_sigmoid, tanh_eq_sigmoid]
  have := abs_sigmoid_sub_le (2 * a) (2 * b)
  have e1 : 2 * Real.sigmoid (2 * a) - 1 - (2 * Real.sigmoid (2 * b) - 1) =
      2 * (Real.sigmoid (2 * a) - Real.sigmoid (2 * b)) := by ring
  have e2 : 2 * a - 2 * b = 2 * (a - b) := by ring
  rw [e1, abs_mul, abs_two]
  rw [e2, abs_mul, abs_two] at this
  linarith

lemma abs_clip_sub_le (a b x y : ℝ) : |max a (min b x) - max a (min b y)| ≤ |x - y| := by
  rw [max_comm a, max_comm a]
  refine (abs_max_sub_max_le_abs _ _ _).trans ?_
  refine (abs_min_sub_min_le_max _ _ _ _).trans ?_
  simp

lemma sqrt_le_lipFactor (c : ℚ) : Real.sqrt c ≤ ((if c ≤ 1 then 1 else c : ℚ) : ℝ) := by
  split_ifs with h
  · push_cast
    calc Real.sqrt c ≤ Real.sqrt 1 := Real.sqrt_le_sqrt (by exact_mod_cast h)
      _ = 1 := Real.sqrt_one
  · have hc : (1 : ℝ) < c := by exact_mod_cast not_le.1 h
    calc Real.sqrt c ≤ Real.sqrt ((c : ℝ) ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
      _ = c := Real.sqrt_sq (by linarith)

lemma abs_factor_cast (c : ℚ) : ((if c < 0 then -c else c : ℚ) : ℝ) = |(c : ℝ)| := by
  split_ifs with h
  · push_cast; rw [abs_of_neg (by exact_mod_cast h)]
  · rw [abs_of_nonneg (by exact_mod_cast not_lt.1 h)]

/-- The Lipschitz calculus is sound for the evaluation with holes. -/
theorem lip_evalH (xs : List Expr) (δ : ℝ) (z z' : ℕ → ℝ)
    (hz : ∀ i < xs.length, |z i - z' i| ≤ δ) (ρ ρ' : Key → ℝ) :
    ∀ (e : Expr) (l : ℚ), e.lipConst xs = some l →
      |evalH xs z e ρ - evalH xs z' e ρ'| ≤ (l : ℝ) * δ := by
  have hole : ∀ e (l : ℚ), e ∈ xs → (1 : ℚ) = l →
      |z (xs.idxOf e) - z' (xs.idxOf e)| ≤ (l : ℝ) * δ := by
    intro e l he hl
    subst hl
    rw [Rat.cast_one, one_mul]
    exact hz _ (List.idxOf_lt_length_iff.mpr he)
  intro e
  induction e with
  | draw i d =>
    intro l h
    by_cases hm : Expr.draw i d ∈ xs
    · simp only [Expr.lipConst, if_pos hm, Option.some.injEq] at h
      simp only [evalH, if_pos hm]; exact hole _ _ hm h
    · simp [Expr.lipConst, if_neg hm] at h
  | const c =>
    intro l h
    by_cases hm : Expr.const c ∈ xs
    · simp only [Expr.lipConst, if_pos hm, Option.some.injEq] at h
      simp only [evalH, if_pos hm]; exact hole _ _ hm h
    · simp only [Expr.lipConst, if_neg hm, Option.some.injEq] at h
      subst h
      simp [evalH, if_neg hm]
  | add e1 e2 ih1 ih2 =>
    intro l h
    by_cases hm : Expr.add e1 e2 ∈ xs
    · simp only [Expr.lipConst, if_pos hm, Option.some.injEq] at h
      simp only [evalH, if_pos hm]; exact hole _ _ hm h
    · simp only [Expr.lipConst, if_neg hm] at h
      simp only [evalH, if_neg hm]
      cases h1 : e1.lipConst xs with
      | none => simp [h1] at h
      | some l1 =>
        cases h2 : e2.lipConst xs with
        | none => simp [h1, h2] at h
        | some l2 =>
          simp only [h1, h2, Option.some.injEq] at h
          subst h
          have := abs_add_le (evalH xs z e1 ρ - evalH xs z' e1 ρ')
            (evalH xs z e2 ρ - evalH xs z' e2 ρ')
          have e' : evalH xs z e1 ρ + evalH xs z e2 ρ - (evalH xs z' e1 ρ' + evalH xs z' e2 ρ') =
              (evalH xs z e1 ρ - evalH xs z' e1 ρ') + (evalH xs z e2 ρ - evalH xs z' e2 ρ') := by
            ring
          rw [e']
          push_cast
          linarith [ih1 l1 h1, ih2 l2 h2]
  | scale c e1 ih =>
    intro l h
    by_cases hm : Expr.scale c e1 ∈ xs
    · simp only [Expr.lipConst, if_pos hm, Option.some.injEq] at h
      simp only [evalH, if_pos hm]; exact hole _ _ hm h
    · simp only [Expr.lipConst, if_neg hm] at h
      simp only [evalH, if_neg hm]
      cases h1 : e1.lipConst xs with
      | none => simp [h1] at h
      | some l1 =>
        simp only [h1, Option.map_some, Option.some.injEq] at h
        subst h
        rw [← mul_sub, abs_mul, Rat.cast_mul, abs_factor_cast, mul_assoc]
        exact mul_le_mul_of_nonneg_left (ih l1 h1) (abs_nonneg _)
  | mul e1 e2 _ _ =>
    intro l h
    by_cases hm : Expr.mul e1 e2 ∈ xs
    · simp only [Expr.lipConst, if_pos hm, Option.some.injEq] at h
      simp only [evalH, if_pos hm]; exact hole _ _ hm h
    · simp [Expr.lipConst, if_neg hm] at h
  | logistic e1 ih =>
    intro l h
    by_cases hm : Expr.logistic e1 ∈ xs
    · simp only [Expr.lipConst, if_pos hm, Option.some.injEq] at h
      simp only [evalH, if_pos hm]; exact hole _ _ hm h
    · simp only [Expr.lipConst, if_neg hm] at h
      simp only [evalH, if_neg hm]
      cases h1 : e1.lipConst xs with
      | none => simp [h1] at h
      | some l1 =>
        simp only [h1, Option.map_some, Option.some.injEq] at h
        subst h
        have := abs_sigmoid_sub_le (evalH xs z e1 ρ) (evalH xs z' e1 ρ')
        have := ih l1 h1
        push_cast
        linarith
  | clip e1 a b ih =>
    intro l h
    by_cases hm : Expr.clip e1 a b ∈ xs
    · simp only [Expr.lipConst, if_pos hm, Option.some.injEq] at h
      simp only [evalH, if_pos hm]; exact hole _ _ hm h
    · simp only [Expr.lipConst, if_neg hm] at h
      simp only [evalH, if_neg hm]
      exact (abs_clip_sub_le _ _ _ _).trans (ih l h)
  | tanh e1 ih =>
    intro l h
    by_cases hm : Expr.tanh e1 ∈ xs
    · simp only [Expr.lipConst, if_pos hm, Option.some.injEq] at h
      simp only [evalH, if_pos hm]; exact hole _ _ hm h
    · simp only [Expr.lipConst, if_neg hm] at h
      simp only [evalH, if_neg hm]
      exact (abs_tanh_sub_le _ _).trans (ih l h)
  | exp e1 _ =>
    intro l h
    by_cases hm : Expr.exp e1 ∈ xs
    · simp only [Expr.lipConst, if_pos hm, Option.some.injEq] at h
      simp only [evalH, if_pos hm]; exact hole _ _ hm h
    · simp [Expr.lipConst, if_neg hm] at h
  | sqrtScale c e1 ih =>
    intro l h
    by_cases hm : Expr.sqrtScale c e1 ∈ xs
    · simp only [Expr.lipConst, if_pos hm, Option.some.injEq] at h
      simp only [evalH, if_pos hm]; exact hole _ _ hm h
    · simp only [Expr.lipConst, if_neg hm] at h
      simp only [evalH, if_neg hm]
      cases h1 : e1.lipConst xs with
      | none => simp [h1] at h
      | some l1 =>
        simp only [h1, Option.map_some, Option.some.injEq] at h
        subst h
        have hl := ih l1 h1
        rw [← mul_sub, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), Rat.cast_mul, mul_assoc]
        refine (mul_le_mul_of_nonneg_left hl (Real.sqrt_nonneg _)).trans ?_
        exact mul_le_mul_of_nonneg_right (sqrt_le_lipFactor c) ((abs_nonneg _).trans hl)
  | abs e1 ih =>
    intro l h
    by_cases hm : Expr.abs e1 ∈ xs
    · simp only [Expr.lipConst, if_pos hm, Option.some.injEq] at h
      simp only [evalH, if_pos hm]; exact hole _ _ hm h
    · simp only [Expr.lipConst, if_neg hm] at h
      simp only [evalH, if_neg hm]
      exact (abs_abs_sub_abs_le_abs_sub _ _).trans (ih l h)
  | ncdf e1 _ =>
    intro l h
    by_cases hm : Expr.ncdf e1 ∈ xs
    · simp only [Expr.lipConst, if_pos hm, Option.some.injEq] at h
      simp only [evalH, if_pos hm]; exact hole _ _ hm h
    · simp [Expr.lipConst, if_neg hm] at h
  | sin e1 ih =>
    intro l h
    by_cases hm : Expr.sin e1 ∈ xs
    · simp only [Expr.lipConst, if_pos hm, Option.some.injEq] at h
      simp only [evalH, if_pos hm]; exact hole _ _ hm h
    · simp only [Expr.lipConst, if_neg hm] at h
      simp only [evalH, if_neg hm]
      exact (Real.abs_sin_sub_sin_le _ _).trans (ih l h)
  | ind e1 c _ =>
    intro l h
    by_cases hm : Expr.ind e1 c ∈ xs
    · simp only [Expr.lipConst, if_pos hm, Option.some.injEq] at h
      simp only [evalH, if_pos hm]; exact hole _ _ hm h
    · simp [Expr.lipConst, if_neg hm] at h
  | center e1 ih =>
    intro l h
    by_cases hm : Expr.center e1 ∈ xs
    · simp only [Expr.lipConst, if_pos hm, Option.some.injEq] at h
      simp only [evalH, if_pos hm]; exact hole _ _ hm h
    · simp only [Expr.lipConst, if_neg hm] at h
      simp only [evalH, if_neg hm]
      rw [sub_sub_sub_cancel_right]
      exact ih l h

theorem lipschitz_of_lip (e : Expr) (xs : List Expr) (l L : ℚ) (h : e.lipConst xs = some l)
    (hlL : l ≤ L) : ExprLipschitz e xs L := by
  intro ω ω' δ hδ hx
  rw [← evalH_evalV xs ω e, ← evalH_evalV xs ω' e]
  exact (lip_evalH xs δ _ _ hx ω ω' e l h).trans
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hlL) hδ)

end DGPType.Model
