import DGPType.Model.ExprLaws
import DGPType.Model.MomentLaws
import DGPType.Checker
import DGPType.Model.RegAffIndep

/-!
# Tier 2 (t2glm): population GLM coefficients for bounded regressors

`glmVec n fam xs β₀ β` generates `n` i.i.d. rows `(x, y)` with `x = (x_1,…,x_K)` the values of the
expressions `xs` and, given `x`, `y ~ fam(η)` with `η = β₀ + Σ β_k x_k` (binomial-logit,
Poisson-log, NB2-log with dispersion `θ`; NB2 is realised as a Poisson–Gamma mixture with a latent
rate-1 Gamma(θ) coordinate `g`, `y | x,g ~ Poisson(exp η · g/θ)`).

`DgpGlmCoef (.glmVec ..) "glm_coef" j v` states that the **population** estimating equation
`E[x̃ · w(η_b) · (y − μ(η_b))] = 0` (with `x̃ = (1,x)`, `μ` the inverse link and `w` the GLM weight,
`w = 1` for the canonical-link families and `1/(1+e^η/θ)` for NB2) has all score integrands
integrable, a unique root `b*`, and `b*_j = v`.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Nat

namespace DGPType.Model

/-- Poisson law on `ℝ` with rate `r` (a negative rate is clamped to `0`). -/
noncomputable def poisLaw (r : ℝ) : Measure ℝ :=
  (poissonMeasure r.toNNReal).map (Nat.cast : ℕ → ℝ)

instance (r : ℝ) : IsProbabilityMeasure (poisLaw r) := by
  unfold poisLaw; infer_instance

lemma poisson_hasSum_mean (r : ℝ≥0) :
    HasSum (fun n : ℕ => Real.exp (-(r:ℝ)) * (r:ℝ) ^ n / (n ! : ℝ) * (n : ℝ)) r := by
  rw [← hasSum_nat_add_iff' 1]
  have h := (hasSum_one_poissonMeasure r).mul_left (r : ℝ)
  simp only [Finset.sum_range_one, Nat.cast_zero, mul_zero, sub_zero]
  convert h using 1
  · funext n
    rw [Nat.factorial_succ]
    push_cast
    field_simp
    ring
  · simp

lemma integrable_id_poisLaw (r : ℝ) : Integrable (fun y : ℝ => y) (poisLaw r) := by
  unfold poisLaw
  rw [integrable_map_measure (by exact measurable_id.aestronglyMeasurable)
    (Measurable.of_discrete).aemeasurable, integrable_poissonMeasure_iff]
  simpa [Function.comp, Real.norm_eq_abs, abs_of_nonneg, Nat.cast_nonneg] using
    (poisson_hasSum_mean r.toNNReal).summable

lemma integral_id_poisLaw (r : ℝ) : ∫ y, y ∂poisLaw r = max r 0 := by
  have hint : Integrable (fun n : ℕ => (n : ℝ)) (poissonMeasure r.toNNReal) := by
    rw [integrable_poissonMeasure_iff]
    simpa [Function.comp, Real.norm_eq_abs, abs_of_nonneg, Nat.cast_nonneg] using
      (poisson_hasSum_mean r.toNNReal).summable
  unfold poisLaw
  rw [integral_map (f := fun y : ℝ => y) (Measurable.of_discrete).aemeasurable
    measurable_id.aestronglyMeasurable, integral_poissonMeasure' hint]
  have := (poisson_hasSum_mean r.toNNReal).tsum_eq
  simpa [smul_eq_mul, Real.coe_toNNReal'] using this

lemma ae_nonneg_poisLaw (r : ℝ) : ∀ᵐ y ∂poisLaw r, 0 ≤ y := by
  unfold poisLaw
  rw [ae_map_iff (Measurable.of_discrete).aemeasurable measurableSet_Ici]
  exact Eventually.of_forall fun n => Nat.cast_nonneg n

lemma measurable_poisLaw : Measurable poisLaw := by
  classical
  refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
  have hpre : MeasurableSet ((Nat.cast : ℕ → ℝ) ⁻¹' s) := MeasurableSet.of_discrete
  have key : ∀ r : ℝ, poisLaw r s = ∑' n : ℕ,
      (if (n : ℝ) ∈ s then ENNReal.ofReal (Real.exp (-(max r 0)) * (max r 0) ^ n / (n ! : ℝ))
        else 0) := by
    intro r
    unfold poisLaw
    rw [Measure.map_apply Measurable.of_discrete hs, poissonMeasure,
      Measure.sum_apply _ hpre]
    refine tsum_congr fun n => ?_
    simp only [Measure.smul_apply, smul_eq_mul, Real.coe_toNNReal', Measure.dirac_apply' _ hpre]
    by_cases hn : (n : ℝ) ∈ s
    · simp [hn]
    · simp [hn]
  simp_rw [key]
  have hm : ∀ n : ℕ, Measurable (fun r : ℝ =>
      (if (n : ℝ) ∈ s then ENNReal.ofReal (Real.exp (-(max r 0)) * (max r 0) ^ n / (n ! : ℝ))
        else 0)) := by
    intro n
    by_cases hn : (n : ℝ) ∈ s
    · simp only [hn, if_true]
      exact ENNReal.measurable_ofReal.comp (by fun_prop)
    · simp only [hn, if_false]; exact measurable_const
  simp_rw [ENNReal.tsum_eq_iSup_sum]
  exact Measurable.iSup fun t => Finset.measurable_sum t fun n _ => hm n

-- ---------------------------------------------------------------------------
-- Bernoulli
-- ---------------------------------------------------------------------------

lemma measurable_bernoulliLaw : Measurable bernoulliLaw := by
  refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
  have key : ∀ p : ℝ, bernoulliLaw p s =
      ENNReal.ofReal (1 - p) * s.indicator 1 0 + ENNReal.ofReal p * s.indicator 1 1 := by
    intro p
    simp [bernoulliLaw, Measure.dirac_apply' _ hs]
  simp_rw [key]
  exact ((ENNReal.measurable_ofReal.comp (measurable_const.sub measurable_id)).mul
    measurable_const).add ((ENNReal.measurable_ofReal.comp measurable_id).mul measurable_const)

lemma integrable_id_bernoulliLaw {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) :
    Integrable (fun y : ℝ => y) (bernoulliLaw p) := by
  have i0 : Integrable (fun x : ℝ => x) (ENNReal.ofReal (1 - p) • Measure.dirac (0 : ℝ)) :=
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  have i1 : Integrable (fun x : ℝ => x) (ENNReal.ofReal p • Measure.dirac (1 : ℝ)) :=
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  exact i0.add_measure i1

lemma integral_id_bernoulliLaw {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) :
    ∫ y, y ∂bernoulliLaw p = p := by
  have i0 : Integrable (fun x : ℝ => x) (ENNReal.ofReal (1 - p) • Measure.dirac (0 : ℝ)) :=
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  have i1 : Integrable (fun x : ℝ => x) (ENNReal.ofReal p • Measure.dirac (1 : ℝ)) :=
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  simp only [bernoulliLaw]
  rw [integral_add_measure i0 i1, integral_smul_measure, integral_smul_measure,
    integral_dirac, integral_dirac]
  simp [ENNReal.toReal_ofReal h0]

lemma ae_nonneg_bernoulliLaw {p : ℝ} : ∀ᵐ y ∂bernoulliLaw p, 0 ≤ y := by
  simp only [bernoulliLaw, ae_add_measure_iff]
  exact ⟨Measure.ae_smul_measure ((ae_dirac_iff measurableSet_Ici).2 (by norm_num)) _,
    Measure.ae_smul_measure ((ae_dirac_iff measurableSet_Ici).2 (by norm_num)) _⟩

-- ---------------------------------------------------------------------------
-- Gamma
-- ---------------------------------------------------------------------------

lemma ae_nonneg_gamma {k : ℝ} : ∀ᵐ x ∂gammaMeasure k 1, 0 ≤ x := by
  have hnull : gammaMeasure k 1 (Iio 0) = 0 := by
    unfold gammaMeasure
    rw [withDensity_apply _ measurableSet_Iio]
    exact lintegral_gammaPDF_of_nonpos le_rfl
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 hnull] with x hx using not_lt.1 hx

lemma integrable_id_gamma {k : ℝ} (hk : 0 < k) : Integrable (fun x : ℝ => x) (gammaMeasure k 1) :=
  by
  have h : MemLp id 1 (gammaMeasure k 1) := by simpa using memLp_id_gammaMeasure hk 1
  exact memLp_one_iff_integrable.1 h

-- ---------------------------------------------------------------------------
-- Family data
-- ---------------------------------------------------------------------------

/-- Mean link `μ(η) = E[y | η]`: logistic for the binomial family, exponential otherwise. -/
noncomputable def glmMu : GlmFamily → ℝ → ℝ
  | .binomialLogit => Real.sigmoid
  | .poissonLog => Real.exp
  | .nb2Log _ => Real.exp

/-- Score weight `w(η)`: `1` for the canonical links (binomial-logit, Poisson-log) and
`1 / (1 + e^η / θ)` for NB2-log (score of the NB2 log-likelihood with known `θ`). -/
noncomputable def glmWt : GlmFamily → ℝ → ℝ
  | .binomialLogit => fun _ => 1
  | .poissonLog => fun _ => 1
  | .nb2Log θ => fun η => 1 / (1 + Real.exp η / ((θ : ℚ) : ℝ))

/-- Law of the latent mixing variable: a point mass at `1` (no mixing) for binomial / Poisson,
`Gamma(shape θ, rate 1)` for NB2 (the rate-`θ` Gamma variable `G` of the mixture is `G' / θ`). -/
noncomputable def glmMix : GlmFamily → Measure ℝ
  | .binomialLogit => Measure.dirac 1
  | .poissonLog => Measure.dirac 1
  | .nb2Log θ => gammaMeasure ((θ : ℚ) : ℝ) 1

/-- Conditional law of the response `y` given the linear predictor `η` and the latent mixing
variable `g`: `Bernoulli(σ(η))`, `Poisson(e^η)`, or `Poisson(e^η g / θ)` (NB2 mixture). -/
noncomputable def glmResp : GlmFamily → ℝ → ℝ → Measure ℝ
  | .binomialLogit, η, _ => bernoulliLaw (Real.sigmoid η)
  | .poissonLog, η, g => poisLaw (Real.exp η * g)
  | .nb2Log θ, η, g => poisLaw (Real.exp η * g / ((θ : ℚ) : ℝ))

/-- Conditional mean of the response given `(η, g)`. -/
noncomputable def glmMean : GlmFamily → ℝ → ℝ → ℝ
  | .binomialLogit, η, _ => Real.sigmoid η
  | .poissonLog, η, g => max (Real.exp η * g) 0
  | .nb2Log θ, η, g => max (Real.exp η * g / ((θ : ℚ) : ℝ)) 0

instance (fam : GlmFamily) (η g : ℝ) : IsProbabilityMeasure (glmResp fam η g) := by
  cases fam with
  | binomialLogit =>
    simp only [glmResp]
    have h0 := Real.sigmoid_nonneg η
    have h1 := Real.sigmoid_le_one η
    constructor
    have : ENNReal.ofReal (1 - Real.sigmoid η) + ENNReal.ofReal (Real.sigmoid η) = 1 := by
      rw [← ENNReal.ofReal_add (by linarith) h0]; simp
    simpa [bernoulliLaw] using this
  | poissonLog => simp only [glmResp]; infer_instance
  | nb2Log θ => simp only [glmResp]; infer_instance

lemma glmResp_int (fam : GlmFamily) (η g : ℝ) : Integrable (fun y : ℝ => y) (glmResp fam η g) := by
  cases fam with
  | binomialLogit =>
    exact integrable_id_bernoulliLaw (Real.sigmoid_nonneg η) (Real.sigmoid_le_one η)
  | poissonLog => exact integrable_id_poisLaw _
  | nb2Log θ => exact integrable_id_poisLaw _

lemma glmResp_integral (fam : GlmFamily) (η g : ℝ) :
    ∫ y, y ∂glmResp fam η g = glmMean fam η g := by
  cases fam with
  | binomialLogit =>
    exact integral_id_bernoulliLaw (Real.sigmoid_nonneg η) (Real.sigmoid_le_one η)
  | poissonLog => exact integral_id_poisLaw _
  | nb2Log θ => exact integral_id_poisLaw _

lemma glmResp_nonneg (fam : GlmFamily) (η g : ℝ) : ∀ᵐ y ∂glmResp fam η g, 0 ≤ y := by
  cases fam with
  | binomialLogit => exact ae_nonneg_bernoulliLaw
  | poissonLog => exact ae_nonneg_poisLaw _
  | nb2Log θ => exact ae_nonneg_poisLaw _

lemma measurable_glmResp (fam : GlmFamily) :
    Measurable (fun q : ℝ × ℝ => glmResp fam q.1 q.2) := by
  cases fam with
  | binomialLogit =>
    exact measurable_bernoulliLaw.comp (continuous_sigmoid.measurable.comp measurable_fst)
  | poissonLog =>
    exact measurable_poisLaw.comp
      ((Real.continuous_exp.measurable.comp measurable_fst).mul measurable_snd)
  | nb2Log θ =>
    exact measurable_poisLaw.comp
      (((Real.continuous_exp.measurable.comp measurable_fst).mul measurable_snd).div_const _)

lemma measurable_glmMean (fam : GlmFamily) :
    Measurable (fun q : ℝ × ℝ => glmMean fam q.1 q.2) := by
  cases fam with
  | binomialLogit =>
    exact continuous_sigmoid.measurable.comp measurable_fst
  | poissonLog =>
    exact (((Real.continuous_exp.measurable.comp measurable_fst).mul measurable_snd)).max
      measurable_const
  | nb2Log θ =>
    exact (((Real.continuous_exp.measurable.comp measurable_fst).mul measurable_snd).div_const _).max
      measurable_const

lemma glmValid_pos {θ : ℚ} (h : (GlmFamily.nb2Log θ).valid = true) : (0 : ℝ) < ((θ : ℚ) : ℝ) := by
  simp only [GlmFamily.valid, decide_eq_true_eq] at h
  exact_mod_cast h

lemma glmMix_prob (fam : GlmFamily) (h : fam.valid = true) : IsProbabilityMeasure (glmMix fam) := by
  cases fam with
  | binomialLogit => simp only [glmMix]; infer_instance
  | poissonLog => simp only [glmMix]; infer_instance
  | nb2Log θ =>
    simp only [glmMix]
    exact isProbabilityMeasure_gammaMeasure (glmValid_pos h) one_pos

lemma glmMix_int (fam : GlmFamily) (h : fam.valid = true) :
    Integrable (fun g : ℝ => g) (glmMix fam) := by
  cases fam with
  | binomialLogit => simp only [glmMix]; exact integrable_dirac (by simp)
  | poissonLog => simp only [glmMix]; exact integrable_dirac (by simp)
  | nb2Log θ => simp only [glmMix]; exact integrable_id_gamma (glmValid_pos h)

lemma glmMean_mix (fam : GlmFamily) (h : fam.valid = true) (η : ℝ) :
    Integrable (glmMean fam η) (glmMix fam) ∧
      ∫ g, glmMean fam η g ∂glmMix fam = glmMu fam η := by
  cases fam with
  | binomialLogit =>
    simp only [glmMix, glmMean, glmMu]
    exact ⟨integrable_const _, by simp⟩
  | poissonLog =>
    simp only [glmMix, glmMean, glmMu]
    refine ⟨integrable_dirac (by simp), ?_⟩
    rw [integral_dirac]
    simp [(Real.exp_pos η).le]
  | nb2Log θ =>
    have hθ := glmValid_pos h
    have hae : (fun g : ℝ => Real.exp η / ((θ : ℚ) : ℝ) * g) =ᵐ[glmMix (.nb2Log θ)]
        glmMean (.nb2Log θ) η := by
      filter_upwards [ae_nonneg_gamma (k := ((θ : ℚ) : ℝ))] with g hg
      simp only [glmMean]
      rw [max_eq_left (by positivity)]
      ring
    have hI : Integrable (fun g : ℝ => Real.exp η / ((θ : ℚ) : ℝ) * g) (glmMix (.nb2Log θ)) :=
      (integrable_id_gamma hθ).const_mul _
    refine ⟨hI.congr hae, ?_⟩
    rw [← integral_congr_ae hae]
    simp only [glmMix, glmMu]
    rw [integral_const_mul, integral_id_gammaMeasure hθ]
    field_simp

lemma glmMean_bound (fam : GlmFamily) (h : fam.valid = true) (M : ℝ) :
    ∃ C : ℝ, ∀ᵐ g ∂glmMix fam, ∀ η : ℝ, |η| ≤ M → |glmMean fam η g| ≤ C * (1 + |g|) := by
  cases fam with
  | binomialLogit =>
    refine ⟨1, Eventually.of_forall fun g η _ => ?_⟩
    simp only [glmMean]
    rw [abs_of_nonneg (Real.sigmoid_nonneg η)]
    nlinarith [Real.sigmoid_le_one η, abs_nonneg g]
  | poissonLog =>
    refine ⟨Real.exp M, ?_⟩
    have h1 : ∀ᵐ g ∂glmMix .poissonLog, g = 1 := by
      simp only [glmMix]; exact (ae_dirac_iff (measurableSet_singleton (1 : ℝ))).2 rfl
    filter_upwards [h1] with g hg η hη
    subst hg
    simp only [glmMean, mul_one]
    rw [max_eq_left (Real.exp_pos η).le, abs_of_pos (Real.exp_pos η)]
    have := Real.exp_le_exp.2 (abs_le.1 hη).2
    simp only [abs_one]
    linarith [Real.exp_pos M]
  | nb2Log θ =>
    have hθ := glmValid_pos h
    refine ⟨Real.exp M / ((θ : ℚ) : ℝ), ?_⟩
    filter_upwards [ae_nonneg_gamma (k := ((θ : ℚ) : ℝ))] with g hg η hη
    simp only [glmMean]
    have h1 : 0 ≤ Real.exp η * g / ((θ : ℚ) : ℝ) := by positivity
    rw [max_eq_left h1, abs_of_nonneg h1, abs_of_nonneg hg]
    have := Real.exp_le_exp.2 (abs_le.1 hη).2
    rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right hθ]
    nlinarith [mul_le_mul_of_nonneg_right this hg, (Real.exp_pos M).le]

-- ---------------------------------------------------------------------------
-- The row law of a GLM
-- ---------------------------------------------------------------------------

/-- Regressor vector `(1, x_1, …, x_K)` of a draw environment. -/
noncomputable def glmX (xs : List Expr) (ω : Key → ℝ) : Fin (xs.length + 1) → ℝ :=
  Fin.cons (1 : ℝ) (fun k : Fin xs.length => evalE (xs.get k) ω)

/-- Linear predictor `η_b(ω) = b₀ + Σ_k b_k x_k(ω)`. -/
noncomputable def glmEta (xs : List Expr) (b : Fin (xs.length + 1) → ℝ) (ω : Key → ℝ) : ℝ :=
  ∑ i, b i * glmX xs ω i

lemma measurable_glmX (xs : List Expr) (i : Fin (xs.length + 1)) :
    Measurable (fun ω => glmX xs ω i) := by
  induction i using Fin.cases with
  | zero => simp only [glmX, Fin.cons_zero]; exact measurable_const
  | succ k => simp only [glmX, Fin.cons_succ]; exact measurable_evalE _

lemma measurable_glmEta (xs : List Expr) (b : Fin (xs.length + 1) → ℝ) :
    Measurable (glmEta xs b) :=
  Finset.measurable_sum _ fun i _ => measurable_const.mul (measurable_glmX xs i)

/-- Response kernel `(η, g) ↦ glmResp fam η g`. -/
noncomputable def glmRespKernel (fam : GlmFamily) : Kernel (ℝ × ℝ) ℝ :=
  ⟨fun q => glmResp fam q.1 q.2, measurable_glmResp fam⟩

instance (fam : GlmFamily) : IsMarkovKernel (glmRespKernel fam) :=
  ⟨fun q => (inferInstance : IsProbabilityMeasure (glmResp fam q.1 q.2))⟩

/-- Response kernel of the row `(ω, g)` for the true coefficient vector `β`. -/
noncomputable def glmRowKernel (fam : GlmFamily) (xs : List Expr)
    (β : Fin (xs.length + 1) → ℝ) : Kernel ((Key → ℝ) × ℝ) ℝ :=
  (glmRespKernel fam).comap (fun p => (glmEta xs β p.1, p.2))
    (((measurable_glmEta xs β).comp measurable_fst).prodMk measurable_snd)

instance (fam : GlmFamily) (xs : List Expr) (β : Fin (xs.length + 1) → ℝ) :
    IsMarkovKernel (glmRowKernel fam xs β) := by
  unfold glmRowKernel; infer_instance

lemma glmRowKernel_apply (fam : GlmFamily) (xs : List Expr) (β : Fin (xs.length + 1) → ℝ)
    (p : (Key → ℝ) × ℝ) : glmRowKernel fam xs β p = glmResp fam (glmEta xs β p.1) p.2 := rfl

/-- Joint law of the covariate environment `ω` and the latent mixing variable `g`. -/
noncomputable def glmBase (fam : GlmFamily) : Measure ((Key → ℝ) × ℝ) := PE.prod (glmMix fam)

/-- Law of one row `((ω, g), y)`: `(ω, g) ~ PE ⊗ mix` and `y | (ω, g) ~ glmResp fam (η_β ω) g`. -/
noncomputable def glmRow (fam : GlmFamily) (xs : List Expr) (β : Fin (xs.length + 1) → ℝ) :
    Measure (((Key → ℝ) × ℝ) × ℝ) := glmBase fam ⊗ₘ glmRowKernel fam xs β



-- ---------------------------------------------------------------------------
-- Tower property for the score integrands
-- ---------------------------------------------------------------------------

section Tower

variable (fam : GlmFamily) (xs : List Expr) (β : Fin (xs.length + 1) → ℝ)

lemma ae_row_of_ae (hv : fam.valid = true) (P : (Key → ℝ) → Prop)
    (hP : MeasurableSet {ω | P ω}) (h : ∀ᵐ ω ∂PE, P ω) :
    ∀ᵐ q ∂glmRow fam xs β, P q.1.1 := by
  haveI := glmMix_prob fam hv
  have h1 : ∀ᵐ p ∂glmBase fam, P p.1 :=
    (Measure.quasiMeasurePreserving_fst (μ := PE) (ν := glmMix fam)).ae h
  exact Measure.ae_compProd_of_ae_fst (glmRowKernel fam xs β)
    (p := fun p : (Key → ℝ) × ℝ => P p.1) (hP.preimage measurable_fst) h1

lemma integrable_dom (hv : fam.valid = true) (C : ℝ) :
    Integrable (fun p : (Key → ℝ) × ℝ => C * (1 + |p.2|)) (glmBase fam) := by
  haveI := glmMix_prob fam hv
  haveI : IsProbabilityMeasure (glmBase fam) := by unfold glmBase; infer_instance
  refine Integrable.const_mul ?_ C
  exact (integrable_const (1 : ℝ)).add ((glmMix_int fam hv).abs.comp_snd PE)

lemma glmRow_int_y (hv : fam.valid = true) (M : ℝ) (hM : ∀ᵐ ω ∂PE, |glmEta xs β ω| ≤ M) :
    Integrable (fun q : ((Key → ℝ) × ℝ) × ℝ => q.2) (glmRow fam xs β) := by
  haveI := glmMix_prob fam hv
  haveI : IsProbabilityMeasure (glmBase fam) := by unfold glmBase; infer_instance
  obtain ⟨C, hC⟩ := glmMean_bound fam hv M
  have hmeas : Measurable (fun p : (Key → ℝ) × ℝ => glmMean fam (glmEta xs β p.1) p.2) :=
    (measurable_glmMean fam).comp
      (((measurable_glmEta xs β).comp measurable_fst).prodMk measurable_snd)
  have hbound : ∀ᵐ p ∂(glmBase fam),
      ‖glmMean fam (glmEta xs β p.1) p.2‖ ≤ C * (1 + |p.2|) := by
    have h1 : ∀ᵐ p ∂(glmBase fam), |glmEta xs β p.1| ≤ M :=
      (Measure.quasiMeasurePreserving_fst (μ := PE) (ν := glmMix fam)).ae hM
    have h2 : ∀ᵐ p ∂(glmBase fam),
        ∀ η : ℝ, |η| ≤ M → |glmMean fam η p.2| ≤ C * (1 + |p.2|) :=
      (Measure.quasiMeasurePreserving_snd (μ := PE) (ν := glmMix fam)).ae hC
    filter_upwards [h1, h2] with p h1p h2p
    rw [Real.norm_eq_abs]; exact h2p _ h1p
  unfold glmRow
  rw [Measure.integrable_compProd_iff measurable_snd.aestronglyMeasurable]
  refine ⟨Eventually.of_forall fun p => ?_, ?_⟩
  · exact glmResp_int fam (glmEta xs β p.1) p.2
  · have hEq : (fun p : (Key → ℝ) × ℝ => ∫ y, ‖(p, y).2‖ ∂(glmRowKernel fam xs β p)) =
        fun p => glmMean fam (glmEta xs β p.1) p.2 := by
      funext p
      rw [glmRowKernel_apply, ← glmResp_integral fam]
      refine integral_congr_ae ?_
      filter_upwards [glmResp_nonneg fam (glmEta xs β p.1) p.2] with y hy
      rw [Real.norm_eq_abs, abs_of_nonneg hy]
    rw [hEq]
    exact Integrable.mono' (integrable_dom fam hv C) hmeas.aestronglyMeasurable hbound

lemma glmRow_tower (hv : fam.valid = true) (M : ℝ) (hM : ∀ᵐ ω ∂PE, |glmEta xs β ω| ≤ M)
    (A c : (Key → ℝ) → ℝ) (hA : Measurable A) (hc : Measurable c) (CA Cc : ℝ)
    (hAb : ∀ᵐ ω ∂PE, |A ω| ≤ CA) (hcb : ∀ᵐ ω ∂PE, |c ω| ≤ Cc) :
    Integrable (fun q : ((Key → ℝ) × ℝ) × ℝ => A q.1.1 * (q.2 - c q.1.1)) (glmRow fam xs β) ∧
    ∫ q, A q.1.1 * (q.2 - c q.1.1) ∂glmRow fam xs β =
      ∫ ω, A ω * (glmMu fam (glmEta xs β ω) - c ω) ∂PE := by
  haveI := glmMix_prob fam hv
  haveI : IsProbabilityMeasure (glmBase fam) := by unfold glmBase; infer_instance
  haveI : IsProbabilityMeasure (glmRow fam xs β) := by unfold glmRow; infer_instance
  have hy := glmRow_int_y fam xs β hv M hM
  have hmA : Measurable (fun q : ((Key → ℝ) × ℝ) × ℝ => A q.1.1) :=
    hA.comp (measurable_fst.comp measurable_fst)
  have hmc : Measurable (fun q : ((Key → ℝ) × ℝ) × ℝ => c q.1.1) :=
    hc.comp (measurable_fst.comp measurable_fst)
  have hAbr : ∀ᵐ q ∂glmRow fam xs β, ‖A q.1.1‖ ≤ CA := by
    have := ae_row_of_ae fam xs β hv (fun ω => |A ω| ≤ CA)
      (measurableSet_le hA.abs measurable_const) hAb
    simpa [Real.norm_eq_abs] using this
  have hcbr : ∀ᵐ q ∂glmRow fam xs β, ‖c q.1.1‖ ≤ Cc := by
    have := ae_row_of_ae fam xs β hv (fun ω => |c ω| ≤ Cc)
      (measurableSet_le hc.abs measurable_const) hcb
    simpa [Real.norm_eq_abs] using this
  have hcI : Integrable (fun q : ((Key → ℝ) × ℝ) × ℝ => c q.1.1) (glmRow fam xs β) :=
    Integrable.of_bound hmc.aestronglyMeasurable Cc hcbr
  have hF : Integrable (fun q : ((Key → ℝ) × ℝ) × ℝ => A q.1.1 * (q.2 - c q.1.1))
      (glmRow fam xs β) :=
    (hy.sub hcI).bdd_mul hmA.aestronglyMeasurable hAbr
  refine ⟨hF, ?_⟩
  -- integrability of the conditional integrand over the base
  obtain ⟨C, hC⟩ := glmMean_bound fam hv M
  have hCA : 0 ≤ CA := by
    obtain ⟨ω, hω⟩ := hAb.exists
    exact (abs_nonneg _).trans hω
  have hG : Integrable (fun p : (Key → ℝ) × ℝ =>
      A p.1 * (glmMean fam (glmEta xs β p.1) p.2 - c p.1)) (glmBase fam) := by
    have hmeas : Measurable (fun p : (Key → ℝ) × ℝ =>
        A p.1 * (glmMean fam (glmEta xs β p.1) p.2 - c p.1)) :=
      (hA.comp measurable_fst).mul (((measurable_glmMean fam).comp
        (((measurable_glmEta xs β).comp measurable_fst).prodMk measurable_snd)).sub
          (hc.comp measurable_fst))
    refine Integrable.mono' (g := fun p : (Key → ℝ) × ℝ => CA * (C * (1 + |p.2|) + Cc))
      (((integrable_dom fam hv C).add (integrable_const Cc)).const_mul CA)
      hmeas.aestronglyMeasurable ?_
    have h1 : ∀ᵐ p ∂(glmBase fam), |glmEta xs β p.1| ≤ M :=
      (Measure.quasiMeasurePreserving_fst (μ := PE) (ν := glmMix fam)).ae hM
    have h2 : ∀ᵐ p ∂(glmBase fam),
        ∀ η : ℝ, |η| ≤ M → |glmMean fam η p.2| ≤ C * (1 + |p.2|) :=
      (Measure.quasiMeasurePreserving_snd (μ := PE) (ν := glmMix fam)).ae hC
    have h3 : ∀ᵐ p ∂(glmBase fam), |A p.1| ≤ CA :=
      (Measure.quasiMeasurePreserving_fst (μ := PE) (ν := glmMix fam)).ae hAb
    have h4 : ∀ᵐ p ∂(glmBase fam), |c p.1| ≤ Cc :=
      (Measure.quasiMeasurePreserving_fst (μ := PE) (ν := glmMix fam)).ae hcb
    filter_upwards [h1, h2, h3, h4] with p h1p h2p h3p h4p
    rw [Real.norm_eq_abs, abs_mul]
    have h5 : |glmMean fam (glmEta xs β p.1) p.2 - c p.1| ≤ C * (1 + |p.2|) + Cc :=
      (abs_sub _ _).trans (add_le_add (h2p _ h1p) h4p)
    exact mul_le_mul h3p h5 (abs_nonneg _) hCA
  unfold glmRow
  rw [Measure.integral_compProd hF]
  have inner : ∀ p : (Key → ℝ) × ℝ,
      ∫ y, A p.1 * (y - c p.1) ∂(glmRowKernel fam xs β p) =
        A p.1 * (glmMean fam (glmEta xs β p.1) p.2 - c p.1) := by
    intro p
    rw [integral_const_mul, glmRowKernel_apply,
      integral_sub (glmResp_int fam _ _) (integrable_const _), glmResp_integral]
    simp
  simp_rw [inner]
  unfold glmBase
  rw [integral_prod _ (by simpa [glmBase] using hG)]
  refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
  obtain ⟨hI, hE⟩ := glmMean_mix fam hv (glmEta xs β ω)
  simp only
  rw [integral_const_mul, integral_sub hI (integrable_const _), hE]
  simp

end Tower


-- ---------------------------------------------------------------------------
-- Links, weights and bounds
-- ---------------------------------------------------------------------------

lemma glmWt_pos (fam : GlmFamily) (h : fam.valid = true) (η : ℝ) : 0 < glmWt fam η := by
  cases fam with
  | binomialLogit => simp [glmWt]
  | poissonLog => simp [glmWt]
  | nb2Log θ =>
    have hθ := glmValid_pos h
    simp only [glmWt]
    positivity

lemma glmWt_le_one (fam : GlmFamily) (h : fam.valid = true) (η : ℝ) : glmWt fam η ≤ 1 := by
  cases fam with
  | binomialLogit => simp [glmWt]
  | poissonLog => simp [glmWt]
  | nb2Log θ =>
    have hθ := glmValid_pos h
    simp only [glmWt]
    have : 0 ≤ Real.exp η / ((θ : ℚ) : ℝ) := by positivity
    rw [div_le_one (by positivity)]
    linarith

lemma measurable_glmWt (fam : GlmFamily) : Measurable (glmWt fam) := by
  cases fam with
  | binomialLogit => exact measurable_const
  | poissonLog => exact measurable_const
  | nb2Log θ =>
    simp only [glmWt]
    exact measurable_const.div
      (measurable_const.add (Real.continuous_exp.measurable.div_const _))

lemma continuous_glmMu (fam : GlmFamily) : Continuous (glmMu fam) := by
  cases fam with
  | binomialLogit => exact continuous_sigmoid
  | poissonLog => exact Real.continuous_exp
  | nb2Log θ => exact Real.continuous_exp

lemma glmMu_strictMono (fam : GlmFamily) : StrictMono (glmMu fam) := by
  cases fam with
  | binomialLogit => exact Real.sigmoid_strictMono
  | poissonLog => exact Real.exp_strictMono
  | nb2Log θ => exact Real.exp_strictMono

lemma glmMu_bound (fam : GlmFamily) (M : ℝ) :
    ∃ C : ℝ, ∀ η : ℝ, |η| ≤ M → |glmMu fam η| ≤ C := by
  cases fam with
  | binomialLogit =>
    refine ⟨1, fun η _ => ?_⟩
    simp only [glmMu]
    rw [abs_of_nonneg (Real.sigmoid_nonneg η)]
    exact Real.sigmoid_le_one η
  | poissonLog =>
    refine ⟨Real.exp M, fun η hη => ?_⟩
    simp only [glmMu]
    rw [abs_of_pos (Real.exp_pos η)]
    exact Real.exp_le_exp.2 (abs_le.1 hη).2
  | nb2Log θ =>
    refine ⟨Real.exp M, fun η hη => ?_⟩
    simp only [glmMu]
    rw [abs_of_pos (Real.exp_pos η)]
    exact Real.exp_le_exp.2 (abs_le.1 hη).2

lemma exists_ae_bound_expr {e : Expr} (h : ExprBounded e) : ∃ C : ℝ, ∀ᵐ ω ∂PE, |evalE e ω| ≤ C := by
  have h' : MemLp (evalE e) ⊤ PE := h
  have hM : eLpNormEssSup (evalE e) PE ≠ ⊤ := by
    have := h'.eLpNorm_ne_top
    rwa [eLpNorm_exponent_top h'.aestronglyMeasurable] at this
  refine ⟨(eLpNormEssSup (evalE e) PE).toReal, ?_⟩
  filter_upwards [ae_le_eLpNormEssSup (μ := PE) (f := evalE e)] with x hx
  rwa [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_le_iff_le_toReal hM] at hx

lemma exists_glmX_bound (xs : List Expr) (hB : ∀ k : Fin xs.length, ExprBounded (xs.get k)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᵐ ω ∂PE, ∀ i, |glmX xs ω i| ≤ C := by
  choose Ck hCk using fun k => exists_ae_bound_expr (hB k)
  have hsum : 0 ≤ ∑ k, |Ck k| := Finset.sum_nonneg fun k _ => abs_nonneg _
  refine ⟨1 + ∑ k, |Ck k|, by linarith, ?_⟩
  filter_upwards [ae_all_iff.2 hCk] with ω hω i
  induction i using Fin.cases with
  | zero => simp only [glmX, Fin.cons_zero, abs_one]; linarith
  | succ k =>
    simp only [glmX, Fin.cons_succ]
    have : |Ck k| ≤ ∑ k, |Ck k| :=
      Finset.single_le_sum (f := fun k => |Ck k|) (fun k _ => abs_nonneg _) (Finset.mem_univ k)
    linarith [hω k, le_abs_self (Ck k)]

lemma abs_glmEta_le (xs : List Expr) (b : Fin (xs.length + 1) → ℝ) {C : ℝ} {ω : Key → ℝ}
    (hω : ∀ i, |glmX xs ω i| ≤ C) : |glmEta xs b ω| ≤ (∑ i, |b i|) * C := by
  unfold glmEta
  calc |∑ i, b i * glmX xs ω i| ≤ ∑ i, |b i * glmX xs ω i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, |b i| * C := Finset.sum_le_sum fun i _ => by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hω i) (abs_nonneg _)
    _ = (∑ i, |b i|) * C := (Finset.sum_mul _ _ _).symm

lemma glmEta_sub (xs : List Expr) (b β : Fin (xs.length + 1) → ℝ) (ω : Key → ℝ) :
    glmEta xs b ω - glmEta xs β ω = ∑ i, (b i - β i) * glmX xs ω i := by
  unfold glmEta
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

lemma prod_nonpos_of_strictMono {f : ℝ → ℝ} (hf : StrictMono f) (x y : ℝ) :
    (x - y) * (f y - f x) ≤ 0 := by
  rcases lt_trichotomy x y with h | h | h
  · have := hf h; nlinarith
  · simp [h]
  · have := hf h; nlinarith

lemma eq_of_prod_eq_zero {f : ℝ → ℝ} (hf : StrictMono f) {x y : ℝ}
    (h : (x - y) * (f y - f x) = 0) : x = y := by
  rcases lt_trichotomy x y with h' | h' | h'
  · have := hf h'; nlinarith [mul_pos (sub_pos.2 h') (sub_pos.2 this)]
  · exact h'
  · have := hf h'; nlinarith [mul_pos (sub_pos.2 h') (sub_pos.2 this)]

-- ---------------------------------------------------------------------------
-- Score identification
-- ---------------------------------------------------------------------------

/-- The `i`-th component of the population score integrand at coefficient vector `b`:
`x̃_i · w(η_b) · (y − μ(η_b))`. -/
noncomputable def glmScoreFn (fam : GlmFamily) (xs : List Expr) (b : Fin (xs.length + 1) → ℝ)
    (i : Fin (xs.length + 1)) (q : ((Key → ℝ) × ℝ) × ℝ) : ℝ :=
  (glmX xs q.1.1 i * glmWt fam (glmEta xs b q.1.1)) * (q.2 - glmMu fam (glmEta xs b q.1.1))

lemma score_tower (fam : GlmFamily) (hv : fam.valid = true) (xs : List Expr)
    (β b : Fin (xs.length + 1) → ℝ) (hB : ∀ k : Fin xs.length, ExprBounded (xs.get k))
    (i : Fin (xs.length + 1)) :
    Integrable (glmScoreFn fam xs b i) (glmRow fam xs β) ∧
    ∫ q, glmScoreFn fam xs b i q ∂glmRow fam xs β =
      ∫ ω, glmX xs ω i * glmWt fam (glmEta xs b ω) *
        (glmMu fam (glmEta xs β ω) - glmMu fam (glmEta xs b ω)) ∂PE := by
  obtain ⟨C, hC0, hC⟩ := exists_glmX_bound xs hB
  obtain ⟨Cμ, hCμ⟩ := glmMu_bound fam ((∑ i, |b i|) * C)
  have hMβ : ∀ᵐ ω ∂PE, |glmEta xs β ω| ≤ (∑ i, |β i|) * C := by
    filter_upwards [hC] with ω hω; exact abs_glmEta_le xs β hω
  have hAb : ∀ᵐ ω ∂PE, |glmX xs ω i * glmWt fam (glmEta xs b ω)| ≤ C := by
    filter_upwards [hC] with ω hω
    rw [abs_mul, abs_of_pos (glmWt_pos fam hv _)]
    calc |glmX xs ω i| * glmWt fam (glmEta xs b ω) ≤ C * 1 :=
          mul_le_mul (hω i) (glmWt_le_one fam hv _) (glmWt_pos fam hv _).le hC0
      _ = C := mul_one C
  have hcb : ∀ᵐ ω ∂PE, |glmMu fam (glmEta xs b ω)| ≤ Cμ := by
    filter_upwards [hC] with ω hω; exact hCμ _ (abs_glmEta_le xs b hω)
  exact glmRow_tower fam xs β hv _ hMβ
    (fun ω => glmX xs ω i * glmWt fam (glmEta xs b ω))
    (fun ω => glmMu fam (glmEta xs b ω))
    ((measurable_glmX xs i).mul ((measurable_glmWt fam).comp (measurable_glmEta xs b)))
    ((continuous_glmMu fam).measurable.comp (measurable_glmEta xs b)) C Cμ hAb hcb

theorem glmScore_identified (fam : GlmFamily) (hv : fam.valid = true) (xs : List Expr)
    (β : Fin (xs.length + 1) → ℝ) (hB : ∀ k : Fin xs.length, ExprBounded (xs.get k))
    (hAI : ExprsAffIndep xs) :
    (∀ b i, Integrable (glmScoreFn fam xs b i) (glmRow fam xs β)) ∧
    (∀ i, ∫ q, glmScoreFn fam xs β i q ∂glmRow fam xs β = 0) ∧
    (∀ b, (∀ i, ∫ q, glmScoreFn fam xs b i q ∂glmRow fam xs β = 0) → b = β) := by
  refine ⟨fun b i => (score_tower fam hv xs β b hB i).1, fun i => ?_, fun b hb => ?_⟩
  · rw [(score_tower fam hv xs β β hB i).2]; simp
  · obtain ⟨C, hC0, hC⟩ := exists_glmX_bound xs hB
    obtain ⟨Cμ1, hCμ1⟩ := glmMu_bound fam ((∑ i, |β i|) * C)
    obtain ⟨Cμ2, hCμ2⟩ := glmMu_bound fam ((∑ i, |b i|) * C)
    let T : Fin (xs.length + 1) → (Key → ℝ) → ℝ := fun i ω =>
      glmX xs ω i * glmWt fam (glmEta xs b ω) *
        (glmMu fam (glmEta xs β ω) - glmMu fam (glmEta xs b ω))
    have hTm : ∀ i, Measurable (T i) := fun i =>
      ((measurable_glmX xs i).mul ((measurable_glmWt fam).comp (measurable_glmEta xs b))).mul
        (((continuous_glmMu fam).measurable.comp (measurable_glmEta xs β)).sub
          ((continuous_glmMu fam).measurable.comp (measurable_glmEta xs b)))
    have hTi : ∀ i, Integrable (T i) PE := fun i =>
      Integrable.of_bound (hTm i).aestronglyMeasurable (C * (Cμ1 + Cμ2)) (by
        filter_upwards [hC] with ω hω
        have hW := glmWt_pos fam hv (glmEta xs b ω)
        have h1 := hCμ1 _ (abs_glmEta_le xs β hω)
        have h2 := hCμ2 _ (abs_glmEta_le xs b hω)
        have h3 : |glmMu fam (glmEta xs β ω) - glmMu fam (glmEta xs b ω)| ≤ Cμ1 + Cμ2 :=
          (abs_sub _ _).trans (add_le_add h1 h2)
        have hX := hω i
        have hCμ : 0 ≤ Cμ1 + Cμ2 := (abs_nonneg _).trans h3
        simp only [T, Real.norm_eq_abs, abs_mul, abs_of_pos hW]
        calc |glmX xs ω i| * glmWt fam (glmEta xs b ω) *
              |glmMu fam (glmEta xs β ω) - glmMu fam (glmEta xs b ω)|
            ≤ C * 1 * (Cμ1 + Cμ2) :=
              mul_le_mul (mul_le_mul hX (glmWt_le_one fam hv _) hW.le hC0) h3 (abs_nonneg _)
                (by positivity)
          _ = C * (Cμ1 + Cμ2) := by ring)
    have hT0 : ∀ i, ∫ ω, T i ω ∂PE = 0 := fun i => by
      rw [← (score_tower fam hv xs β b hB i).2]; exact hb i
    let d : Fin (xs.length + 1) → ℝ := fun i => b i - β i
    let g : (Key → ℝ) → ℝ := fun ω => ∑ i, d i * T i ω
    have hgi : Integrable g PE := integrable_finsetSum _ fun i _ => (hTi i).const_mul (d i)
    have hgint : ∫ ω, g ω ∂PE = 0 := by
      rw [integral_finsetSum _ (fun i _ => (hTi i).const_mul (d i))]
      exact Finset.sum_eq_zero fun i _ => by rw [integral_const_mul, hT0 i, mul_zero]
    have hg_eq : ∀ ω, g ω =
        ((glmEta xs b ω - glmEta xs β ω) *
          (glmMu fam (glmEta xs β ω) - glmMu fam (glmEta xs b ω))) *
          glmWt fam (glmEta xs b ω) := by
      intro ω
      simp only [g, T, d]
      have : ∑ i, (b i - β i) * (glmX xs ω i * glmWt fam (glmEta xs b ω) *
          (glmMu fam (glmEta xs β ω) - glmMu fam (glmEta xs b ω))) =
          (∑ i, (b i - β i) * glmX xs ω i) * glmWt fam (glmEta xs b ω) *
          (glmMu fam (glmEta xs β ω) - glmMu fam (glmEta xs b ω)) := by
        rw [Finset.sum_mul, Finset.sum_mul]
        exact Finset.sum_congr rfl fun i _ => by ring
      rw [this, glmEta_sub]; ring
    have hgle : ∀ ω, g ω ≤ 0 := by
      intro ω
      rw [hg_eq]
      exact mul_nonpos_of_nonpos_of_nonneg
        (prod_nonpos_of_strictMono (glmMu_strictMono fam) _ _) (glmWt_pos fam hv _).le
    have hae : (fun ω => -g ω) =ᵐ[PE] (0 : (Key → ℝ) → ℝ) := by
      refine (integral_eq_zero_iff_of_nonneg (fun ω => by simpa using hgle ω) hgi.neg).1 ?_
      simp [integral_neg, hgint]
    have hd : ∀ᵐ ω ∂PE, glmEta xs b ω = glmEta xs β ω := by
      filter_upwards [hae] with ω hω
      have h0 : g ω = 0 := by simpa using hω
      rw [hg_eq] at h0
      have hW := glmWt_pos fam hv (glmEta xs b ω)
      exact eq_of_prod_eq_zero (glmMu_strictMono fam)
        ((mul_eq_zero.1 h0).resolve_right hW.ne')
    have h2 : ∀ᵐ ω ∂PE, d 0 + ∑ k : Fin xs.length, d k.succ * evalE (xs.get k) ω = 0 := by
      filter_upwards [hd] with ω hω
      have := glmEta_sub xs b β ω
      rw [hω, sub_self, Fin.sum_univ_succ] at this
      simpa [glmX, d] using this.symm
    obtain ⟨h0, hk⟩ := hAI (d 0) (fun k => d k.succ) h2
    funext i
    induction i using Fin.cases with
    | zero => have : b 0 - β 0 = 0 := h0; linarith
    | succ k => have := congrFun hk k; simpa [d, sub_eq_zero] using this

-- ---------------------------------------------------------------------------
-- The semantic predicate and the two laws of `ProbSemantics`
-- ---------------------------------------------------------------------------

/-- Real coefficient vector `(β₀, β₁, …, β_K)` of a `glmVec` DGP. -/
noncomputable def glmBeta (xs : List Expr) (b0 : ℚ) (b : List ℚ) : Fin (xs.length + 1) → ℝ :=
  Fin.cons (b0 : ℝ) (fun k : Fin xs.length => ((b.getD k 0 : ℚ) : ℝ))

/-- Coefficient `j` of the GLM estimand is `v`: every score integrand is integrable under the row
law, the population score equation `E[x̃ · w(η_b) · (y − μ(η_b))] = 0` has a unique root
`b*`, and `b*_j = v`. -/
def GlmCoefIs (fam : GlmFamily) (xs : List Expr) (β : Fin (xs.length + 1) → ℝ) (j : ℕ)
    (v : ℚ) : Prop :=
  (∀ b i, Integrable (glmScoreFn fam xs b i) (glmRow fam xs β)) ∧
  ∃ bs : Fin (xs.length + 1) → ℝ,
    (∀ i, ∫ q, glmScoreFn fam xs bs i q ∂glmRow fam xs β = 0) ∧
    (∀ b, (∀ i, ∫ q, glmScoreFn fam xs b i q ∂glmRow fam xs β = 0) → b = bs) ∧
    ∃ h : j < xs.length + 1, bs ⟨j, h⟩ = (v : ℝ)

/-- Semantics of `Contract.namedCoef` on `glmVec` (the `glmVec` arm of `DgpNamedCoef`). -/
def DgpGlmCoef : DGP → String → ℕ → ℚ → Prop
  | .glmVec _ fam xs b0 b, name, j, v =>
    name = "glm_coef" ∧ GlmCoefIs fam xs (glmBeta xs b0 b) j v
  | _, _, _, _ => False

lemma glmVecValid_parts {n : ℕ} {fam : GlmFamily} {xs : List Expr} {b : List ℚ}
    (h : glmVecValid n fam xs b = true) : fam.valid = true ∧ b.length = xs.length := by
  simp only [glmVecValid, Bool.and_eq_true, beq_iff_eq] at h
  tauto

lemma glmBeta_apply {xs : List Expr} {b0 : ℚ} {b : List ℚ} {j : ℕ} {v : ℚ}
    (hlen : b.length = xs.length) (hj : (b0 :: b)[j]? = some v) :
    ∃ h : j < xs.length + 1, glmBeta xs b0 b ⟨j, h⟩ = (v : ℝ) := by
  have hjlt : j < xs.length + 1 := by
    by_contra hcon
    have : (b0 :: b)[j]? = none := List.getElem?_eq_none (by simp; omega)
    rw [this] at hj; cases hj
  refine ⟨hjlt, ?_⟩
  rcases j with _ | k
  · simp at hj; subst hj; simp [glmBeta]
  · have hk : b[k]? = some v := by simpa using hj
    have hk' : b.getD k 0 = v := by simp [List.getD_eq_getElem?_getD, hk]
    have hsucc : (⟨k + 1, hjlt⟩ : Fin (xs.length + 1)) = Fin.succ ⟨k, by omega⟩ := rfl
    rw [hsucc]
    simp only [glmBeta, Fin.cons_succ, Fin.val_mk, hk']

theorem glmCoef_glmVec (n : ℕ) (fam : GlmFamily) (xs : List Expr) (b0 : ℚ) (b : List ℚ)
    (j : ℕ) (v : ℚ) (hvalid : glmVecValid n fam xs b = true) (hB : ∀ e ∈ xs, ExprBounded e)
    (hAI : ExprsAffIndep xs) (hj : (b0 :: b)[j]? = some v) :
    DgpGlmCoef (.glmVec n fam xs b0 b) "glm_coef" j v := by
  obtain ⟨hv, hlen⟩ := glmVecValid_parts hvalid
  obtain ⟨h1, h2, h3⟩ := glmScore_identified fam hv xs (glmBeta xs b0 b)
    (fun k => hB _ (List.get_mem xs k)) hAI
  exact ⟨rfl, h1, glmBeta xs b0 b, h2, h3, glmBeta_apply hlen hj⟩

theorem not_glmCoef_glmVec (n : ℕ) (fam : GlmFamily) (xs : List Expr) (b0 : ℚ) (b : List ℚ)
    (j : ℕ) (v w : ℚ) (hvalid : glmVecValid n fam xs b = true) (hB : ∀ e ∈ xs, ExprBounded e)
    (hAI : ExprsAffIndep xs) (hj : (b0 :: b)[j]? = some w) (hne : w ≠ v) :
    ¬ DgpGlmCoef (.glmVec n fam xs b0 b) "glm_coef" j v := by
  obtain ⟨hv, hlen⟩ := glmVecValid_parts hvalid
  obtain ⟨-, -, h3⟩ := glmScore_identified fam hv xs (glmBeta xs b0 b)
    (fun k => hB _ (List.get_mem xs k)) hAI
  rintro ⟨-, -, bs, hbs0, -, h, hbsj⟩
  have hbs := h3 bs hbs0
  obtain ⟨h', hw⟩ := glmBeta_apply hlen hj
  rw [hbs] at hbsj
  exact hne (by exact_mod_cast hw.symm.trans hbsj)

end DGPType.Model
