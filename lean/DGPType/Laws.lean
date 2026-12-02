import Mathlib
import DGPType.Checker

/-!
# DGPType.Laws

Mathlib `MeasureTheory` denotation of the primitive distributions of `DGPType.Dist`.

Every `Dist` constructor denotes a concrete Borel measure on `ℝ`:

| `Dist`                     | Mathlib law                                                         |
|----------------------------|---------------------------------------------------------------------|
| `normal μ σ`               | `gaussianReal μ σ²`                                                 |
| `truncNormal μ σ a b`      | `gaussianReal μ σ²` conditioned on `[a, b]` (`ProbabilityTheory.cond`) |
| `studentT ν`               | law of `√ν · Y`, `Y` with density `∝ (1 + y²)^(-(ν+1)/2)`; i.e. density `∝ (1 + x²/ν)^(-(ν+1)/2)` |
| `uniform a b`              | Lebesgue measure conditioned on `[a, b]`                            |
| `bernoulli p`              | `(1 - p) • δ₀ + p • δ₁`                                             |

The theorems below prove, from Mathlib and with no extra axioms, every fact about a
single primitive draw that the checker relies on: probability-measure-ness, support
enclosures, essential boundedness (`L^∞`) and its failure, query-directed `L^p`
membership (in particular `t_ν ∈ L^p ↔ p < ν`), zero mean, and non-degeneracy.
`DGPType.Soundness` derives its primitive-distribution laws from these theorems.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Real
open scoped ENNReal NNReal Topology

namespace DGPType

-- ---------------------------------------------------------------------------
-- Semantic predicates on real laws
-- ---------------------------------------------------------------------------

/-- `x ≥ lo` for an extended-rational lower endpoint. -/
def ExtRat.LeR : ExtRat → ℝ → Prop
  | .negInf, _ => True
  | .fin r, x => (r : ℝ) ≤ x
  | .posInf, _ => False

/-- `x ≤ hi` for an extended-rational upper endpoint. -/
def ExtRat.GeR : ExtRat → ℝ → Prop
  | .posInf, _ => True
  | .fin r, x => x ≤ (r : ℝ)
  | .negInf, _ => False

/-- Real membership in a (possibly unbounded) closed checker interval. -/
def Interval.Contains (i : Interval) (x : ℝ) : Prop := i.lo.LeR x ∧ i.hi.GeR x

/-- The law is supported (almost surely) in the interval `i`. -/
def LawSupport (μ : Measure ℝ) (i : Interval) : Prop := ∀ᵐ x ∂μ, i.Contains x

/-- Essential boundedness: `id ∈ L^∞(μ)`. -/
def LawBounded (μ : Measure ℝ) : Prop := MemLp id ∞ μ

/-- Query-directed moment obligation: `id ∈ L^p(μ)`. -/
def LawInLp (μ : Measure ℝ) (p : Rat) : Prop := MemLp id (ENNReal.ofReal (p : ℝ)) μ

/-- Integrable with mean zero. -/
def LawZeroMean (μ : Measure ℝ) : Prop := Integrable id μ ∧ ∫ x, x ∂μ = 0

/-- Integrable with mean `m`. -/
def LawHasMean (μ : Measure ℝ) (m : ℝ) : Prop := Integrable id μ ∧ ∫ x, x ∂μ = m

/-- Not almost surely constant. -/
def LawNonDegenerate (μ : Measure ℝ) : Prop := ∀ c : ℝ, ¬ ∀ᵐ x ∂μ, x = c

/-- Both tails `(-∞, -M)` and `(M, +∞)` have strictly positive measure for every `M : ℝ`. -/
def LawFullSupport (μ : Measure ℝ) : Prop :=
  ∀ M : ℝ, 0 < μ (Iio (-M)) ∧ 0 < μ (Ioi M)

/-- Finite moment-generating function on all of `ℝ` (implies `exp(X) ∈ L^p` for every `p ≥ 1`). -/
def LawExpAllLp (μ : Measure ℝ) : Prop :=
  ∀ t : ℝ, Integrable (fun x : ℝ => Real.exp (t * x)) μ

/-- Exact second moment `E[X²] = m` (including `X² ∈ L¹`). -/
def LawHasSecondMean (μ : Measure ℝ) (m : ℝ) : Prop :=
  Integrable (fun x : ℝ => x * x) μ ∧ ∫ x, x * x ∂μ = m

/-- Law symmetric about zero: `X =_d -X`. -/
def LawSymZero (μ : Measure ℝ) : Prop := μ.map (fun x : ℝ => -x) = μ

-- ---------------------------------------------------------------------------
-- The concrete laws
-- ---------------------------------------------------------------------------

/-- Gaussian variance `σ²` of a rational standard deviation. -/
def ratVar (σ : Rat) : ℝ≥0 := ⟨(σ : ℝ) ^ 2, sq_nonneg _⟩

/-- Unnormalized Student-t shape `(1 + y²)^(-(ν+1)/2)`. -/
def tKernel (ν y : ℝ) : ℝ := (1 + ‖y‖ ^ 2) ^ (-(ν + 1) / 2)

/-- Unnormalized Student-t shape measure (before rescaling by `√ν`). -/
def tShape (ν : ℝ) : Measure ℝ := volume.withDensity fun y => ENNReal.ofReal (tKernel ν y)

/-- Student-t law with `ν` degrees of freedom: `√ν · Y` with `Y ∼ tShape ν / tShape ν ℝ`. -/
def studentTLaw (ν : ℝ) : Measure ℝ := ((tShape ν)[|univ]).map fun y => √ν * y

/-- Bernoulli law on `{0, 1} ⊂ ℝ`. -/
def bernoulliLaw (p : ℝ) : Measure ℝ :=
  ENNReal.ofReal (1 - p) • Measure.dirac 0 + ENNReal.ofReal p • Measure.dirac 1

/-- Categorical law on `{0, …, K - 1} ⊂ ℝ` with probability table `qs` (`K = qs.length`). -/
def catLaw (qs : List Rat) : Measure ℝ :=
  ∑ i ∈ Finset.range qs.length, ENNReal.ofReal ((qs.getD i 0 : Rat) : ℝ) • Measure.dirac (i : ℝ)

lemma ratSumTo_cast (f : ℕ → Rat) (n : ℕ) :
    ((ratSumTo f n : Rat) : ℝ) = ∑ i ∈ Finset.range n, ((f i : Rat) : ℝ) := by
  induction n with
  | zero => simp [ratSumTo]
  | succ n ih => rw [ratSumTo, Finset.sum_range_succ, Rat.cast_add, ih]

lemma catWellFormed_spec {qs : List Rat} (h : catWellFormed qs = true) :
    0 < qs.length ∧ (∀ i < qs.length, 0 ≤ qs.getD i 0) ∧
      ∑ i ∈ Finset.range qs.length, ((qs.getD i 0 : Rat) : ℝ) = 1 := by
  simp only [catWellFormed, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true,
    List.mem_range, decide_eq_true_eq] at h
  obtain ⟨⟨hne, hnn⟩, hs⟩ := h
  refine ⟨?_, hnn, ?_⟩
  · cases qs with
    | nil => simp at hne
    | cons a t => simp
  · have := ratSumTo_cast (fun i => qs.getD i 0) qs.length
    rw [hs] at this
    simpa using this.symm

lemma catLaw_apply (qs : List Rat) (s : Set ℝ) :
    catLaw qs s = ∑ i ∈ Finset.range qs.length,
      ENNReal.ofReal ((qs.getD i 0 : Rat) : ℝ) * s.indicator 1 (i : ℝ) := by
  simp [catLaw, Measure.dirac_apply]

theorem isProbabilityMeasure_catLaw {qs : List Rat} (h : catWellFormed qs = true) :
    IsProbabilityMeasure (catLaw qs) := by
  obtain ⟨_, hnn, hs⟩ := catWellFormed_spec h
  refine ⟨?_⟩
  rw [catLaw_apply]
  simp only [Set.indicator_univ, Pi.one_apply, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg
    (fun i hi => by exact_mod_cast hnn i (Finset.mem_range.1 hi)), hs]
  simp

lemma catLaw_ae {qs : List Rat} (S : Set ℝ)
    (h : ∀ i < qs.length, 0 < qs.getD i 0 → (i : ℝ) ∈ S) : ∀ᵐ x ∂catLaw qs, x ∈ S := by
  rw [ae_iff, show {a | ¬ a ∈ S} = Sᶜ from rfl, catLaw_apply]
  refine Finset.sum_eq_zero fun i hi => ?_
  have hi' := Finset.mem_range.1 hi
  by_cases hq : 0 < qs.getD i 0
  · simp [Set.indicator, h i hi' hq]
  · have : ((qs.getD i 0 : Rat) : ℝ) ≤ 0 := by exact_mod_cast not_lt.1 hq
    rw [ENNReal.ofReal_of_nonpos this, zero_mul]

lemma catLaw_singleton_ne_zero {qs : List Rat} {i : ℕ} (hi : i < qs.length)
    (hq : 0 < qs.getD i 0) : catLaw qs {(i : ℝ)} ≠ 0 := by
  rw [catLaw_apply]
  intro h0
  have := (Finset.sum_eq_zero_iff.1 h0) i (Finset.mem_range.2 hi)
  have hq' : (0 : ℝ) < ((qs.getD i 0 : Rat) : ℝ) := by exact_mod_cast hq
  rw [Set.indicator_of_mem (Set.mem_singleton _), Pi.one_apply, mul_one] at this
  exact (ENNReal.ofReal_pos.2 hq').ne' this

/-- Every function is integrable against a categorical law (finitely many atoms). -/
lemma integrable_catLaw (qs : List Rat) (f : ℝ → ℝ) : Integrable f (catLaw qs) := by
  unfold catLaw
  rw [integrable_finsetSum_measure]
  intro i _
  exact (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top

lemma integral_catLaw {qs : List Rat} (h0 : ∀ i < qs.length, 0 ≤ qs.getD i 0) (f : ℝ → ℝ) :
    ∫ x, f x ∂catLaw qs = ∑ i ∈ Finset.range qs.length, ((qs.getD i 0 : Rat) : ℝ) * f i := by
  unfold catLaw
  rw [integral_finsetSum_measure (fun i _ => (integrable_dirac (by simp)).smul_measure
    ENNReal.ofReal_ne_top)]
  refine Finset.sum_congr rfl fun i hi => ?_
  have : (0 : ℝ) ≤ ((qs.getD i 0 : Rat) : ℝ) := by exact_mod_cast h0 i (Finset.mem_range.1 hi)
  rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal this, smul_eq_mul]

/-- Mathlib denotation of a primitive distribution. -/
def Dist.law : Dist → Measure ℝ
  | .normal mu sigma => gaussianReal mu (ratVar sigma)
  | .truncNormal mu sigma a b => (gaussianReal mu (ratVar sigma))[|Icc (a : ℝ) b]
  | .studentT nu => studentTLaw nu
  | .uniform a b => (volume : Measure ℝ)[|Icc (a : ℝ) b]
  | .bernoulli p => bernoulliLaw p
  | .gamma k => gammaMeasure k 1
  | .categorical qs => catLaw qs

-- ---------------------------------------------------------------------------
-- Generic lemmas
-- ---------------------------------------------------------------------------

lemma ratVar_ne_zero {σ : Rat} (h : σ > 0) : ratVar σ ≠ 0 := by
  intro h0
  have : ((σ : ℝ)) ^ 2 = 0 := congrArg NNReal.toReal h0
  have hσ : (0 : ℝ) < σ := by exact_mod_cast h
  nlinarith

lemma volume_ac_gaussian (mu : Rat) {σ : Rat} (h : σ > 0) :
    (volume : Measure ℝ) ≪ gaussianReal mu (ratVar σ) :=
  gaussianReal_absolutelyContinuous' _ (ratVar_ne_zero h)

lemma ofReal_rat_ne_zero {p : Rat} (hp : p ≥ 1) : ENNReal.ofReal (p : ℝ) ≠ 0 := by
  have : (1 : ℝ) ≤ p := by exact_mod_cast hp
  simp only [ne_eq, ENNReal.ofReal_eq_zero, not_le]; linarith

lemma lawBounded_of_ae_Icc {μ : Measure ℝ} {a b : ℝ} (h : ∀ᵐ x ∂μ, x ∈ Icc a b) :
    LawBounded μ := by
  refine memLp_top_of_bound aestronglyMeasurable_id (max |a| |b|) ?_
  filter_upwards [h] with x hx
  exact abs_le_max_abs_abs hx.1 hx.2

lemma lawInLp_of_lawBounded {μ : Measure ℝ} [IsFiniteMeasure μ] (p : Rat) (h : LawBounded μ) :
    LawInLp μ p :=
  MemLp.mono_exponent h le_top

/-- An essentially bounded law gives null mass to some half-line. -/
lemma exists_null_Ioi_of_lawBounded {μ : Measure ℝ} (h : LawBounded μ) :
    ∃ M : ℝ, μ (Ioi M) = 0 := by
  have hM : eLpNormEssSup id μ ≠ ∞ := by
    have := h.eLpNorm_ne_top
    rwa [eLpNorm_exponent_top aestronglyMeasurable_id] at this
  refine ⟨(eLpNormEssSup id μ).toReal, ?_⟩
  rw [measure_eq_zero_iff_ae_notMem]
  filter_upwards [ae_le_eLpNormEssSup (μ := μ) (f := id)] with x hx hxM
  rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_le_iff_le_toReal hM] at hx
  exact absurd (lt_of_lt_of_le hxM ((le_abs_self x).trans hx)) (lt_irrefl _)

/-- A law dominating Lebesgue measure is not essentially bounded. -/
lemma not_lawBounded_of_ac {μ : Measure ℝ} (hac : (volume : Measure ℝ) ≪ μ) :
    ¬ LawBounded μ := by
  intro h
  obtain ⟨M, hM⟩ := exists_null_Ioi_of_lawBounded h
  have := hac hM
  simp at this

/-- An almost surely constant law is bounded, so unbounded laws are non-degenerate. -/
lemma lawNonDegenerate_of_not_lawBounded {μ : Measure ℝ} (h : ¬ LawBounded μ) :
    LawNonDegenerate μ := by
  intro c hc
  refine h (lawBounded_of_ae_Icc (a := c) (b := c) ?_)
  filter_upwards [hc] with x hx
  simp [hx]

/-- A probability law without atoms is non-degenerate. -/
lemma lawNonDegenerate_of_noAtoms {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h : ∀ c, μ {c} = 0) : LawNonDegenerate μ := by
  intro c hc
  have hne : μ {x | x ≠ c} = 0 := ae_iff.1 hc
  have : μ univ ≤ μ {c} + μ {x | x ≠ c} := by
    calc μ univ = μ ({c} ∪ {x | x ≠ c}) := by
          congr 1; ext x; by_cases hx : x = c <;> simp [hx]
      _ ≤ _ := measure_union_le _ _
  simp [h c, hne] at this

/-- A symmetric law (`map neg μ = μ`) has zero integral of the identity. -/
lemma integral_id_eq_zero_of_symm {μ : Measure ℝ} (h : μ.map (fun x => -x) = μ) :
    ∫ x, x ∂μ = 0 := by
  have : ∫ x, x ∂μ = ∫ x, -x ∂μ := by
    conv_lhs => rw [← h]
    rw [integral_map (f := fun x : ℝ => x) measurable_neg.aemeasurable
      measurable_id'.aestronglyMeasurable]
  rw [integral_neg] at this
  linarith

/-- Conditioning a symmetric measure on a symmetric set preserves symmetry. -/
lemma cond_map_neg {μ : Measure ℝ} {s : Set ℝ} (hμ : μ.map (fun x => -x) = μ)
    (hs : (fun x : ℝ => -x) ⁻¹' s = s) (hsm : MeasurableSet s) :
    (μ[|s]).map (fun x => -x) = μ[|s] := by
  unfold ProbabilityTheory.cond
  rw [Measure.map_smul]
  congr 1
  have := Measure.restrict_map (μ := μ) measurable_neg hsm
  rw [hs] at this
  rw [← this, hμ]
  exact measurable_neg.aemeasurable

lemma neg_preimage_Icc_symm (b : ℝ) : (fun x : ℝ => -x) ⁻¹' Icc (-b) b = Icc (-b) b := by
  ext x; simp only [mem_preimage, mem_Icc]; constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]

-- ---------------------------------------------------------------------------
-- Student-t: integrability of the shape
-- ---------------------------------------------------------------------------

lemma tKernel_pos (ν y : ℝ) : 0 < tKernel ν y := by
  unfold tKernel; positivity

lemma continuous_tKernel (ν : ℝ) : Continuous (tKernel ν) := by
  unfold tKernel
  exact (continuous_const.add (continuous_norm.pow 2)).rpow_const
    fun y => Or.inl (ne_of_gt (by positivity : (0 : ℝ) < 1 + ‖y‖ ^ 2))

lemma measurable_tKernel (ν : ℝ) : Measurable (tKernel ν) := (continuous_tKernel ν).measurable

lemma tKernel_neg (ν y : ℝ) : tKernel ν (-y) = tKernel ν y := by
  simp [tKernel]

lemma integrable_tKernel {ν : ℝ} (hν : 0 < ν) : Integrable (tKernel ν) := by
  exact integrable_rpow_neg_one_add_norm_sq (E := ℝ) (μ := volume) (r := ν + 1)
    (by simp; linarith)

/-- `|y|^s · (1 + y²)^(-(ν+1)/2)` is Lebesgue-integrable iff `s < ν` (for `s ≥ 0`). -/
lemma integrable_rpow_mul_tKernel_iff {ν s : ℝ} (hν : 0 < ν) (hs : 0 ≤ s) :
    Integrable (fun y : ℝ => ‖y‖ ^ s * tKernel ν y) ↔ s < ν := by
  have hmeas : Continuous fun y : ℝ => ‖y‖ ^ s * tKernel ν y :=
    (continuous_norm.rpow_const fun _ => Or.inr hs).mul (continuous_tKernel ν)
  constructor
  · intro hint
    by_contra hge
    rw [not_lt] at hge
    -- On `(1, ∞)`: `y^s (1+y²)^(-(ν+1)/2) ≥ 2^(-(ν+1)/2) · y^(s-ν-1)`, not integrable.
    set c : ℝ := (2 : ℝ) ^ (-(ν + 1) / 2) with hc
    have hcpos : 0 < c := by positivity
    have hlow : IntegrableOn (fun y : ℝ => c * y ^ (s - ν - 1)) (Ioi 1) := by
      refine Integrable.mono' hint.integrableOn
        ((continuous_const.continuousOn.mul
          (continuousOn_id.rpow_const fun y hy => Or.inl
            (ne_of_gt (lt_trans one_pos hy)))).aestronglyMeasurable measurableSet_Ioi) ?_
      refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun y hy => ?_)
      have hy0 : 0 < y := lt_trans one_pos hy
      have hy1 : (1 : ℝ) < y := hy
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      have hkey : c * y ^ (s - ν - 1) ≤ y ^ s * tKernel ν y := by
        have h1 : (1 + ‖y‖ ^ 2) ≤ 2 * y ^ 2 := by
          rw [Real.norm_eq_abs, sq_abs]; nlinarith
        have h2 : (2 * y ^ 2) ^ (-(ν + 1) / 2) ≤ (1 + ‖y‖ ^ 2) ^ (-(ν + 1) / 2) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) h1 (by linarith)
        have h3 : (2 * y ^ 2) ^ (-(ν + 1) / 2) = c * y ^ (-(ν + 1)) := by
          rw [Real.mul_rpow (by norm_num) (by positivity), hc]
          congr 1
          rw [← Real.rpow_natCast, ← Real.rpow_mul hy0.le]
          congr 1; push_cast; ring
        have h4 : y ^ s * y ^ (-(ν + 1)) = y ^ (s - ν - 1) := by
          rw [← Real.rpow_add hy0]; congr 1; ring
        unfold tKernel
        calc c * y ^ (s - ν - 1) = y ^ s * (c * y ^ (-(ν + 1))) := by rw [← h4]; ring
          _ = y ^ s * (2 * y ^ 2) ^ (-(ν + 1) / 2) := by rw [h3]
          _ ≤ y ^ s * (1 + ‖y‖ ^ 2) ^ (-(ν + 1) / 2) :=
              mul_le_mul_of_nonneg_left h2 (by positivity)
      rw [Real.norm_of_nonneg (by positivity)]
      simpa [Real.norm_eq_abs, abs_of_nonneg hy0.le] using hkey
    have : IntegrableOn (fun y : ℝ => y ^ (s - ν - 1)) (Ioi 1) := by
      refine IntegrableOn.congr_fun (Integrable.const_mul hlow c⁻¹) (fun y _ => ?_)
        measurableSet_Ioi
      simp only [inv_mul_cancel_left₀ hcpos.ne']
    exact not_integrableOn_Ioi_rpow_of_neg_one_le (by linarith) this
  · intro hlt
    -- `|y|^s ≤ (1 + y²)^(s/2)`, so the product is dominated by `(1 + y²)^(-(ν+1-s)/2)`.
    have hdom := integrable_rpow_neg_one_add_norm_sq (E := ℝ) (μ := volume) (r := ν + 1 - s)
      (by simp; linarith)
    refine Integrable.mono' hdom hmeas.aestronglyMeasurable (Eventually.of_forall fun y => ?_)
    have hbase : 0 < 1 + ‖y‖ ^ 2 := by positivity
    have h1 : ‖y‖ ^ s ≤ (1 + ‖y‖ ^ 2) ^ (s / 2) := by
      have : ‖y‖ ^ s = (‖y‖ ^ 2) ^ (s / 2) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg y)]; congr 1; push_cast; ring
      rw [this]
      exact Real.rpow_le_rpow (by positivity) (by linarith) (by linarith)
    rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (tKernel_pos ν y).le)]
    calc ‖y‖ ^ s * tKernel ν y ≤ (1 + ‖y‖ ^ 2) ^ (s / 2) * tKernel ν y :=
          mul_le_mul_of_nonneg_right h1 (tKernel_pos ν y).le
      _ = (1 + ‖y‖ ^ 2) ^ (-(ν + 1 - s) / 2) := by
          unfold tKernel; rw [← Real.rpow_add hbase]; congr 1; ring

lemma tShape_univ_ne_zero (ν : ℝ) : tShape ν univ ≠ 0 := by
  unfold tShape
  rw [Ne, withDensity_apply_eq_zero' (measurable_tKernel ν).ennreal_ofReal.aemeasurable]
  have : {y : ℝ | ENNReal.ofReal (tKernel ν y) ≠ 0} ∩ univ = univ := by
    ext y; simp [tKernel_pos ν y]
  rw [this]; simp

lemma tShape_univ_ne_top {ν : ℝ} (hν : 0 < ν) : tShape ν univ ≠ ∞ := by
  unfold tShape
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (integrable_tKernel hν)
      (Eventually.of_forall fun y => (tKernel_pos ν y).le)]
  exact ENNReal.ofReal_ne_top

lemma cond_tShape_eq (ν : ℝ) :
    (tShape ν)[|univ] = (tShape ν univ)⁻¹ • tShape ν := by
  simp [ProbabilityTheory.cond]

instance isProbabilityMeasure_cond_tShape {ν : ℝ} [Fact (0 < ν)] :
    IsProbabilityMeasure ((tShape ν)[|univ]) :=
  cond_isProbabilityMeasure_of_finite (tShape_univ_ne_zero ν)
    (tShape_univ_ne_top Fact.out)

lemma isProbabilityMeasure_studentTLaw {ν : ℝ} (hν : 0 < ν) :
    IsProbabilityMeasure (studentTLaw ν) := by
  have : Fact (0 < ν) := ⟨hν⟩
  exact (Measure.isProbabilityMeasure_map_iff (by fun_prop)).2 inferInstance

/-- Integrability against the normalized shape reduces to Lebesgue integrability against
    the kernel. -/
lemma integrable_cond_tShape_iff {ν : ℝ} (hν : 0 < ν) {g : ℝ → ℝ} :
    Integrable g ((tShape ν)[|univ]) ↔ Integrable (fun y => g y * tKernel ν y) := by
  rw [cond_tShape_eq, integrable_smul_measure (ENNReal.inv_ne_zero.2 (tShape_univ_ne_top hν))
    (ENNReal.inv_ne_top.2 (tShape_univ_ne_zero ν)), tShape,
    integrable_withDensity_iff (measurable_tKernel ν).ennreal_ofReal
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine integrable_congr (Eventually.of_forall fun y => ?_)
  simp [ENNReal.toReal_ofReal (tKernel_pos ν y).le]

/-- **Query-directed moments of Student-t:** `t_ν ∈ L^p ↔ p < ν` for every `p ≥ 1`. -/
theorem lawInLp_studentT_iff {ν p : Rat} (hν : ν > 0) (hp : p ≥ 1) :
    LawInLp (studentTLaw ν) p ↔ p < ν := by
  have hνR : (0 : ℝ) < ν := by exact_mod_cast hν
  have hpR : (1 : ℝ) ≤ p := by exact_mod_cast hp
  have : Fact ((0 : ℝ) < ν) := ⟨hνR⟩
  have hsqrt : 0 < √(ν : ℝ) := Real.sqrt_pos.2 hνR
  have hP0 := ofReal_rat_ne_zero hp
  have hPtop : ENNReal.ofReal (p : ℝ) ≠ ∞ := ENNReal.ofReal_ne_top
  have hPreal : (ENNReal.ofReal (p : ℝ)).toReal = p := ENNReal.toReal_ofReal (by linarith)
  unfold LawInLp studentTLaw
  rw [memLp_map_measure_iff aestronglyMeasurable_id (by fun_prop)]
  -- Remove the `√ν` scale.
  have hscale : MemLp (id ∘ fun y : ℝ => √(ν : ℝ) * y) (ENNReal.ofReal p) ((tShape ν)[|univ]) ↔
      MemLp id (ENNReal.ofReal p) ((tShape ν)[|univ]) := by
    constructor
    · intro h
      have := h.const_mul (√(ν : ℝ))⁻¹
      refine MemLp.ae_eq (Eventually.of_forall fun y => ?_) this
      simp [hsqrt.ne']
    · intro h
      exact h.const_mul _
  rw [hscale, ← integrable_norm_rpow_iff aestronglyMeasurable_id hP0 hPtop, hPreal,
    integrable_cond_tShape_iff hνR]
  simp only [id]
  rw [integrable_rpow_mul_tKernel_iff hνR (by linarith)]
  exact_mod_cast Iff.rfl

theorem not_lawBounded_studentT {ν : Rat} (hν : ν > 0) : ¬ LawBounded (studentTLaw ν) := by
  intro h
  have := isProbabilityMeasure_studentTLaw (ν := (ν : ℝ)) (by exact_mod_cast hν)
  have hp : max ν 1 ≥ 1 := le_max_right _ _
  have := (lawInLp_studentT_iff hν hp).1 (lawInLp_of_lawBounded _ h)
  exact absurd this (not_lt.2 (le_max_left _ _))

theorem lawZeroMean_studentT {ν : Rat} (hν : ν > 1) : LawZeroMean (studentTLaw ν) := by
  have hν0 : ν > 0 := lt_trans one_pos hν
  have hνR : (0 : ℝ) < ν := by exact_mod_cast hν0
  refine ⟨?_, ?_⟩
  · have := (lawInLp_studentT_iff hν0 (le_refl 1)).2 hν
    simpa [LawInLp, memLp_one_iff_integrable] using this
  · unfold studentTLaw
    rw [integral_map (φ := fun y : ℝ => √(ν : ℝ) * y) (f := fun x : ℝ => x) (by fun_prop)
        measurable_id'.aestronglyMeasurable,
      integral_const_mul, cond_tShape_eq, integral_smul_measure, tShape,
      integral_withDensity_eq_integral_toReal_smul (measurable_tKernel ν).ennreal_ofReal
        (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    -- The integrand `y ↦ k(y) y` is odd.
    have hodd : ∫ y : ℝ, (ENNReal.ofReal (tKernel ν y)).toReal * y = 0 := by
      have h := integral_neg_eq_self (fun y : ℝ => (ENNReal.ofReal (tKernel ν y)).toReal * y)
        (volume : Measure ℝ)
      simp only [tKernel_neg, mul_neg, integral_neg] at h
      linarith
    simp [hodd]

-- ---------------------------------------------------------------------------
-- Probability-measure instances and per-distribution facts
-- ---------------------------------------------------------------------------

lemma gaussian_Icc_ne_zero (mu : Rat) {σ a b : Rat} (hσ : σ > 0) (hab : a < b) :
    gaussianReal mu (ratVar σ) (Icc (a : ℝ) b) ≠ 0 := by
  intro h
  have := volume_ac_gaussian mu hσ h
  have hab' : (a : ℝ) < b := by exact_mod_cast hab
  rw [Real.volume_Icc, ENNReal.ofReal_eq_zero] at this
  linarith

lemma volume_Icc_ne_zero {a b : Rat} (hab : a < b) : (volume : Measure ℝ) (Icc (a : ℝ) b) ≠ 0 := by
  have hab' : (a : ℝ) < b := by exact_mod_cast hab
  rw [Real.volume_Icc, Ne, ENNReal.ofReal_eq_zero]
  linarith

lemma isProbabilityMeasure_bernoulliLaw {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) :
    IsProbabilityMeasure (bernoulliLaw p) := by
  constructor
  have : ENNReal.ofReal (1 - p) + ENNReal.ofReal p = 1 := by
    rw [← ENNReal.ofReal_add (by linarith) h0]; simp
  simpa [bernoulliLaw] using this

-- ---------------------------------------------------------------------------
-- Gamma(k, 1): reduction to Gamma-function integrals
-- ---------------------------------------------------------------------------

lemma gamma_ae_eq {k : ℝ} (hk : 0 < k) (g : ℝ → ℝ) :
    (fun x => g x * (gammaPDF k 1 x).toReal) =ᵐ[volume]
      (Ioi (0 : ℝ)).indicator (fun x => (Real.Gamma k)⁻¹ * (g x * (x ^ (k - 1) * Real.exp (-x)))) := by
  have h0 : ∀ᵐ x : ℝ ∂volume, x ∉ ({0} : Set ℝ) :=
    measure_eq_zero_iff_ae_notMem.1 Real.volume_singleton
  filter_upwards [h0] with x hx
  rcases lt_trichotomy x 0 with hneg | hzero | hpos
  · simp [gammaPDF_of_neg hneg, not_lt.2 hneg.le]
  · exact absurd hzero hx
  · have hx' : (gammaPDF k 1 x).toReal = (Real.Gamma k)⁻¹ * (x ^ (k - 1) * Real.exp (-x)) := by
      rw [gammaPDF, ENNReal.toReal_ofReal (gammaPDFReal_nonneg hk one_pos x), gammaPDFReal,
        ite_eq_left hpos.le]
      simp [div_eq_inv_mul, mul_assoc]
    rw [indicator_of_mem (mem_Ioi.2 hpos), hx']
    ring

lemma integrable_gammaMeasure_iff {k : ℝ} (hk : 0 < k) (g : ℝ → ℝ) :
    Integrable g (gammaMeasure k 1) ↔
      IntegrableOn (fun x => g x * (x ^ (k - 1) * Real.exp (-x))) (Ioi 0) := by
  have hm : Measurable (gammaPDF k 1) := (measurable_gammaPDFReal k 1).ennreal_ofReal
  unfold gammaMeasure
  rw [integrable_withDensity_iff hm (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top),
    integrable_congr (gamma_ae_eq hk g), integrable_indicator_iff measurableSet_Ioi]
  have hG : (Real.Gamma k)⁻¹ ≠ 0 := inv_ne_zero (Real.Gamma_pos_of_pos hk).ne'
  exact integrable_const_mul_iff (isUnit_iff_ne_zero.2 hG) _

lemma integral_gammaMeasure {k : ℝ} (hk : 0 < k) (g : ℝ → ℝ) :
    ∫ x, g x ∂gammaMeasure k 1 =
      (Real.Gamma k)⁻¹ * ∫ x in Ioi (0 : ℝ), g x * (x ^ (k - 1) * Real.exp (-x)) := by
  have hm : Measurable (gammaPDF k 1) := (measurable_gammaPDFReal k 1).ennreal_ofReal
  unfold gammaMeasure
  rw [integral_withDensity_eq_integral_toReal_smul hm
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  have : (fun x => (gammaPDF k 1 x).toReal • g x) =ᵐ[volume]
      (Ioi (0 : ℝ)).indicator (fun x => (Real.Gamma k)⁻¹ * (g x * (x ^ (k - 1) * Real.exp (-x)))) := by
    refine EventuallyEq.trans (Eventually.of_forall fun x => ?_) (gamma_ae_eq hk g)
    simp [mul_comm]
  rw [integral_congr_ae this, integral_indicator measurableSet_Ioi, integral_const_mul]

/-- `x ↦ x^s` is integrable against the gamma law for every `s ≥ 0`. -/
lemma integrable_rpow_gammaMeasure {k : ℝ} (hk : 0 < k) {s : ℝ} (hs : 0 ≤ s) :
    Integrable (fun x : ℝ => ‖x‖ ^ s) (gammaMeasure k 1) := by
  rw [integrable_gammaMeasure_iff hk]
  have hc := Real.GammaIntegral_convergent (s := s + k) (by linarith)
  refine hc.congr_fun (fun x hx => ?_) measurableSet_Ioi
  have hx0 : (0 : ℝ) < x := hx
  simp only [Real.norm_eq_abs, abs_of_pos hx0]
  rw [show s + k - 1 = s + (k - 1) by ring, Real.rpow_add hx0]
  ring

lemma memLp_id_gammaMeasure {k : ℝ} (hk : 0 < k) (p : ℝ) :
    MemLp id (ENNReal.ofReal p) (gammaMeasure k 1) := by
  by_cases hp : 0 < p
  · have hP0 : ENNReal.ofReal p ≠ 0 := by simpa using hp
    rw [← integrable_norm_rpow_iff aestronglyMeasurable_id hP0 ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal hp.le]
    exact integrable_rpow_gammaMeasure hk hp.le
  · rw [ENNReal.ofReal_of_nonpos (not_lt.1 hp), memLp_zero_iff_aestronglyMeasurable]
    exact aestronglyMeasurable_id

lemma integral_id_gammaMeasure {k : ℝ} (hk : 0 < k) :
    ∫ x, x ∂gammaMeasure k 1 = k := by
  rw [integral_gammaMeasure hk (fun x => x)]
  have h1 : ∫ x in Ioi (0 : ℝ), x * (x ^ (k - 1) * Real.exp (-x)) = Real.Gamma (k + 1) := by
    rw [Real.Gamma_eq_integral (by linarith)]
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
    have hx0 : (0 : ℝ) < x := hx
    simp only [add_sub_cancel_right]
    rw [show x * (x ^ (k - 1) * Real.exp (-x)) = x ^ (k - 1) * x * Real.exp (-x) by ring,
      ← Real.rpow_add_one hx0.ne']
    ring_nf
  rw [h1, Real.Gamma_add_one hk.ne']
  field_simp [(Real.Gamma_pos_of_pos hk).ne']

/-- Every well-formed primitive denotes a probability measure. -/
theorem Dist.isProbabilityMeasure_law (d : Dist) (h : d.wellFormed = true) :
    IsProbabilityMeasure d.law := by
  cases d with
  | normal mu sigma => exact instIsProbabilityMeasureGaussianReal _ _
  | truncNormal mu sigma a b =>
    simp only [Dist.wellFormed, Bool.and_eq_true, decide_eq_true_eq] at h
    exact cond_isProbabilityMeasure (gaussian_Icc_ne_zero mu h.1 h.2)
  | studentT nu =>
    simp only [Dist.wellFormed, decide_eq_true_eq] at h
    exact isProbabilityMeasure_studentTLaw (by exact_mod_cast h)
  | uniform a b =>
    simp only [Dist.wellFormed, decide_eq_true_eq] at h
    exact cond_isProbabilityMeasure_of_finite (volume_Icc_ne_zero h) (by simp [Real.volume_Icc])
  | bernoulli p =>
    simp only [Dist.wellFormed, Bool.and_eq_true, decide_eq_true_eq] at h
    exact isProbabilityMeasure_bernoulliLaw (by exact_mod_cast h.1) (by exact_mod_cast h.2)
  | gamma k =>
    simp only [Dist.wellFormed, decide_eq_true_eq] at h
    exact isProbabilityMeasure_gammaMeasure (by exact_mod_cast h) one_pos
  | categorical qs => exact isProbabilityMeasure_catLaw h

lemma ae_bernoulli_mem {p : ℝ} : ∀ᵐ x ∂bernoulliLaw p, x ∈ Icc (0 : ℝ) 1 := by
  simp only [bernoulliLaw, ae_add_measure_iff]
  exact ⟨Measure.ae_smul_measure ((ae_dirac_iff measurableSet_Icc).2 (by norm_num)) _,
    Measure.ae_smul_measure ((ae_dirac_iff measurableSet_Icc).2 (by norm_num)) _⟩

/-- Support enclosure of every well-formed primitive. -/
theorem Dist.lawSupport (d : Dist) (h : d.wellFormed = true) : LawSupport d.law d.support := by
  cases d with
  | normal _ _ => exact Eventually.of_forall fun _ => ⟨trivial, trivial⟩
  | studentT _ => exact Eventually.of_forall fun _ => ⟨trivial, trivial⟩
  | truncNormal mu sigma a b =>
    simp only [Dist.wellFormed, Bool.and_eq_true, decide_eq_true_eq] at h
    simp only [Dist.support, h.2, ite_true, Dist.law, LawSupport]
    filter_upwards [ae_cond_mem measurableSet_Icc] with x hx using hx
  | uniform a b =>
    simp only [Dist.wellFormed, decide_eq_true_eq] at h
    simp only [Dist.support, h, ite_true, Dist.law, LawSupport]
    filter_upwards [ae_cond_mem measurableSet_Icc] with x hx using hx
  | bernoulli p =>
    simp only [Dist.support, Dist.law, LawSupport]
    filter_upwards [ae_bernoulli_mem] with x hx
    exact ⟨by simpa [ExtRat.LeR] using hx.1, by simpa [ExtRat.GeR] using hx.2⟩
  | gamma k =>
    simp only [Dist.wellFormed, decide_eq_true_eq] at h
    have hnull : gammaMeasure (k : ℝ) 1 (Iio 0) = 0 := by
      unfold gammaMeasure
      rw [withDensity_apply _ measurableSet_Iio]
      exact lintegral_gammaPDF_of_nonpos le_rfl
    simp only [Dist.support, h, ite_true, Dist.law, LawSupport]
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 hnull] with x hx
    exact ⟨by simpa [ExtRat.LeR] using not_lt.1 hx, trivial⟩
  | categorical qs =>
    refine catLaw_ae {x | ((Dist.categorical qs).support).Contains x} fun i hi _ => ?_
    refine ⟨?_, ?_⟩
    · simp [ExtRat.LeR, Dist.support]
    · simp only [Dist.support, ExtRat.GeR, Rat.cast_natCast]
      exact_mod_cast Nat.le_pred_of_lt hi

theorem lawBounded_truncNormal (mu sigma a b : Rat) :
    LawBounded (Dist.truncNormal mu sigma a b).law :=
  lawBounded_of_ae_Icc (ae_cond_mem measurableSet_Icc)

theorem lawBounded_uniform (a b : Rat) : LawBounded (Dist.uniform a b).law :=
  lawBounded_of_ae_Icc (ae_cond_mem measurableSet_Icc)

theorem lawBounded_bernoulli (p : Rat) : LawBounded (Dist.bernoulli p).law :=
  lawBounded_of_ae_Icc ae_bernoulli_mem

theorem not_lawBounded_normal (mu sigma : Rat) (hσ : sigma > 0) :
    ¬ LawBounded (Dist.normal mu sigma).law :=
  not_lawBounded_of_ac (volume_ac_gaussian mu hσ)

theorem lawInLp_normal (mu sigma p : Rat) : LawInLp (Dist.normal mu sigma).law p :=
  memLp_id_gaussianReal' _ ENNReal.ofReal_ne_top

/-- Gamma laws have finite moments of every order. -/
theorem lawInLp_gamma (k p : Rat) (hk : k > 0) : LawInLp (Dist.gamma k).law p := by
  exact memLp_id_gammaMeasure (by exact_mod_cast hk) p

theorem Dist.wellFormed_of_mean {d : Dist} {m : Rat} (h : d.mean = some m) :
    d.wellFormed = true := by
  cases d <;> simp only [Dist.mean] at h <;> split at h <;> simp_all [Dist.wellFormed] <;> linarith

theorem Dist.wellFormed_of_nonDegenerate {d : Dist} (h : d.nonDegenerate = true) :
    d.wellFormed = true := by
  cases d with
  | bernoulli p =>
    simp only [Dist.nonDegenerate, Dist.wellFormed, Bool.and_eq_true, decide_eq_true_eq] at h ⊢
    exact ⟨h.1.le, h.2.le⟩
  | categorical qs =>
    simp only [Dist.nonDegenerate, catNonDegenerate, Bool.and_eq_true] at h
    exact h.1
  | _ => simpa [Dist.nonDegenerate, Dist.wellFormed] using h

/-- Exact mean of every primitive whose mean the checker knows. -/
theorem Dist.lawHasMean (d : Dist) {m : Rat} (h : d.mean = some m) : LawHasMean d.law m := by
  cases d with
  | normal mu sigma =>
    have hσ : sigma > 0 := by
      by_contra hc
      simp [Dist.mean, hc] at h
    simp only [Dist.mean, hσ, ite_true, Option.some.injEq] at h
    subst h
    refine ⟨memLp_one_iff_integrable.1 (memLp_id_gaussianReal 1), ?_⟩
    simp [Dist.law, integral_id_gaussianReal]
  | truncNormal mu sigma a b =>
    simp only [Dist.mean] at h
    split at h
    · rename_i hc
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
      obtain ⟨⟨⟨hσ, hab⟩, rfl⟩, rfl⟩ := hc
      obtain rfl := Option.some.inj h
      have := Dist.isProbabilityMeasure_law (.truncNormal 0 sigma (-b) b)
        (by simp [Dist.wellFormed, hσ, hab])
      refine ⟨memLp_one_iff_integrable.1 (lawInLp_of_lawBounded 1
        (lawBounded_truncNormal 0 sigma (-b) b)), ?_⟩
      rw [Rat.cast_zero]
      apply integral_id_eq_zero_of_symm
      simp only [Dist.law, Rat.cast_zero, Rat.cast_neg]
      exact cond_map_neg (by simpa using gaussianReal_map_neg (μ := (0 : ℝ)) (v := ratVar sigma))
        (neg_preimage_Icc_symm _) measurableSet_Icc
    · simp at h
  | studentT nu =>
    simp only [Dist.mean] at h
    split at h
    · rename_i hc
      obtain rfl := Option.some.inj h
      have := lawZeroMean_studentT (by simpa using hc)
      exact ⟨this.1, by rw [Rat.cast_zero]; exact this.2⟩
    · simp at h
  | uniform a b =>
    simp only [Dist.mean] at h
    split at h
    · rename_i hc
      obtain rfl := Option.some.inj h
      have hab : (a : ℝ) < b := by exact_mod_cast hc
      have hba : (0 : ℝ) < (b : ℝ) - a := sub_pos.mpr hab
      have := Dist.isProbabilityMeasure_law (.uniform a b) (by simp [Dist.wellFormed, hc])
      refine ⟨memLp_one_iff_integrable.1 (lawInLp_of_lawBounded 1 (lawBounded_uniform a b)), ?_⟩
      simp only [Dist.law, ProbabilityTheory.cond, integral_smul_measure, smul_eq_mul]
      rw [Real.volume_Icc, ENNReal.toReal_inv, ENNReal.toReal_ofReal hba.le,
        MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab.le,
        integral_id]
      push_cast
      field_simp [hba.ne']
      ring
    · simp at h
  | bernoulli p =>
    simp only [Dist.mean] at h
    split at h
    · rename_i hc
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      obtain rfl := Option.some.inj h
      have h0 : (0 : ℝ) ≤ p := by exact_mod_cast hc.1
      have h1 : (p : ℝ) ≤ 1 := by exact_mod_cast hc.2
      have : IsProbabilityMeasure (Dist.bernoulli p).law := isProbabilityMeasure_bernoulliLaw h0 h1
      refine ⟨memLp_one_iff_integrable.1
        (MemLp.mono_exponent (lawBounded_bernoulli p) le_top), ?_⟩
      have i0 : Integrable (fun x : ℝ => x) (ENNReal.ofReal (1 - (p : ℝ)) • Measure.dirac (0 : ℝ)) :=
        (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
      have i1 : Integrable (fun x : ℝ => x) (ENNReal.ofReal (p : ℝ) • Measure.dirac (1 : ℝ)) :=
        (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
      simp only [Dist.law, bernoulliLaw]
      rw [integral_add_measure i0 i1, integral_smul_measure, integral_smul_measure,
        integral_dirac, integral_dirac]
      simp [ENNReal.toReal_ofReal h0]
    · simp at h
  | gamma k =>
    simp only [Dist.mean] at h
    split at h
    · rename_i hc
      obtain rfl := Option.some.inj h
      have hk : (0 : ℝ) < k := by exact_mod_cast hc
      have hmem := memLp_id_gammaMeasure hk 1
      rw [ENNReal.ofReal_one] at hmem
      exact ⟨memLp_one_iff_integrable.1 hmem, integral_id_gammaMeasure hk⟩
    · simp at h
  | categorical qs =>
    simp only [Dist.mean] at h
    split at h
    · rename_i hc
      obtain rfl := Option.some.inj h
      obtain ⟨_, hnn, _⟩ := catWellFormed_spec hc
      refine ⟨integrable_catLaw qs id, ?_⟩
      show ∫ x, x ∂catLaw qs = _
      rw [integral_catLaw hnn (fun x => x), catMean, ratSumTo_cast]
      refine Finset.sum_congr rfl fun i _ => ?_
      push_cast
      ring
    · simp at h

/-- Non-degeneracy of every primitive the checker flags as non-degenerate. -/
theorem Dist.lawNonDegenerate (d : Dist) (h : d.nonDegenerate = true) :
    LawNonDegenerate d.law := by
  cases d with
  | normal mu sigma =>
    simp only [Dist.nonDegenerate, decide_eq_true_eq] at h
    exact lawNonDegenerate_of_not_lawBounded (not_lawBounded_normal mu sigma h)
  | studentT nu =>
    simp only [Dist.nonDegenerate, decide_eq_true_eq] at h
    exact lawNonDegenerate_of_not_lawBounded (not_lawBounded_studentT h)
  | truncNormal mu sigma a b =>
    simp only [Dist.nonDegenerate, Bool.and_eq_true, decide_eq_true_eq] at h
    have := Dist.isProbabilityMeasure_law (.truncNormal mu sigma a b)
      (by simp [Dist.wellFormed, h.1, h.2])
    have := nullSingletonClass_gaussianReal (μ := (mu : ℝ)) (ratVar_ne_zero h.1)
    exact lawNonDegenerate_of_noAtoms fun c =>
      cond_absolutelyContinuous (measure_singleton c)
  | uniform a b =>
    simp only [Dist.nonDegenerate, decide_eq_true_eq] at h
    have := Dist.isProbabilityMeasure_law (.uniform a b) (by simp [Dist.wellFormed, h])
    exact lawNonDegenerate_of_noAtoms fun c =>
      cond_absolutelyContinuous (Real.volume_singleton (a := c))
  | bernoulli p =>
    simp only [Dist.nonDegenerate, Bool.and_eq_true, decide_eq_true_eq] at h
    have h0 : (0 : ℝ) < p := by exact_mod_cast h.1
    have h1 : (p : ℝ) < 1 := by exact_mod_cast h.2
    intro c hc
    simp only [Dist.law, bernoulliLaw, ae_add_measure_iff] at hc
    obtain ⟨hc0, hc1⟩ := hc
    have hc0' := (Measure.absolutelyContinuous_smul (by simpa using h1)).ae_le hc0
    have hc1' := (Measure.absolutelyContinuous_smul (by simpa using h0)).ae_le hc1
    have e0 := (ae_dirac_iff (p := fun x : ℝ => x = c) (measurableSet_singleton c)).1 hc0'
    have e1 := (ae_dirac_iff (p := fun x : ℝ => x = c) (measurableSet_singleton c)).1 hc1'
    norm_num [← e0] at e1
  | gamma k =>
    simp only [Dist.nonDegenerate, decide_eq_true_eq] at h
    have hk : (0 : ℝ) < k := by exact_mod_cast h
    have : IsProbabilityMeasure (Dist.gamma k).law :=
      Dist.isProbabilityMeasure_law _ (by simp [Dist.wellFormed, h])
    exact lawNonDegenerate_of_noAtoms fun c =>
      withDensity_absolutelyContinuous _ _ (Real.volume_singleton (a := c))
  | categorical qs =>
    simp only [Dist.nonDegenerate, catNonDegenerate, Bool.and_eq_true, List.any_eq_true,
      List.mem_range, decide_eq_true_eq] at h
    obtain ⟨hwf, i, hi, hqi, j, hj, hij, hqj⟩ := h
    intro c hc
    have key : ∀ k < qs.length, 0 < qs.getD k 0 → (k : ℝ) = c := by
      intro k hk hqk
      by_contra hne
      refine catLaw_singleton_ne_zero hk hqk (measure_mono_null (fun x hx => ?_) (ae_iff.1 hc))
      rw [mem_singleton_iff] at hx
      subst hx
      exact hne
    have := (key i hi hqi).trans (key j hj hqj).symm
    exact absurd (Nat.cast_injective this) hij.ne

theorem not_lawBounded_gamma (k : Rat) (hk : k > 0) : ¬ LawBounded (Dist.gamma k).law := by
  intro h
  obtain ⟨M, hM⟩ := exists_null_Ioi_of_lawBounded h
  have hm : Measurable (gammaPDF (k : ℝ) 1) := (measurable_gammaPDFReal _ 1).ennreal_ofReal
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  simp only [Dist.law, gammaMeasure] at hM
  rw [withDensity_apply_eq_zero' hm.aemeasurable] at hM
  have hsub : Ioi (max M 0) ⊆ {x | gammaPDF (k : ℝ) 1 x ≠ 0} ∩ Ioi M := by
    intro x hx
    have hx0 : 0 < x := lt_of_le_of_lt (le_max_right _ _) hx
    refine ⟨?_, mem_Ioi.2 (lt_of_le_of_lt (le_max_left _ _) hx)⟩
    simp only [mem_setOf_eq, gammaPDF, ne_eq, ENNReal.ofReal_eq_zero, not_le]
    simp only [gammaPDFReal, if_pos hx0.le]
    have := Real.Gamma_pos_of_pos hk'
    positivity
  have := measure_mono_null hsub hM
  simp at this

/-- Support in a finite interval gives essential boundedness. -/
lemma lawBounded_of_lawSupport {μ : Measure ℝ} {lo hi : Rat}
    (h : LawSupport μ ⟨.fin lo, .fin hi⟩) : LawBounded μ :=
  lawBounded_of_ae_Icc (a := lo) (b := hi) (by
    filter_upwards [h] with x hx
    exact ⟨hx.1, hx.2⟩)

theorem lawBounded_categorical (qs : List Rat) (h : catWellFormed qs = true) :
    LawBounded (Dist.categorical qs).law :=
  lawBounded_of_lawSupport (lo := 0) (hi := ((qs.length - 1 : ℕ) : Rat)) (Dist.lawSupport _ h)

/-- A set of positive mass outside the interval refutes support. -/
lemma not_lawSupport_of_pos {μ : Measure ℝ} {i : Interval} {S : Set ℝ}
    (hS : ∀ x ∈ S, ¬ i.Contains x) (hpos : μ S ≠ 0) : ¬ LawSupport μ i := by
  intro h
  refine hpos (measure_mono_null (fun x hx => ?_) (ae_iff.1 h))
  exact hS x hx

/-- A conditioned law `μ[|[a,b]]` with `volume ≪ μ` escapes `[lo, hi]` on a strict overhang. -/
lemma not_lawSupport_cond_Icc {μ : Measure ℝ} {a b : ℝ} {lo hi : Rat}
    (hac : (volume : Measure ℝ) ≪ μ) (hfin : μ (Icc a b) ≠ ∞) (hab : a < b)
    (h : a < lo ∨ (hi : ℝ) < b) :
    ¬ LawSupport (μ[|Icc a b]) ⟨.fin lo, .fin hi⟩ := by
  have key : ∀ t : Set ℝ, t ⊆ Icc a b → volume t ≠ 0 →
      (∀ x ∈ t, ¬ (⟨.fin lo, .fin hi⟩ : Interval).Contains x) →
      ¬ LawSupport (μ[|Icc a b]) ⟨.fin lo, .fin hi⟩ := by
    intro t hsub hvol hout
    refine not_lawSupport_of_pos hout ?_
    rw [ProbabilityTheory.cond_apply measurableSet_Icc, inter_eq_right.2 hsub]
    exact mul_ne_zero (ENNReal.inv_ne_zero.2 hfin) fun h0 => hvol (hac h0)
  rcases h with h | h
  · refine key (Ico a (min (lo : ℝ) b)) (fun x hx => ⟨hx.1, (hx.2.trans_le (min_le_right _ _)).le⟩) ?_ ?_
    · rw [Real.volume_Ico, Ne, ENNReal.ofReal_eq_zero, not_le]
      exact sub_pos.2 (lt_min h hab)
    · intro x hx hc
      exact absurd (hc.1 : (lo : ℝ) ≤ x) (not_le.2 (lt_of_lt_of_le hx.2 (min_le_left _ _)))
  · refine key (Ioc (max (hi : ℝ) a) b) (fun x hx => ⟨((le_max_right _ _).trans_lt hx.1).le, hx.2⟩) ?_ ?_
    · rw [Real.volume_Ioc, Ne, ENNReal.ofReal_eq_zero, not_le]
      exact sub_pos.2 (max_lt h hab)
    · intro x hx hc
      exact absurd (hc.2 : x ≤ (hi : ℝ)) (not_le.2 (lt_of_le_of_lt (le_max_left _ _) hx.1))

/-- `HasSupport(lo, hi)` fails for every primitive the checker flags as escaping `[lo, hi]`. -/
theorem Dist.not_lawSupport {d : Dist} {lo hi : Rat} (h : d.supportEscapes lo hi = true) :
    ¬ LawSupport d.law ⟨.fin lo, .fin hi⟩ := by
  cases d with
  | normal mu sigma =>
    simp only [Dist.supportEscapes, decide_eq_true_eq] at h
    exact fun hs => not_lawBounded_normal mu sigma h (lawBounded_of_lawSupport hs)
  | studentT nu =>
    simp only [Dist.supportEscapes, decide_eq_true_eq] at h
    exact fun hs => not_lawBounded_studentT h (lawBounded_of_lawSupport hs)
  | gamma k =>
    simp only [Dist.supportEscapes, decide_eq_true_eq] at h
    exact fun hs => not_lawBounded_gamma k h (lawBounded_of_lawSupport hs)
  | truncNormal mu sigma a b =>
    simp only [Dist.supportEscapes, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨hσ, hab⟩, hov⟩ := h
    have hab' : (a : ℝ) < b := by exact_mod_cast hab
    have hov' : (a : ℝ) < lo ∨ (hi : ℝ) < b := by
      rcases hov with h | h
      · exact Or.inl (by exact_mod_cast h)
      · exact Or.inr (by exact_mod_cast h)
    have : IsProbabilityMeasure (gaussianReal mu (ratVar sigma)) := inferInstance
    exact not_lawSupport_cond_Icc (volume_ac_gaussian mu hσ) (measure_ne_top _ _) hab' hov'
  | uniform a b =>
    simp only [Dist.supportEscapes, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
    obtain ⟨hab, hov⟩ := h
    have hab' : (a : ℝ) < b := by exact_mod_cast hab
    have hov' : (a : ℝ) < lo ∨ (hi : ℝ) < b := by
      rcases hov with h | h
      · exact Or.inl (by exact_mod_cast h)
      · exact Or.inr (by exact_mod_cast h)
    exact not_lawSupport_cond_Icc (Measure.AbsolutelyContinuous.rfl) (by simp [Real.volume_Icc])
      hab' hov'
  | bernoulli p =>
    simp only [Dist.supportEscapes, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨h0, h1⟩, hatoms⟩ := h
    have h0' : (0 : ℝ) ≤ p := by exact_mod_cast h0
    have h1' : (p : ℝ) ≤ 1 := by exact_mod_cast h1
    rcases hatoms with ⟨hp1, hout⟩ | ⟨hp0, hout⟩
    · have hp1' : (p : ℝ) < 1 := by exact_mod_cast hp1
      refine not_lawSupport_of_pos (S := {0}) ?_ ?_
      · intro x hx hc
        rw [mem_singleton_iff] at hx; subst hx
        rcases hout with h | h
        · have : (0 : ℝ) < lo := by exact_mod_cast h
          exact absurd (hc.1 : (lo : ℝ) ≤ 0) (not_le.2 this)
        · have : (hi : ℝ) < 0 := by exact_mod_cast h
          exact absurd (hc.2 : (0 : ℝ) ≤ hi) (not_le.2 this)
      · simp [Dist.law, bernoulliLaw, hp1']
    · have hp0' : (0 : ℝ) < p := by exact_mod_cast hp0
      refine not_lawSupport_of_pos (S := {1}) ?_ ?_
      · intro x hx hc
        rw [mem_singleton_iff] at hx; subst hx
        rcases hout with h | h
        · have : (1 : ℝ) < lo := by exact_mod_cast h
          exact absurd (hc.1 : (lo : ℝ) ≤ 1) (not_le.2 this)
        · have : (hi : ℝ) < 1 := by exact_mod_cast h
          exact absurd (hc.2 : (1 : ℝ) ≤ hi) (not_le.2 this)
      · simp [Dist.law, bernoulliLaw, hp0]
  | categorical qs =>
    simp only [Dist.supportEscapes, catEscapes, Bool.and_eq_true, List.any_eq_true,
      List.mem_range, Bool.or_eq_true, decide_eq_true_eq] at h
    obtain ⟨hwf, i, hik, hq, hout⟩ := h
    refine not_lawSupport_of_pos (S := {(i : ℝ)}) ?_ (catLaw_singleton_ne_zero hik hq)
    intro x hx hc
    rw [mem_singleton_iff] at hx; subst hx
    rcases hout with h | h
    · have : (i : ℝ) < lo := by exact_mod_cast h
      exact absurd (hc.1 : (lo : ℝ) ≤ i) (not_le.2 this)
    · have : (hi : ℝ) < i := by exact_mod_cast h
      exact absurd (hc.2 : (i : ℝ) ≤ hi) (not_le.2 this)

/-- `logistic(Normal)` charges every neighbourhood of `0` and `1`, so it cannot be
    supported in `[lo, hi]` with `lo > 0` or `hi < 1`. -/
theorem normal_logistic_not_strict (mu sigma lo hi : Rat) (hσ : sigma > 0)
    (hlohi : lo > 0 ∨ hi < 1) :
    ¬ ∀ᵐ x ∂(Dist.normal mu sigma).law, (⟨.fin lo, .fin hi⟩ : Interval).Contains (sigmoid x) := by
  intro hae
  have hac := volume_ac_gaussian mu hσ
  simp only [Interval.Contains, ExtRat.LeR, ExtRat.GeR, Dist.law] at hae
  rcases hlohi with hlo | hhi
  · have hloR : (0 : ℝ) < lo := by exact_mod_cast hlo
    obtain ⟨t, ht⟩ := (tendsto_sigmoid_atBot.eventually (gt_mem_nhds hloR)).exists
    have hnull : gaussianReal mu (ratVar sigma) (Iio t) = 0 := by
      rw [measure_eq_zero_iff_ae_notMem]
      filter_upwards [hae] with x hx hxt
      exact absurd hx.1 (not_le.2 (lt_trans (sigmoid_lt hxt) ht))
    simpa using hac hnull
  · have hhiR : (hi : ℝ) < 1 := by exact_mod_cast hhi
    obtain ⟨t, ht⟩ := (tendsto_sigmoid_atTop.eventually (lt_mem_nhds hhiR)).exists
    have hnull : gaussianReal mu (ratVar sigma) (Ioi t) = 0 := by
      rw [measure_eq_zero_iff_ae_notMem]
      filter_upwards [hae] with x hx hxt
      exact absurd hx.2 (not_le.2 (lt_trans ht (sigmoid_lt hxt)))
    simpa using hac hnull

-- ---------------------------------------------------------------------------
-- Full-support (both tails positive) and finite-MGF primitive laws
-- ---------------------------------------------------------------------------

lemma lawFullSupport_of_ac {μ : Measure ℝ} (hac : (volume : Measure ℝ) ≪ μ) :
    LawFullSupport μ := by
  intro M
  constructor
  · by_contra h0
    have hnull : μ (Iio (-M)) = 0 := le_antisymm (not_lt.1 h0) zero_le
    have := hac hnull
    simp at this
  · by_contra h0
    have hnull : μ (Ioi M) = 0 := le_antisymm (not_lt.1 h0) zero_le
    have := hac hnull
    simp at this

theorem lawFullSupport_normal (mu sigma : Rat) (hσ : sigma > 0) :
    LawFullSupport (Dist.normal mu sigma).law :=
  lawFullSupport_of_ac (volume_ac_gaussian mu hσ)

theorem lawFullSupport_studentT {ν : Rat} (hν : ν > 0) :
    LawFullSupport (Dist.studentT ν).law := by
  have hνR : (0 : ℝ) < ν := by exact_mod_cast hν
  have hsq : 0 < √(ν : ℝ) := Real.sqrt_pos.2 hνR
  have hmeas : Measurable fun y : ℝ => √(ν : ℝ) * y := by fun_prop
  have hac_shape : (volume : Measure ℝ) ≪ (tShape ν)[|univ] := by
    intro s hs
    rw [cond_tShape_eq, Measure.coe_smul, Pi.smul_apply, smul_eq_mul, mul_eq_zero] at hs
    rcases hs with hinv | hts
    · exact absurd hinv (ENNReal.inv_ne_zero.2 (tShape_univ_ne_top hνR))
    · unfold tShape at hts
      rw [withDensity_apply_eq_zero' (measurable_tKernel ν).ennreal_ofReal.aemeasurable] at hts
      have : {y : ℝ | ENNReal.ofReal (tKernel ν y) ≠ 0} ∩ s = s := by
        ext y; simp [tKernel_pos ν y]
      rwa [this] at hts
  intro M
  constructor
  · by_contra h0
    have hnull : studentTLaw ν (Iio (-M)) = 0 := le_antisymm (not_lt.1 h0) zero_le
    unfold studentTLaw at hnull
    rw [Measure.map_apply hmeas measurableSet_Iio] at hnull
    have hpre : (fun y : ℝ => √(ν : ℝ) * y) ⁻¹' Iio (-M) = Iio (-M / √(ν : ℝ)) := by
      ext y; simp [lt_div_iff₀' hsq]
    rw [hpre] at hnull
    have := hac_shape hnull
    simp at this
  · by_contra h0
    have hnull : studentTLaw ν (Ioi M) = 0 := le_antisymm (not_lt.1 h0) zero_le
    unfold studentTLaw at hnull
    rw [Measure.map_apply hmeas measurableSet_Ioi] at hnull
    have hpre : (fun y : ℝ => √(ν : ℝ) * y) ⁻¹' Ioi M = Ioi (M / √(ν : ℝ)) := by
      ext y; simp [div_lt_iff₀' hsq]
    rw [hpre] at hnull
    have := hac_shape hnull
    simp at this

theorem lawExpAllLp_normal (mu sigma : Rat) :
    LawExpAllLp (Dist.normal mu sigma).law := by
  intro t
  simpa [Dist.law] using integrable_exp_mul_gaussianReal (μ := (mu : ℝ)) (v := ratVar sigma) t

-- ---------------------------------------------------------------------------
-- Symmetry about 0 and exact second moments (`Tier 0`)
-- ---------------------------------------------------------------------------

lemma studentTLaw_map_neg {ν : ℝ} : (studentTLaw ν).map (fun x : ℝ => -x) = studentTLaw ν := by
  have hts : (tShape ν).map (fun x : ℝ => -x) = tShape ν := by
    ext s hs
    rw [Measure.map_apply measurable_neg hs, tShape,
      withDensity_apply _ (hs.preimage measurable_neg), withDensity_apply _ hs]
    have h1 := lintegral_map (μ := (volume : Measure ℝ))
      (f := s.indicator (fun x => ENNReal.ofReal (tKernel ν x)))
      (g := fun y : ℝ => -y)
      ((measurable_tKernel ν).ennreal_ofReal.indicator hs) measurable_neg
    rw [Measure.map_neg_eq_self] at h1
    rw [← lintegral_indicator (hs.preimage measurable_neg), ← lintegral_indicator hs, h1]
    congr 1; ext y
    by_cases hy : -y ∈ s <;> simp [Set.indicator, hy, tKernel_neg]
  have hcond : ((tShape ν)[|univ]).map (fun y : ℝ => -y) = (tShape ν)[|univ] :=
    cond_map_neg hts (by simp) MeasurableSet.univ
  unfold studentTLaw
  rw [Measure.map_map measurable_neg (by fun_prop)]
  have hcomp : (Neg.neg ∘ fun y : ℝ => √ν * y) = (fun y : ℝ => √ν * y) ∘ (fun y : ℝ => -y) := by
    funext y; simp [Function.comp, mul_neg]
  rw [hcomp, ← Measure.map_map (by fun_prop) measurable_neg, hcond]

theorem Dist.lawSymZero (d : Dist) (h : d.isSymZero = true) : LawSymZero d.law := by
  cases d with
  | normal mu sigma =>
    simp only [Dist.isSymZero, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    rcases h with ⟨_, rfl⟩
    simpa [LawSymZero, Dist.law] using gaussianReal_map_neg (μ := (0 : ℝ)) (v := ratVar sigma)
  | truncNormal mu sigma a b =>
    simp only [Dist.isSymZero, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    rcases h with ⟨⟨⟨_, _⟩, rfl⟩, rfl⟩
    simp only [LawSymZero, Dist.law, Rat.cast_zero, Rat.cast_neg]
    exact cond_map_neg (by simpa using gaussianReal_map_neg (μ := (0 : ℝ)) (v := ratVar sigma))
      (neg_preimage_Icc_symm _) measurableSet_Icc
  | studentT nu =>
    exact studentTLaw_map_neg
  | uniform a b =>
    simp only [Dist.isSymZero, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    rcases h with ⟨_, rfl⟩
    simp only [LawSymZero, Dist.law, Rat.cast_neg]
    exact cond_map_neg (Measure.map_neg_eq_self (volume : Measure ℝ)) (neg_preimage_Icc_symm _) measurableSet_Icc
  | bernoulli _ => simp [Dist.isSymZero] at h
  | gamma _ => simp [Dist.isSymZero] at h
  | categorical _ => simp [Dist.isSymZero] at h

lemma integral_sq_gammaMeasure {k : ℝ} (hk : 0 < k) :
    ∫ x, x * x ∂gammaMeasure k 1 = k * (k + 1) := by
  rw [integral_gammaMeasure hk (fun x => x * x)]
  have h1 : ∫ x in Ioi (0 : ℝ), x * x * (x ^ (k - 1) * Real.exp (-x)) = Real.Gamma (k + 2) := by
    rw [Real.Gamma_eq_integral (by linarith)]
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
    have hx0 : (0 : ℝ) < x := hx
    have hpow : x ^ (k - 1) * x * x = x ^ (k + 2 - 1) := by
      rw [← Real.rpow_add_one hx0.ne', ← Real.rpow_add_one hx0.ne']
      congr 1; ring
    calc x * x * (x ^ (k - 1) * Real.exp (-x))
        = (x ^ (k - 1) * x * x) * Real.exp (-x) := by ring
      _ = x ^ (k + 2 - 1) * Real.exp (-x) := by rw [hpow]
      _ = Real.exp (-x) * x ^ (k + 2 - 1) := by ring
  rw [h1, show k + 2 = (k + 1) + 1 by ring, Real.Gamma_add_one (by linarith),
    Real.Gamma_add_one hk.ne']
  field_simp [(Real.Gamma_pos_of_pos hk).ne']

lemma integral_sq_tKernel {ν : ℝ} (hν : 2 < ν) :
    (ν - 2) * ∫ y : ℝ, y * y * tKernel ν y = ∫ y : ℝ, tKernel ν y := by
  have hν0 : 0 < ν := by linarith
  have hint0 : Integrable (tKernel ν) volume := integrable_tKernel hν0
  have hint2 : Integrable (fun y : ℝ => y * y * tKernel ν y) volume := by
    have h := (integrable_rpow_mul_tKernel_iff (s := 2) hν0 (by norm_num)).2 (by linarith)
    refine h.congr (ae_of_all _ fun y => ?_)
    have : ‖y‖ ^ (2 : ℝ) = y * y := by
      rw [Real.rpow_two, Real.norm_eq_abs, sq_abs, sq]
    dsimp only; rw [this]
  let f : ℝ → ℝ := fun y => y * (1 + y ^ 2) ^ (-(ν - 1) / 2)
  let f' : ℝ → ℝ := fun y => tKernel ν y - (ν - 2) * (y * y * tKernel ν y)
  have hderiv : ∀ y : ℝ, HasDerivAt f (f' y) y := by
    intro y
    have hpos : 0 < 1 + y ^ 2 := by positivity
    have h1 : HasDerivAt (fun t : ℝ => 1 + t ^ 2) (2 * y) y := by
      simpa using (hasDerivAt_pow 2 y).const_add 1
    have h2 := h1.rpow_const (p := -(ν - 1) / 2) (Or.inl hpos.ne')
    have h3 := (hasDerivAt_id y).mul h2
    refine h3.congr_deriv ?_
    have hexp1 : -(ν - 1) / 2 - 1 = -(ν + 1) / 2 := by ring
    have hexp2 : -(ν - 1) / 2 = -(ν + 1) / 2 + 1 := by ring
    have hrpow : (1 + y ^ 2) ^ (-(ν - 1) / 2) = (1 + y ^ 2) ^ (-(ν + 1) / 2) * (1 + y ^ 2) := by
      rw [hexp2, Real.rpow_add_one hpos.ne']
    have htk : tKernel ν y = (1 + y ^ 2) ^ (-(ν + 1) / 2) := by
      simp [tKernel, Real.norm_eq_abs, sq_abs]
    simp only [f', id_eq, one_mul, hexp1, hrpow, htk]
    ring
  have hbound : ∀ y : ℝ, y ≠ 0 → ‖f y‖ ≤ |y| ^ (2 - ν) := by
    intro y hy
    have hya : 0 < |y| := abs_pos.2 hy
    have h1 : |y| ^ 2 ≤ 1 + y ^ 2 := by rw [sq_abs]; linarith
    have hneg : -(ν - 1) / 2 ≤ 0 := by linarith
    have hle : (1 + y ^ 2) ^ (-(ν - 1) / 2) ≤ (|y| ^ 2) ^ (-(ν - 1) / 2) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) h1 hneg
    have hsimp : (|y| ^ 2) ^ (-(ν - 1) / 2) = |y| ^ (1 - ν) := by
      rw [← Real.rpow_natCast |y| 2, ← Real.rpow_mul hya.le]
      congr 1; push_cast; ring
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos (by positivity) _)]
    calc |y| * (1 + y ^ 2) ^ (-(ν - 1) / 2)
        ≤ |y| * |y| ^ (1 - ν) := mul_le_mul_of_nonneg_left (hsimp ▸ hle) hya.le
      _ = |y| ^ (1 : ℝ) * |y| ^ (1 - ν) := by rw [Real.rpow_one]
      _ = |y| ^ (2 - ν) := by rw [← Real.rpow_add hya]; congr 1; ring
  have htop : Filter.Tendsto f Filter.atTop (nhds 0) := by
    refine squeeze_zero_norm' ?_ (tendsto_rpow_neg_atTop (show (0 : ℝ) < ν - 2 by linarith))
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with y hy
    have := hbound y hy.ne'
    simpa [abs_of_pos hy, neg_sub] using this
  have hbot : Filter.Tendsto f Filter.atBot (nhds 0) := by
    have hneg : Filter.Tendsto (fun y : ℝ => (-y) ^ (-(ν - 2))) Filter.atBot (nhds 0) :=
      (tendsto_rpow_neg_atTop (show (0 : ℝ) < ν - 2 by linarith)).comp Filter.tendsto_neg_atBot_atTop
    refine squeeze_zero_norm' ?_ hneg
    filter_upwards [Filter.eventually_lt_atBot (0 : ℝ)] with y hy
    have := hbound y hy.ne
    simpa [abs_of_neg hy, neg_sub] using this
  have hftc := MeasureTheory.integral_of_hasDerivAt_of_tendsto hderiv
    (hint0.sub (hint2.const_mul _)) hbot htop
  rw [sub_self, integral_sub hint0 (hint2.const_mul _), integral_const_mul] at hftc
  linarith

theorem Dist.lawHasSecondMean (d : Dist) {m : Rat} (h : d.secondMoment = some m) :
    LawHasSecondMean d.law m := by
  cases d with
  | normal mu sigma =>
    simp only [Dist.secondMoment] at h
    split at h
    · rename_i hσ
      obtain rfl := Option.some.inj h
      have h2 : MemLp id 2 (gaussianReal (mu : ℝ) (ratVar sigma)) := memLp_id_gaussianReal 2
      have hint_sq : Integrable (fun x : ℝ => x * x) (gaussianReal (mu : ℝ) (ratVar sigma)) :=
        h2.integrable_mul h2
      have hint_id : Integrable (fun x : ℝ => x) (gaussianReal (mu : ℝ) (ratVar sigma)) :=
        memLp_one_iff_integrable.1 (memLp_id_gaussianReal 1)
      refine ⟨hint_sq, ?_⟩
      have hv : variance id (gaussianReal (mu : ℝ) (ratVar sigma)) = (ratVar sigma : ℝ) :=
        variance_id_gaussianReal
      rw [variance_eq_integral measurable_id.aemeasurable] at hv
      simp only [id_eq] at hv
      rw [integral_id_gaussianReal] at hv
      have hexp : (fun x : ℝ => (x - (mu : ℝ)) ^ 2) =
          fun x : ℝ => x * x - 2 * (mu : ℝ) * x + (mu : ℝ) ^ 2 := by
        funext x; ring
      have hint_2id : Integrable (fun x : ℝ => 2 * (mu : ℝ) * x)
          (gaussianReal (mu : ℝ) (ratVar sigma)) :=
        hint_id.const_mul (2 * (mu : ℝ))
      have hint_sub : Integrable (fun x : ℝ => x * x - 2 * (mu : ℝ) * x)
          (gaussianReal (mu : ℝ) (ratVar sigma)) :=
        hint_sq.sub hint_2id
      rw [hexp, integral_add hint_sub (integrable_const _),
        integral_sub hint_sq hint_2id, integral_const_mul,
        integral_id_gaussianReal, integral_const] at hv
      rw [Measure.real_def, measure_univ, ENNReal.toReal_one] at hv
      have hrv : ((ratVar sigma : ℝ≥0) : ℝ) = (sigma : ℝ) * (sigma : ℝ) := by
        simp [ratVar, sq]; rfl
      rw [hrv] at hv
      simp only [Dist.law, one_smul, sq] at hv ⊢
      push_cast
      linarith
    · simp at h
  | truncNormal _ _ _ _ => simp [Dist.secondMoment] at h
  | studentT nu =>
    simp only [Dist.secondMoment] at h
    split at h
    · rename_i hnu
      obtain rfl := Option.some.inj h
      have hnu0 : nu > 0 := by linarith
      have hnuR : (2 : ℝ) < nu := by exact_mod_cast hnu
      have hnuR0 : (0 : ℝ) < nu := by linarith
      have h2 : LawInLp (studentTLaw nu) 2 :=
        (lawInLp_studentT_iff hnu0 (by norm_num)).2 hnu
      have h2' : MemLp id 2 (studentTLaw nu) := by
        simpa [LawInLp] using h2
      refine ⟨h2'.integrable_mul h2', ?_⟩
      simp only [Dist.law, studentTLaw]
      rw [integral_map (φ := fun y : ℝ => √(nu : ℝ) * y) (f := fun x : ℝ => x * x) (by fun_prop)
          (measurable_id'.mul measurable_id').aestronglyMeasurable]
      have hmul : (fun y : ℝ => (√(nu : ℝ) * y) * (√(nu : ℝ) * y)) =
          fun y : ℝ => (nu : ℝ) * (y * y) := by
        funext y
        calc (√(nu : ℝ) * y) * (√(nu : ℝ) * y)
            = (√(nu : ℝ) * √(nu : ℝ)) * (y * y) := by ring
          _ = (nu : ℝ) * (y * y) := by rw [Real.mul_self_sqrt hnuR0.le]
      rw [hmul, integral_const_mul, cond_tShape_eq, integral_smul_measure]
      have hZ_eq : (tShape nu univ).toReal = ∫ y : ℝ, tKernel nu y := by
        rw [tShape, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
          ← ofReal_integral_eq_lintegral_ofReal (integrable_tKernel hnuR0)
            (ae_of_all _ fun y => (tKernel_pos nu y).le),
          ENNReal.toReal_ofReal (integral_nonneg fun y => (tKernel_pos nu y).le)]
      have hZ_pos : 0 < ∫ y : ℝ, tKernel nu y := by
        rw [← hZ_eq]
        exact ENNReal.toReal_pos (tShape_univ_ne_zero nu) (tShape_univ_ne_top hnuR0)
      have hint_tShape : ∫ y : ℝ, y * y ∂tShape nu = ∫ y : ℝ, y * y * tKernel nu y := by
        rw [tShape, integral_withDensity_eq_integral_toReal_smul (measurable_tKernel nu).ennreal_ofReal
          (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
        congr 1; funext y
        rw [ENNReal.toReal_ofReal (tKernel_pos nu y).le, smul_eq_mul, mul_comm]
      rw [hint_tShape, smul_eq_mul, ENNReal.toReal_inv, hZ_eq]
      have hibp := integral_sq_tKernel hnuR
      have hne : ((nu : ℝ) - 2) ≠ 0 := by linarith
      have hdiv : ∫ y : ℝ, y * y * tKernel nu y = (∫ y : ℝ, tKernel nu y) / ((nu : ℝ) - 2) := by
        rw [eq_div_iff hne]; linarith
      rw [hdiv]
      push_cast
      field_simp [hne, hZ_pos.ne']
    · simp at h
  | uniform a b =>
    simp only [Dist.secondMoment] at h
    split at h
    · rename_i hc
      obtain rfl := Option.some.inj h
      have hab : (a : ℝ) < b := by exact_mod_cast hc
      have hba : (0 : ℝ) < (b : ℝ) - a := sub_pos.mpr hab
      have := Dist.isProbabilityMeasure_law (.uniform a b) (by simp [Dist.wellFormed, hc])
      have h2 : MemLp id 2 (Dist.uniform a b).law := by
        simpa [LawInLp] using lawInLp_of_lawBounded 2 (lawBounded_uniform a b)
      refine ⟨h2.integrable_mul h2, ?_⟩
      simp only [Dist.law, ProbabilityTheory.cond, integral_smul_measure, smul_eq_mul]
      rw [Real.volume_Icc, ENNReal.toReal_inv, ENNReal.toReal_ofReal hba.le,
        MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab.le]
      have hsq : (fun x : ℝ => x * x) = fun x : ℝ => x ^ 2 := by funext x; ring
      rw [hsq, integral_pow]
      push_cast
      field_simp [hba.ne']
      ring
    · simp at h
  | bernoulli p =>
    simp only [Dist.secondMoment] at h
    split at h
    · rename_i hc
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      obtain rfl := Option.some.inj h
      have h0 : (0 : ℝ) ≤ p := by exact_mod_cast hc.1
      have h1 : (p : ℝ) ≤ 1 := by exact_mod_cast hc.2
      have : IsProbabilityMeasure (Dist.bernoulli p).law := isProbabilityMeasure_bernoulliLaw h0 h1
      have h2 : MemLp id 2 (Dist.bernoulli p).law :=
        MemLp.mono_exponent (lawBounded_bernoulli p) le_top
      refine ⟨h2.integrable_mul h2, ?_⟩
      have i0 : Integrable (fun x : ℝ => x * x)
          (ENNReal.ofReal (1 - (p : ℝ)) • Measure.dirac (0 : ℝ)) :=
        (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
      have i1 : Integrable (fun x : ℝ => x * x)
          (ENNReal.ofReal (p : ℝ) • Measure.dirac (1 : ℝ)) :=
        (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
      simp only [Dist.law, bernoulliLaw]
      rw [integral_add_measure i0 i1, integral_smul_measure, integral_smul_measure,
        integral_dirac, integral_dirac]
      simp [ENNReal.toReal_ofReal h0]
    · simp at h
  | gamma k =>
    simp only [Dist.secondMoment] at h
    split at h
    · rename_i hc
      obtain rfl := Option.some.inj h
      have hk : (0 : ℝ) < k := by exact_mod_cast hc
      have h2 : MemLp id 2 (gammaMeasure (k : ℝ) 1) := by
        simpa using memLp_id_gammaMeasure hk 2
      refine ⟨h2.integrable_mul h2, ?_⟩
      simpa [Dist.law] using integral_sq_gammaMeasure hk
    · simp at h
  | categorical qs =>
    simp only [Dist.secondMoment] at h
    split at h
    · rename_i hc
      obtain rfl := Option.some.inj h
      obtain ⟨_, hnn, _⟩ := catWellFormed_spec hc
      refine ⟨integrable_catLaw qs (fun x => x * x), ?_⟩
      show ∫ x, x * x ∂catLaw qs = _
      rw [integral_catLaw hnn (fun x => x * x), catSecond, ratSumTo_cast]
      refine Finset.sum_congr rfl fun i _ => ?_
      push_cast
      ring
    · simp at h

end DGPType
