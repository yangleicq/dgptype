import Mathlib

/-!
# DGPType.Model.RegMEst

Generic, expression-free identification arguments for population regression coefficients.
On a probability space `(Ω, P)` with regressor vector `X : Fin N → Ω → ℝ` (including the constant
`1`) and response `y = Σ βs_l X_l + ε`, the *population score equations* of a loss with score
function `ψ` are `E[X_k ψ(y - Σ β_l X_l)] = 0` for all `k`.

* `ols_score_iff` (`ψ = id`, `X, ε ∈ L²`, `E[X_k ε] = 0`): the unique root is `βs`.
* `mest_score_iff` (`ψ` monotone, odd, positive on `(0, ∞)`, bounded — the sign (median
  regression) and the clipped identity (Huber): `X ∈ L¹`, `ε` symmetric about `0` with mass near
  `0` and independent of the regressors): the unique root is `βs`.

Uniqueness is the "affinely independent regressors" hypothesis `hAI`.
-/

open MeasureTheory ProbabilityTheory

namespace DGPType.Model

section Generic

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The linear form `Σ δ_l X_l`. -/
def lin {N : ℕ} (δ : Fin N → ℝ) (X : Fin N → Ω → ℝ) : Ω → ℝ := fun ω => ∑ l, δ l * X l ω

/-- `β` solves the population score equations `E[X_k ψ(y - Σ β_l X_l)] = 0`. -/
def ScoreRoot {N : ℕ} (ψ : ℝ → ℝ) (X : Fin N → Ω → ℝ) (y : Ω → ℝ) (P : Measure Ω)
    (β : Fin N → ℝ) : Prop :=
  ∀ k, ∫ ω, X k ω * ψ (y ω - ∑ l, β l * X l ω) ∂P = 0

/-- The score equations have a unique root `β`, and its coordinate `j` is `v`. -/
def CoefIs {N : ℕ} (ψ : ℝ → ℝ) (X : Fin N → Ω → ℝ) (y : Ω → ℝ) (P : Measure Ω) (j : ℕ)
    (v : ℝ) : Prop :=
  ∃ β, ScoreRoot ψ X y P β ∧ (∀ β', ScoreRoot ψ X y P β' → β' = β) ∧ ∃ h : j < N, β ⟨j, h⟩ = v

lemma coefIs_iff {N : ℕ} {ψ : ℝ → ℝ} {X : Fin N → Ω → ℝ} {y : Ω → ℝ} {P : Measure Ω}
    (βs : Fin N → ℝ) (hroot : ∀ β, ScoreRoot ψ X y P β ↔ β = βs) (j : ℕ) (v : ℝ) :
    CoefIs ψ X y P j v ↔ ∃ h : j < N, βs ⟨j, h⟩ = v := by
  constructor
  · rintro ⟨β, hβ, -, h, hv⟩
    have := (hroot β).1 hβ
    subst this
    exact ⟨h, hv⟩
  · rintro ⟨h, hv⟩
    exact ⟨βs, (hroot βs).2 rfl, fun β' hb => (hroot β').1 hb, h, hv⟩

lemma resid_eq {N : ℕ} (X : Fin N → Ω → ℝ) (y ε : Ω → ℝ) (βs β : Fin N → ℝ)
    (hy : ∀ ω, y ω = ∑ l, βs l * X l ω + ε ω) (ω : Ω) :
    y ω - ∑ l, β l * X l ω = ε ω + lin (fun l => βs l - β l) X ω := by
  rw [hy ω]
  simp only [lin, sub_mul, Finset.sum_sub_distrib]
  ring

lemma measurable_lin {N : ℕ} {δ : Fin N → ℝ} {X : Fin N → Ω → ℝ} (hX : ∀ k, Measurable (X k)) :
    Measurable (lin δ X) :=
  Finset.measurable_sum _ fun l _ => (hX l).const_mul _

variable {P : Measure Ω} [IsProbabilityMeasure P]

/-- Ordinary least squares: with `X ∈ L²`, `ε ∈ L²` orthogonal to every `X_k`, and affinely
independent regressors, the normal equations have the unique root `βs`. -/
lemma ols_score_iff {N : ℕ} (X : Fin N → Ω → ℝ) (y ε : Ω → ℝ) (βs : Fin N → ℝ)
    (hX : ∀ k, MemLp (X k) 2 P) (hε : MemLp ε 2 P) (hort : ∀ k, ∫ ω, X k ω * ε ω ∂P = 0)
    (hy : ∀ ω, y ω = ∑ l, βs l * X l ω + ε ω)
    (hAI : ∀ δ : Fin N → ℝ, lin δ X =ᵐ[P] 0 → δ = 0) :
    ∀ β, ScoreRoot id X y P β ↔ β = βs := by
  intro β
  have hWL : MemLp (lin (fun l => βs l - β l) X) 2 P :=
    memLp_finsetSum _ fun l _ => (hX l).const_mul _
  have hXW : ∀ k, Integrable (fun ω => X k ω * lin (fun l => βs l - β l) X ω) P :=
    fun k => (hX k).integrable_mul hWL
  have hXε : ∀ k, Integrable (fun ω => X k ω * ε ω) P := fun k => (hX k).integrable_mul hε
  have hscore : ∀ k, ∫ ω, X k ω * id (y ω - ∑ l, β l * X l ω) ∂P =
      ∫ ω, X k ω * lin (fun l => βs l - β l) X ω ∂P := by
    intro k
    simp only [id, resid_eq X y ε βs β hy, mul_add]
    rw [integral_add (hXε k) (hXW k), hort k, zero_add]
  constructor
  · intro hroot
    have h0 : ∀ k, ∫ ω, X k ω * lin (fun l => βs l - β l) X ω ∂P = 0 :=
      fun k => (hscore k).symm.trans (hroot k)
    have hsq : ∫ ω, lin (fun l => βs l - β l) X ω * lin (fun l => βs l - β l) X ω ∂P = 0 := by
      have : (fun ω => lin (fun l => βs l - β l) X ω * lin (fun l => βs l - β l) X ω) =
          fun ω => ∑ k, (βs k - β k) * (X k ω * lin (fun l => βs l - β l) X ω) := by
        funext ω
        show (∑ l, (βs l - β l) * X l ω) * lin (fun l => βs l - β l) X ω = _
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun k _ => mul_assoc _ _ _
      rw [this, integral_finsetSum _ fun k _ => (hXW k).const_mul _]
      exact Finset.sum_eq_zero fun k _ => by rw [integral_const_mul, h0 k, mul_zero]
    have hae := (integral_eq_zero_iff_of_nonneg (fun ω => mul_self_nonneg _)
      (hWL.integrable_mul hWL)).1 hsq
    have hW0 : lin (fun l => βs l - β l) X =ᵐ[P] 0 := by
      filter_upwards [hae] with ω hω
      exact mul_self_eq_zero.1 hω
    have hδ := hAI _ hW0
    funext l
    have := congrFun hδ l
    simp only [Pi.zero_apply] at this
    linarith
  · intro h k
    rw [hscore k]
    have hW0 : lin (fun l => βs l - β l) X = fun _ => 0 := by
      funext ω
      simp [lin, h]
    rw [hW0]
    simp

-- ---------------------------------------------------------------------------
-- M-estimation with a bounded monotone odd score
-- ---------------------------------------------------------------------------

section MEst

variable (ψ : ℝ → ℝ)

lemma psi_zero (hodd : ∀ t, ψ (-t) = -ψ t) : ψ 0 = 0 := by
  have := hodd 0
  simp at this
  linarith

lemma psi_nonneg_of_nonneg (hm : Monotone ψ) (hodd : ∀ t, ψ (-t) = -ψ t) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ ψ t := by
  have := hm ht
  rwa [psi_zero ψ hodd] at this

lemma psi_pair_nonneg_aux (hm : Monotone ψ) (hodd : ∀ t, ψ (-t) = -ψ t) {w s : ℝ} (hw : 0 ≤ w)
    (hs : 0 ≤ s) : 0 ≤ ψ (w + s) + ψ (w - s) := by
  have h1 : 0 ≤ ψ (w + s) := psi_nonneg_of_nonneg ψ hm hodd (by linarith)
  by_cases h : 0 ≤ w - s
  · exact add_nonneg h1 (psi_nonneg_of_nonneg ψ hm hodd h)
  · have h2 : ψ (w - s) = -ψ (s - w) := by
      rw [← hodd]; congr 1; ring
    have h3 : ψ (s - w) ≤ ψ (w + s) := hm (by linarith)
    rw [h2]; linarith

lemma psi_pair_nonneg (hm : Monotone ψ) (hodd : ∀ t, ψ (-t) = -ψ t) {w : ℝ} (hw : 0 ≤ w)
    (s : ℝ) : 0 ≤ ψ (w + s) + ψ (w - s) := by
  rcases le_total 0 s with hs | hs
  · exact psi_pair_nonneg_aux ψ hm hodd hw hs
  · have := psi_pair_nonneg_aux ψ hm hodd hw (s := -s) (by linarith)
    have e1 : w + -s = w - s := by ring
    have e2 : w - -s = w + s := by ring
    rw [e1, e2] at this
    linarith

/-- `w * (ψ(s + w) + ψ(-s + w)) ≥ 0`. -/
lemma psi_G_nonneg (hm : Monotone ψ) (hodd : ∀ t, ψ (-t) = -ψ t) (w s : ℝ) :
    0 ≤ w * (ψ (s + w) + ψ (-s + w)) := by
  rcases le_total 0 w with hw | hw
  · apply mul_nonneg hw
    have := psi_pair_nonneg ψ hm hodd hw s
    have e1 : s + w = w + s := by ring
    have e2 : -s + w = w - s := by ring
    rw [e1, e2]; exact this
  · have := psi_pair_nonneg ψ hm hodd (w := -w) (by linarith) s
    have e1 : ψ (s + w) = -ψ (-w - s) := by rw [← hodd]; congr 1; ring
    have e2 : ψ (-s + w) = -ψ (-w + s) := by rw [← hodd]; congr 1; ring
    have e3 : -w + s = -w + s := rfl
    rw [e1, e2]
    have e4 : -w - s = -w - s := rfl
    nlinarith

lemma psi_G_pos (hodd : ∀ t, ψ (-t) = -ψ t) (hpos : ∀ t, 0 < t → 0 < ψ t) {w s : ℝ}
    (hw : w ≠ 0) (hs : |s| < |w|) : 0 < w * (ψ (s + w) + ψ (-s + w)) := by
  rcases lt_or_gt_of_ne hw with hneg | hposw
  · rw [abs_of_neg hneg] at hs
    have hs' := abs_lt.1 hs
    have a1 : ψ (s + w) = -ψ (-(s + w)) := by rw [← hodd]; simp
    have a2 : ψ (-s + w) = -ψ (-(-s + w)) := by rw [← hodd]; simp
    have p1 := hpos (-(s + w)) (by linarith)
    have p2 := hpos (-(-s + w)) (by linarith)
    rw [a1, a2]
    nlinarith
  · rw [abs_of_pos hposw] at hs
    have hs' := abs_lt.1 hs
    have p1 := hpos (s + w) (by linarith)
    have p2 := hpos (-s + w) (by linarith)
    exact mul_pos hposw (add_pos p1 p2)

variable {ψ}

/-- Core of the M-estimation argument: if `ε` is symmetric, independent of `W`, and charges every
neighbourhood of `0`, then `E[W ψ(ε + W)] = 0` forces `W = 0` a.s. -/
lemma mest_core (hm : Monotone ψ) (hodd : ∀ t, ψ (-t) = -ψ t) (hpos : ∀ t, 0 < t → 0 < ψ t)
    {B : ℝ} (hB : ∀ t, |ψ t| ≤ B) {ε W : Ω → ℝ} (hεm : Measurable ε) (hWm : Measurable W)
    (hWi : Integrable W P) (hind : IndepFun ε W P)
    (hsym : P.map ε = P.map (fun ω => -ε ω)) (hloc : ∀ w : ℝ, 0 < w → 0 < P {ω | |ε ω| < w})
    (h0 : ∫ ω, W ω * ψ (ε ω + W ω) ∂P = 0) : W =ᵐ[P] 0 := by
  have hψm : Measurable ψ := hm.measurable
  have hεm' : Measurable (fun ω => -ε ω) := hεm.neg
  -- integrability of both terms
  have hI1 : Integrable (fun ω => W ω * ψ (ε ω + W ω)) P := by
    refine hWi.mul_bdd (c := B) (hψm.comp (hεm.add hWm)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω => ?_)
    simpa [Real.norm_eq_abs] using hB _
  have hI2 : Integrable (fun ω => W ω * ψ (-ε ω + W ω)) P := by
    refine hWi.mul_bdd (c := B) (hψm.comp (hεm'.add hWm)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω => ?_)
    simpa [Real.norm_eq_abs] using hB _
  -- reflection of ε
  have hind' : IndepFun (fun ω => -ε ω) W P :=
    hind.comp (φ := fun x : ℝ => -x) (ψ := id) measurable_neg measurable_id
  have hmap : P.map (fun ω => (ε ω, W ω)) = P.map (fun ω => (-ε ω, W ω)) := by
    rw [(indepFun_iff_map_prod_eq_prod_map_map hεm.aemeasurable hWm.aemeasurable).1 hind,
      (indepFun_iff_map_prod_eq_prod_map_map hεm'.aemeasurable hWm.aemeasurable).1 hind', ← hsym]
  have hHm : Measurable (fun p : ℝ × ℝ => p.2 * ψ (p.1 + p.2)) :=
    measurable_snd.mul (hψm.comp (measurable_fst.add measurable_snd))
  have e1 : ∫ ω, W ω * ψ (ε ω + W ω) ∂P =
      ∫ p, p.2 * ψ (p.1 + p.2) ∂(P.map (fun ω => (ε ω, W ω))) :=
    (integral_map (hεm.prodMk hWm).aemeasurable hHm.aestronglyMeasurable).symm
  have e2 : ∫ ω, W ω * ψ (-ε ω + W ω) ∂P =
      ∫ p, p.2 * ψ (p.1 + p.2) ∂(P.map (fun ω => (-ε ω, W ω))) :=
    (integral_map (hεm'.prodMk hWm).aemeasurable hHm.aestronglyMeasurable).symm
  have hEq : ∫ ω, W ω * ψ (-ε ω + W ω) ∂P = 0 := by rw [e2, ← hmap, ← e1, h0]
  -- the symmetrised integrand
  set G : Ω → ℝ := fun ω => W ω * ψ (ε ω + W ω) + W ω * ψ (-ε ω + W ω) with hG
  have hGi : Integrable G P := hI1.add hI2
  have hG0 : 0 ≤ G := fun ω => by
    have := psi_G_nonneg ψ hm hodd (W ω) (ε ω)
    simp only [hG, Pi.zero_apply]
    nlinarith
  have hGint : ∫ ω, G ω ∂P = 0 := by
    simp only [hG]
    rw [integral_add hI1 hI2, h0, hEq, add_zero]
  have hGae : G =ᵐ[P] 0 := (integral_eq_zero_iff_of_nonneg hG0 hGi).1 hGint
  by_contra hne
  -- some level δ has positive mass
  have hδ : ∃ δ : ℝ, 0 < δ ∧ 0 < P {ω | δ < |W ω|} := by
    by_contra hall
    push Not at hall
    apply hne
    have hz : ∀ n : ℕ, P {ω | 1 / ((n : ℝ) + 1) < |W ω|} = 0 := fun n =>
      le_antisymm (hall _ (by positivity)) bot_le
    have hU : P (⋃ n : ℕ, {ω | 1 / ((n : ℝ) + 1) < |W ω|}) = 0 := measure_iUnion_null hz
    rw [Filter.EventuallyEq, ae_iff]
    refine measure_mono_null (fun ω hω => ?_) hU
    simp only [Set.mem_setOf_eq, Pi.zero_apply] at hω
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (abs_pos.2 hω)
    exact Set.mem_iUnion.2 ⟨n, hn⟩
  obtain ⟨δ, hδ0, hδP⟩ := hδ
  have hsA : MeasurableSet {x : ℝ | |x| < δ} := measurableSet_lt measurable_abs measurable_const
  have hsB : MeasurableSet {x : ℝ | δ < |x|} := measurableSet_lt measurable_const measurable_abs
  have hprod := hind.measure_inter_preimage_eq_mul _ _ hsA hsB
  have hposM : 0 < P ((ε ⁻¹' {x : ℝ | |x| < δ}) ∩ (W ⁻¹' {x : ℝ | δ < |x|})) := by
    rw [hprod]
    exact ENNReal.mul_pos (hloc δ hδ0).ne' hδP.ne'
  have hzero : P ((ε ⁻¹' {x : ℝ | |x| < δ}) ∩ (W ⁻¹' {x : ℝ | δ < |x|})) = 0 := by
    rw [measure_eq_zero_iff_ae_notMem]
    filter_upwards [hGae] with ω hω hmem
    obtain ⟨h1, h2⟩ := hmem
    simp only [Set.mem_preimage, Set.mem_setOf_eq] at h1 h2
    have hW0 : W ω ≠ 0 := by
      intro h; rw [h] at h2; simp at h2; linarith
    have := psi_G_pos ψ hodd hpos hW0 (by linarith : |ε ω| < |W ω|)
    have hGω : G ω = 0 := hω
    simp only [hG] at hGω
    have e : ∀ s w : ℝ, w * ψ (s + w) + w * ψ (-s + w) = w * (ψ (s + w) + ψ (-s + w)) :=
      fun s w => by ring
    rw [e] at hGω
    linarith
  exact hposM.ne' hzero

/-- Uniqueness core: a root of the score system forces the coefficient difference to vanish. -/
lemma mest_unique_aux {N : ℕ} (hm : Monotone ψ) (hodd : ∀ t, ψ (-t) = -ψ t)
    (hpos : ∀ t, 0 < t → 0 < ψ t) {B : ℝ} (hB : ∀ t, |ψ t| ≤ B) (X : Fin N → Ω → ℝ)
    (ε : Ω → ℝ) (hXm : ∀ k, Measurable (X k)) (hX : ∀ k, Integrable (X k) P)
    (hεm : Measurable ε) (hsym : P.map ε = P.map (fun ω => -ε ω))
    (hloc : ∀ w : ℝ, 0 < w → 0 < P {ω | |ε ω| < w})
    (hind : ∀ δ : Fin N → ℝ, IndepFun ε (lin δ X) P)
    (hAI : ∀ δ : Fin N → ℝ, lin δ X =ᵐ[P] 0 → δ = 0) (δ : Fin N → ℝ)
    (hr : ∀ k, ∫ ω, X k ω * ψ (ε ω + lin δ X ω) ∂P = 0) : δ = 0 := by
  have hψm : Measurable ψ := hm.measurable
  have hint : ∀ k, Integrable (fun ω => X k ω * ψ (ε ω + lin δ X ω)) P := fun k =>
    (hX k).mul_bdd (c := B) (hψm.comp (hεm.add (measurable_lin hXm))).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω => by simpa [Real.norm_eq_abs] using hB _)
  have hW : ∫ ω, lin δ X ω * ψ (ε ω + lin δ X ω) ∂P = 0 := by
    have : (fun ω => lin δ X ω * ψ (ε ω + lin δ X ω)) =
        fun ω => ∑ k, δ k * (X k ω * ψ (ε ω + lin δ X ω)) := by
      funext ω
      show (∑ l, δ l * X l ω) * _ = _
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun k _ => mul_assoc _ _ _
    rw [this, integral_finsetSum _ fun k _ => (hint k).const_mul _]
    exact Finset.sum_eq_zero fun k _ => by rw [integral_const_mul, hr k, mul_zero]
  have hLi : Integrable (lin δ X) P := by
    unfold lin
    exact integrable_finsetSum _ fun l _ => (hX l).const_mul _
  exact hAI δ (mest_core hm hodd hpos hB hεm (measurable_lin hXm) hLi (hind δ) hsym hloc hW)

/-- M-estimation with a bounded, monotone, odd score that is positive on `(0, ∞)` (sign: median
regression; clipped identity: Huber regression): the unique root is `βs`. -/
lemma mest_score_iff {N : ℕ} (hm : Monotone ψ) (hodd : ∀ t, ψ (-t) = -ψ t)
    (hpos : ∀ t, 0 < t → 0 < ψ t) {B : ℝ} (hB : ∀ t, |ψ t| ≤ B) (X : Fin N → Ω → ℝ)
    (y ε : Ω → ℝ) (βs : Fin N → ℝ) (hXm : ∀ k, Measurable (X k))
    (hX : ∀ k, Integrable (X k) P) (hεm : Measurable ε)
    (hsym : P.map ε = P.map (fun ω => -ε ω)) (hloc : ∀ w : ℝ, 0 < w → 0 < P {ω | |ε ω| < w})
    (hindX : ∀ k, IndepFun ε (X k) P) (hind : ∀ δ : Fin N → ℝ, IndepFun ε (lin δ X) P)
    (hy : ∀ ω, y ω = ∑ l, βs l * X l ω + ε ω)
    (hAI : ∀ δ : Fin N → ℝ, lin δ X =ᵐ[P] 0 → δ = 0) :
    ∀ β, ScoreRoot ψ X y P β ↔ β = βs := by
  intro β
  have hψm : Measurable ψ := hm.measurable
  constructor
  · intro hroot
    have hr : ∀ k, ∫ ω, X k ω * ψ (ε ω + lin (fun l => βs l - β l) X ω) ∂P = 0 := by
      intro k
      have := hroot k
      simp only [resid_eq X y ε βs β hy] at this
      exact this
    have hδ := mest_unique_aux hm hodd hpos hB X ε hXm hX hεm hsym hloc hind hAI _ hr
    funext l
    have := congrFun hδ l
    simp only [Pi.zero_apply] at this
    linarith
  · intro h k
    subst h
    have hres : ∀ ω, y ω - ∑ l, β l * X l ω = ε ω := by
      intro ω; rw [hy ω]; ring
    simp only [hres]
    have hindψ : IndepFun (X k) (fun ω => ψ (ε ω)) P := ((hindX k).symm).comp measurable_id hψm
    rw [hindψ.integral_fun_mul_eq_mul_integral (hXm k).aestronglyMeasurable
      (hψm.comp hεm).aestronglyMeasurable]
    have e1 : ∫ ω, ψ (ε ω) ∂P = ∫ x, ψ x ∂(P.map ε) :=
      (integral_map hεm.aemeasurable hψm.aestronglyMeasurable).symm
    have e2 : ∫ ω, ψ (-ε ω) ∂P = ∫ x, ψ x ∂(P.map fun ω => -ε ω) :=
      (integral_map hεm.neg.aemeasurable hψm.aestronglyMeasurable).symm
    have e3 : ∫ ω, ψ (-ε ω) ∂P = -∫ ω, ψ (ε ω) ∂P := by
      simp only [hodd]; exact integral_neg _
    have e4 : ∫ ω, ψ (ε ω) ∂P = ∫ ω, ψ (-ε ω) ∂P := by rw [e1, e2, hsym]
    have : ∫ ω, ψ (ε ω) ∂P = 0 := by linarith
    rw [this, mul_zero]

end MEst

end Generic

end DGPType.Model
