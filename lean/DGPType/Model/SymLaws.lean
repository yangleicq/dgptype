import DGPType.Model.PValueLaws

/-!
# DGPType.Model.SymLaws

Symmetry about an arbitrary rational centre: `ExprSymmetric e c` says `e - c =_d c - e` under
the expression-level product measure `PE`. Every `ProbSemantics` law of the `t1sym` slice is a
theorem here: the primitive laws (normal, truncated normal with a symmetric window, Student-t,
uniform, Bernoulli(1/2)), closure under scaling, independent sums and odd functions
(`sin`, `tanh`, the clip `max(-b, min(b, ·))`, and the logistic / normal CDF about `1/2`),
the exchangeable difference `X_a - X_b` of two draws with one law (Laplace construction),
uniqueness of the centre, and the agreement with `ExprSymZero` at the centre `0`.
-/

open MeasureTheory ProbabilityTheory Set Filter Topology

namespace DGPType.Model

/-- `e - c =_d c - e`. -/
def ExprSymmetric (e : Expr) (c : ℚ) : Prop :=
  PE.map (fun ω => evalE e ω - (c : ℝ)) = PE.map (fun ω => (c : ℝ) - evalE e ω)

/-- `ν` is invariant under the reflection `x ↦ 2c - x`. -/
def Refl (ν : Measure ℝ) (c : ℝ) : Prop := ν.map (fun x => 2 * c - x) = ν

lemma measurable_refl (c : ℝ) : Measurable (fun x : ℝ => 2 * c - x) :=
  measurable_const.sub measurable_id

lemma symAbout_iff_refl (ν : Measure ℝ) (c : ℝ) :
    ν.map (fun x => x - c) = ν.map (fun x => c - x) ↔ Refl ν c := by
  have hsub : Measurable (fun x : ℝ => x - c) := measurable_id.sub_const c
  have hrs : Measurable (fun x : ℝ => c - x) := measurable_const.sub measurable_id
  have hadd : Measurable (fun x : ℝ => c + x) := measurable_const.add measurable_id
  have hr := measurable_refl c
  constructor
  · intro h
    have h1 : (ν.map (fun x => x - c)).map (fun x => c + x) = ν := by
      rw [Measure.map_map hadd hsub]
      have : ((fun x : ℝ => c + x) ∘ fun x => x - c) = id := by funext x; simp
      rw [this, Measure.map_id]
    have h2 : (ν.map (fun x => c - x)).map (fun x => c + x) = ν.map (fun x => 2 * c - x) := by
      rw [Measure.map_map hadd hrs]
      congr 1; funext x; simp only [Function.comp]; ring
    unfold Refl
    rw [← h2, ← h]
    exact h1
  · intro h
    unfold Refl at h
    have : ν.map (fun x => c - x) = (ν.map (fun x => 2 * c - x)).map (fun x => x - c) := by
      rw [Measure.map_map hsub hr]; congr 1; funext x; simp only [Function.comp]; ring
    rw [this, h]

lemma exprSymmetric_iff (e : Expr) (c : ℚ) :
    ExprSymmetric e c ↔ Refl (PE.map (evalE e)) (c : ℝ) := by
  rw [← symAbout_iff_refl]
  have hm := measurable_evalE e
  have hsub : Measurable (fun x : ℝ => x - (c : ℝ)) := measurable_id.sub_const _
  have hrs : Measurable (fun x : ℝ => (c : ℝ) - x) := measurable_const.sub measurable_id
  rw [Measure.map_map hsub hm, Measure.map_map hrs hm]
  exact Iff.rfl

theorem symmetric_zero_iff (e : Expr) : ExprSymmetric e 0 ↔ ExprSymZero e := by
  unfold ExprSymmetric ExprSymZero
  simp only [Rat.cast_zero, sub_zero, zero_sub]

-- ---------------------------------------------------------------------------
-- A law is symmetric about at most one centre
-- ---------------------------------------------------------------------------

/-- A probability measure on `ℝ` is not invariant under a nonzero translation. -/
lemma no_shift (ν : Measure ℝ) [IsProbabilityMeasure ν] {t : ℝ} (ht : t ≠ 0)
    (h : ν.map (fun x => x + t) = ν) : False := by
  have hF : ∀ x, cdf ν (x - t) = cdf ν x := by
    intro x
    have h1 : ν (Iic x) = ν (Iic (x - t)) := by
      conv_lhs => rw [← h]
      rw [Measure.map_apply (show Measurable (fun x : ℝ => x + t) from measurable_id.add_const t)
        measurableSet_Iic]
      congr 1; ext y; simp [le_sub_iff_add_le]
    rw [cdf_eq_real, cdf_eq_real, measureReal_def, measureReal_def, h1]
  obtain ⟨s, hs, hFs⟩ : ∃ s : ℝ, 0 < s ∧ ∀ x, cdf ν (x - s) = cdf ν x := by
    rcases lt_or_gt_of_ne ht with hneg | hpos
    · refine ⟨-t, by linarith, fun x => ?_⟩
      have := hF (x + t)
      rw [add_sub_cancel_right] at this
      rw [sub_neg_eq_add]; exact this.symm
    · exact ⟨t, hpos, hF⟩
  have hall : ∀ x, cdf ν x = 0 := by
    intro x
    have hn : ∀ n : ℕ, cdf ν (x - n * s) = cdf ν x := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        have : x - ((n + 1 : ℕ) : ℝ) * s = (x - n * s) - s := by push_cast; ring
        rw [this, hFs, ih]
    have hlim : Tendsto (fun n : ℕ => x - (n : ℝ) * s) atTop atBot := by
      have h1 : Tendsto (fun n : ℕ => (n : ℝ) * s) atTop atTop :=
        tendsto_natCast_atTop_atTop.atTop_mul_const hs
      simpa [sub_eq_add_neg] using
        tendsto_atBot_add_const_left atTop x (tendsto_neg_atTop_atBot.comp h1)
    have hc : Tendsto (fun n : ℕ => cdf ν (x - (n : ℝ) * s)) atTop (𝓝 (cdf ν x)) := by
      simp only [hn]; exact tendsto_const_nhds
    exact tendsto_nhds_unique hc ((tendsto_cdf_atBot ν).comp hlim)
  have h1 : Tendsto (cdf ν) atTop (𝓝 0) := by
    have : (fun x => cdf ν x) = fun _ => 0 := funext hall
    show Tendsto (fun x => cdf ν x) atTop (𝓝 0)
    rw [this]; exact tendsto_const_nhds
  have := tendsto_nhds_unique (tendsto_cdf_atTop ν) h1
  exact one_ne_zero this

theorem symmetric_unique (e : Expr) (c1 c2 : ℚ) (h1 : ExprSymmetric e c1)
    (h2 : ExprSymmetric e c2) : c1 = c2 := by
  by_contra hne
  have hp : IsProbabilityMeasure (PE.map (evalE e)) :=
    ⟨by rw [Measure.map_apply (measurable_evalE e) MeasurableSet.univ, preimage_univ]
        exact measure_univ⟩
  rw [exprSymmetric_iff] at h1 h2
  unfold Refl at h1 h2
  have hne' : ((c1 : ℝ) - c2) * 2 ≠ 0 := by
    have : (c1 : ℝ) ≠ c2 := by exact_mod_cast hne
    have := sub_ne_zero.2 this
    positivity
  refine no_shift (PE.map (evalE e)) hne' ?_
  have : (PE.map (evalE e)).map (fun x => x + ((c1 : ℝ) - c2) * 2) =
      ((PE.map (evalE e)).map (fun x => 2 * (c2 : ℝ) - x)).map (fun x => 2 * (c1 : ℝ) - x) := by
    rw [Measure.map_map (measurable_refl _) (measurable_refl _)]
    congr 1; funext x; simp only [Function.comp]; ring
  rw [this, h2, h1]

-- ---------------------------------------------------------------------------
-- Primitive laws
-- ---------------------------------------------------------------------------

lemma refl_gaussian (μ : ℝ) (v : NNReal) : Refl (gaussianReal μ v) μ := by
  unfold Refl
  have : (fun x : ℝ => 2 * μ - x) = (fun x => 2 * μ + x) ∘ (fun x => -x) := by
    funext x; simp only [Function.comp]; ring
  rw [this, ← Measure.map_map
    (show Measurable (fun x : ℝ => 2 * μ + x) from measurable_const.add measurable_id)
    measurable_neg, gaussianReal_map_neg, gaussianReal_map_const_add]
  congr 1; ring

/-- Conditioning a measure invariant under a measurable reflection on an invariant set. -/
lemma cond_map_refl {μ : Measure ℝ} {s : Set ℝ} {r : ℝ → ℝ} (hr : Measurable r)
    (hμ : μ.map r = μ) (hs : r ⁻¹' s = s) (hsm : MeasurableSet s) :
    (μ[|s]).map r = μ[|s] := by
  unfold ProbabilityTheory.cond
  rw [Measure.map_smul]
  congr 1
  have := Measure.restrict_map (μ := μ) hr hsm
  rw [hs] at this
  rw [← this, hμ]
  exact hr.aemeasurable

lemma refl_pLaw (d : Dist) (c : ℚ) (h : d.symCenter = some c) : Refl (pLaw d) (c : ℝ) := by
  cases d with
  | normal mu sigma =>
    simp only [Dist.symCenter] at h
    split at h
    · rename_i hs
      have hc := Option.some.inj h
      subst hc
      have hwf : (Dist.normal mu sigma).wellFormed = true := by simpa [Dist.wellFormed] using hs
      rw [pLaw_of_wellFormed hwf]
      exact refl_gaussian _ _
    · cases h
  | truncNormal mu sigma a b =>
    simp only [Dist.symCenter] at h
    split at h
    · rename_i hs
      have hc := Option.some.inj h
      subst hc
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hs
      obtain ⟨⟨hσ, hab⟩, hsum⟩ := hs
      have hwf : (Dist.truncNormal mu sigma a b).wellFormed = true := by
        simp [Dist.wellFormed, hσ, hab]
      rw [pLaw_of_wellFormed hwf]
      have hsumR : (a : ℝ) + b = 2 * mu := by exact_mod_cast hsum
      unfold Refl
      simp only [Dist.law]
      refine cond_map_refl (measurable_refl _) (refl_gaussian _ _) ?_ measurableSet_Icc
      ext x
      simp only [mem_preimage, mem_Icc]
      constructor <;> intro hx <;> constructor <;> linarith [hx.1, hx.2]
    · cases h
  | studentT nu =>
    simp only [Dist.symCenter] at h
    split at h
    · rename_i hs
      have hc := Option.some.inj h
      subst hc
      have hwf : (Dist.studentT nu).wellFormed = true := by simpa [Dist.wellFormed] using hs
      rw [pLaw_of_wellFormed hwf]
      unfold Refl
      simp only [Dist.law, Rat.cast_zero, mul_zero, zero_sub]
      exact studentTLaw_map_neg
    · cases h
  | uniform a b =>
    simp only [Dist.symCenter] at h
    split at h
    · rename_i hs
      have hc := Option.some.inj h
      subst hc
      have hwf : (Dist.uniform a b).wellFormed = true := by simpa [Dist.wellFormed] using hs
      rw [pLaw_of_wellFormed hwf]
      unfold Refl
      simp only [Dist.law]
      have hc2 : 2 * (((a + b) / 2 : ℚ) : ℝ) = (a : ℝ) + b := by push_cast; ring
      rw [hc2]
      refine cond_map_refl (measurable_const.sub measurable_id) ?_ ?_ measurableSet_Icc
      · exact (volume : Measure ℝ).measurePreserving_sub_left ((a : ℝ) + b) |>.map_eq
      · ext x
        simp only [mem_preimage, mem_Icc]
        constructor <;> intro hx <;> constructor <;> linarith [hx.1, hx.2]
    · cases h
  | bernoulli p =>
    simp only [Dist.symCenter] at h
    split at h
    · rename_i hp
      have hc := Option.some.inj h
      subst hc
      have hp' : p = 1 / 2 := beq_iff_eq.1 hp
      subst hp'
      have hwf : (Dist.bernoulli (1 / 2)).wellFormed = true := by
        simp [Dist.wellFormed]; norm_num
      rw [pLaw_of_wellFormed hwf]
      unfold Refl
      simp only [Dist.law, bernoulliLaw]
      have hm : Measurable (fun x : ℝ => 2 * (((1 / 2 : ℚ)) : ℝ) - x) := measurable_refl _
      rw [Measure.map_add _ _ hm, Measure.map_smul, Measure.map_smul,
        Measure.map_dirac' hm, Measure.map_dirac' hm]
      have e0 : 2 * (((1 / 2 : ℚ)) : ℝ) - 0 = 1 := by push_cast; norm_num
      have e1 : 2 * (((1 / 2 : ℚ)) : ℝ) - 1 = 0 := by push_cast; norm_num
      rw [e0, e1, add_comm]
      have : ENNReal.ofReal (1 - (((1 / 2 : ℚ)) : ℝ)) = ENNReal.ofReal (((1 / 2 : ℚ)) : ℝ) := by
        congr 1; push_cast; norm_num
      rw [this]
      all_goals exact hm.aemeasurable
    · cases h
  | gamma k => simp [Dist.symCenter] at h
  | categorical _ => simp [Dist.symCenter] at h

theorem draw_symmetric (id : String) (d : Dist) (c : ℚ) (h : d.symCenter = some c) :
    ExprSymmetric (.draw id d) c := by
  rw [exprSymmetric_iff]
  have hmap : PE.map (evalE (.draw id d)) = pLaw d := by
    have : evalE (.draw id d) = fun ω : Key → ℝ => ω (id, d) := rfl
    rw [this, map_eval_PE]
  rw [hmap]
  exact refl_pLaw d c h

-- ---------------------------------------------------------------------------
-- Closure laws
-- ---------------------------------------------------------------------------

/-- Transport of symmetry along a measurable `f` with `f(c - y) - d = d - f(c + y)`. -/
lemma symm_comp {e : Expr} {c : ℚ} {f : ℝ → ℝ} (d : ℝ) (hf : Measurable f)
    (hodd : ∀ y : ℝ, f ((c : ℝ) - y) - d = d - f ((c : ℝ) + y)) (hs : ExprSymmetric e c) :
    PE.map (fun ω => f (evalE e ω) - d) = PE.map (fun ω => d - f (evalE e ω)) := by
  have hm := measurable_evalE e
  have hg : Measurable (fun y : ℝ => f (y + (c : ℝ)) - d) :=
    (hf.comp (measurable_id.add_const _)).sub_const _
  have h1 : PE.map (fun ω => f (evalE e ω) - d) =
      (PE.map (fun ω => evalE e ω - (c : ℝ))).map (fun y => f (y + (c : ℝ)) - d) := by
    rw [Measure.map_map hg (hm.sub_const _)]
    congr 1; funext ω; simp only [Function.comp, sub_add_cancel]
  have h2 : PE.map (fun ω => d - f (evalE e ω)) =
      (PE.map (fun ω => (c : ℝ) - evalE e ω)).map (fun y => f (y + (c : ℝ)) - d) := by
    rw [Measure.map_map hg (show Measurable (fun ω => (c : ℝ) - evalE e ω) from
      measurable_const.sub hm)]
    congr 1; funext ω
    have h := hodd (evalE e ω - (c : ℝ))
    rw [show (c : ℝ) - (evalE e ω - c) = ((c : ℝ) - evalE e ω) + c by ring,
      show (c : ℝ) + (evalE e ω - c) = evalE e ω by ring] at h
    exact h.symm
  rw [h1, h2]
  unfold ExprSymmetric at hs
  rw [hs]

theorem symmetric_const (c : ℚ) : ExprSymmetric (.const c) c := by
  unfold ExprSymmetric
  simp [evalE]

theorem symmetric_scale (k : ℚ) (e : Expr) (c : ℚ) (h : ExprSymmetric e c) :
    ExprSymmetric (.scale k e) (k * c) := by
  have := symm_comp (e := e) (c := c) (f := fun x => (k : ℝ) * x) (((k * c : ℚ)) : ℝ)
    (measurable_const.mul measurable_id) (fun y => by push_cast; ring) h
  exact this

theorem symmetric_sqrtScale (k : ℚ) (e : Expr) (h : ExprSymmetric e 0) :
    ExprSymmetric (.sqrtScale k e) 0 := by
  have := symm_comp (e := e) (c := 0) (f := fun x => Real.sqrt (k : ℝ) * x) ((0 : ℚ) : ℝ)
    (measurable_const.mul measurable_id) (fun y => by push_cast; ring) h
  exact this

theorem symmetric_sin (e : Expr) (h : ExprSymmetric e 0) : ExprSymmetric (.sin e) 0 := by
  have := symm_comp (e := e) (c := 0) (f := Real.sin) ((0 : ℚ) : ℝ)
    Real.continuous_sin.measurable (fun y => by simp [Real.sin_neg]) h
  exact this

theorem symmetric_tanh (e : Expr) (h : ExprSymmetric e 0) : ExprSymmetric (.tanh e) 0 := by
  have hc : Continuous Real.tanh := by
    have : Real.tanh = fun x => Real.sinh x / Real.cosh x := by
      funext x; exact Real.tanh_eq_sinh_div_cosh x
    rw [this]
    exact Real.continuous_sinh.div Real.continuous_cosh (fun x => (Real.cosh_pos x).ne')
  have := symm_comp (e := e) (c := 0) (f := Real.tanh) ((0 : ℚ) : ℝ)
    hc.measurable (fun y => by simp [Real.tanh_neg]) h
  exact this

theorem symmetric_logistic (e : Expr) (h : ExprSymmetric e 0) :
    ExprSymmetric (.logistic e) (1 / 2) := by
  have := symm_comp (e := e) (c := 0) (f := Real.sigmoid) (((1 / 2 : ℚ)) : ℝ)
    continuous_sigmoid.measurable (fun y => by
      simp only [Rat.cast_zero, zero_sub, zero_add, Real.sigmoid_neg]
      push_cast; ring) h
  exact this

theorem symmetric_clip (e : Expr) (a b : ℚ) (hb : 0 ≤ b) (hab : a = -b)
    (h : ExprSymmetric e 0) : ExprSymmetric (.clip e a b) 0 := by
  subst hab
  have hb' : (0 : ℝ) ≤ b := by exact_mod_cast hb
  have := symm_comp (e := e) (c := 0)
    (f := fun x => max ((-b : ℚ) : ℝ) (min (b : ℝ) x)) ((0 : ℚ) : ℝ)
    (measurable_const.max (measurable_const.min measurable_id)) (fun y => by
      simp only [Rat.cast_zero, zero_sub, zero_add, Rat.cast_neg, sub_zero]
      rcases le_total y (b : ℝ) with h1 | h1 <;> rcases le_total (-(b : ℝ)) y with h2 | h2 <;>
        simp [min_def, max_def] <;> split_ifs <;> linarith) h
  exact this

theorem symmetric_add (e1 e2 : Expr) (c1 c2 : ℚ) (hi : ExprIndep e1 e2)
    (h1 : ExprSymmetric e1 c1) (h2 : ExprSymmetric e2 c2) :
    ExprSymmetric (.add e1 e2) (c1 + c2) := by
  have hm1 := measurable_evalE e1
  have hm2 := measurable_evalE e2
  have hA1 : Measurable (fun ω => evalE e1 ω - (c1 : ℝ)) := hm1.sub_const _
  have hA2 : Measurable (fun ω => evalE e2 ω - (c2 : ℝ)) := hm2.sub_const _
  have hB1 : Measurable (fun ω => (c1 : ℝ) - evalE e1 ω) := measurable_const.sub hm1
  have hB2 : Measurable (fun ω => (c2 : ℝ) - evalE e2 ω) := measurable_const.sub hm2
  have hiA : IndepFun (fun ω => evalE e1 ω - (c1 : ℝ)) (fun ω => evalE e2 ω - (c2 : ℝ)) PE :=
    hi.comp (measurable_id.sub_const _) (measurable_id.sub_const _)
  have hiB : IndepFun (fun ω => (c1 : ℝ) - evalE e1 ω) (fun ω => (c2 : ℝ) - evalE e2 ω) PE :=
    hi.comp (measurable_const.sub measurable_id) (measurable_const.sub measurable_id)
  have hpA : PE.map (fun ω => (evalE e1 ω - (c1 : ℝ), evalE e2 ω - (c2 : ℝ))) =
      (PE.map (fun ω => evalE e1 ω - (c1 : ℝ))).prod (PE.map (fun ω => evalE e2 ω - (c2 : ℝ))) :=
    (indepFun_iff_map_prod_eq_prod_map_map hA1.aemeasurable hA2.aemeasurable).1 hiA
  have hpB : PE.map (fun ω => ((c1 : ℝ) - evalE e1 ω, (c2 : ℝ) - evalE e2 ω)) =
      (PE.map (fun ω => (c1 : ℝ) - evalE e1 ω)).prod (PE.map (fun ω => (c2 : ℝ) - evalE e2 ω)) :=
    (indepFun_iff_map_prod_eq_prod_map_map hB1.aemeasurable hB2.aemeasurable).1 hiB
  have hpair : PE.map (fun ω => (evalE e1 ω - (c1 : ℝ), evalE e2 ω - (c2 : ℝ))) =
      PE.map (fun ω => ((c1 : ℝ) - evalE e1 ω, (c2 : ℝ) - evalE e2 ω)) := by
    rw [hpA, hpB]
    unfold ExprSymmetric at h1 h2
    rw [h1, h2]
  have hadd : Measurable (fun p : ℝ × ℝ => p.1 + p.2) := measurable_fst.add measurable_snd
  unfold ExprSymmetric
  have hlhs : PE.map (fun ω => evalE (.add e1 e2) ω - ((c1 + c2 : ℚ) : ℝ)) =
      (PE.map (fun ω => (evalE e1 ω - (c1 : ℝ), evalE e2 ω - (c2 : ℝ)))).map
        (fun p => p.1 + p.2) := by
    rw [Measure.map_map hadd (hA1.prodMk hA2)]
    congr 1; funext ω; simp only [Function.comp, evalE]; push_cast; ring
  have hrhs : PE.map (fun ω => ((c1 + c2 : ℚ) : ℝ) - evalE (.add e1 e2) ω) =
      (PE.map (fun ω => ((c1 : ℝ) - evalE e1 ω, (c2 : ℝ) - evalE e2 ω))).map
        (fun p => p.1 + p.2) := by
    rw [Measure.map_map hadd (hB1.prodMk hB2)]
    congr 1; funext ω; simp only [Function.comp, evalE]; push_cast; ring
  rw [hlhs, hrhs, hpair]

-- ---------------------------------------------------------------------------
-- Exchangeable differences (the Laplace construction)
-- ---------------------------------------------------------------------------

/-- Swapping two coordinates with the same marginal preserves `PE`. -/
lemma map_swap_PE (k1 k2 : Key) (h : k1.2 = k2.2) :
    PE.map (fun (ω : Key → ℝ) k => ω (Equiv.swap k1 k2 k)) = PE := by
  have hinj : Function.Injective (Equiv.swap k1 k2) := Equiv.injective _
  have hm := Measure.map_infinitePi_infinitePi_of_inj
    (P := fun k : Key => pLaw k.2) hinj
  have e : (fun k : Key => pLaw ((Equiv.swap k1 k2) k).2) = fun k : Key => pLaw k.2 := by
    funext k
    by_cases hk1 : k = k1
    · subst hk1; simp [Equiv.swap_apply_left, h]
    · by_cases hk2 : k = k2
      · subst hk2; simp [Equiv.swap_apply_right, h]
      · rw [Equiv.swap_apply_of_ne_of_ne hk1 hk2]
  unfold PE
  rw [e] at hm
  exact hm

lemma symZero_of_swap {e : Expr} (k1 k2 : Key) (h : k1.2 = k2.2)
    (hneg : ∀ ω : Key → ℝ, evalE e (fun k => ω (Equiv.swap k1 k2 k)) = - evalE e ω) :
    ExprSymZero e := by
  unfold ExprSymZero
  have hτ : Measurable (fun (ω : Key → ℝ) k => ω (Equiv.swap k1 k2 k)) :=
    Measurable.of_eval (fun k => measurable_pi_apply _)
  have := map_swap_PE k1 k2 h
  calc PE.map (evalE e) = (PE.map (fun (ω : Key → ℝ) k => ω (Equiv.swap k1 k2 k))).map (evalE e) := by
        rw [this]
    _ = PE.map (fun ω => - evalE e ω) := by
        rw [Measure.map_map (measurable_evalE e) hτ]
        congr 1; funext ω; exact hneg ω

theorem symmetric_exchDiff (a b : String) (d : Dist) (hab : a ≠ b) :
    ExprSymmetric (.add (.draw a d) (.scale (-1) (.draw b d))) 0 := by
  rw [symmetric_zero_iff]
  refine symZero_of_swap (a, d) (b, d) rfl (fun ω => ?_)
  have hk : ((a, d) : Key) ≠ (b, d) := fun h => hab (congrArg Prod.fst h)
  simp [evalE, Equiv.swap_apply_left, Equiv.swap_apply_right]

theorem symmetric_exchDiff' (a b : String) (d : Dist) (hab : a ≠ b) :
    ExprSymmetric (.add (.scale (-1) (.draw b d)) (.draw a d)) 0 := by
  rw [symmetric_zero_iff]
  refine symZero_of_swap (a, d) (b, d) rfl (fun ω => ?_)
  have hk : ((a, d) : Key) ≠ (b, d) := fun h => hab (congrArg Prod.fst h)
  simp [evalE, Equiv.swap_apply_left, Equiv.swap_apply_right]


theorem symmetric_ncdf (e : Expr) (h : ExprSymmetric e 0) :
    ExprSymmetric (.ncdf e) (1 / 2) := by
  have := symm_comp (e := e) (c := 0) (f := Phi) (((1 / 2 : ℚ)) : ℝ)
    measurable_Phi (fun y => by
      simp only [Rat.cast_zero, zero_sub, zero_add, Phi_neg]
      push_cast; ring) h
  exact this
end DGPType.Model
