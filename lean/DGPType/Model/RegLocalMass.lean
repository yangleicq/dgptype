import DGPType.Model.RegAffIndep

/-!
# DGPType.Model.RegLocalMass

`ExprLocalMass e c`: `P(|e - c| < w) > 0` for every `w > 0` (`c` is a point of the support of `e`).
The law `localMass_of_check` shows that the checker's `Expr.massCenter` is such a point.
-/

open MeasureTheory ProbabilityTheory Set

namespace DGPType.Model

/-- Local mass at a real point. -/
def LMR (e : Expr) (c : ℝ) : Prop := ∀ w : ℝ, 0 < w → 0 < PE {ω | |evalE e ω - c| < w}

/-- `P(|e - c| < w) > 0` for every `w > 0`. -/
def ExprLocalMass (e : Expr) (c : ℚ) : Prop := LMR e (c : ℝ)

lemma ball_eq_abs (c w : ℝ) : {x : ℝ | |x - c| < w} = Metric.ball c w := by
  ext x; simp [Real.dist_eq]

lemma pos_of_ac {μ : Measure ℝ} (hac : (volume : Measure ℝ) ≪ μ) {S : Set ℝ}
    (hS : 0 < (volume : Measure ℝ) S) : 0 < μ S := by
  rw [pos_iff_ne_zero]
  intro h
  have := hac h
  exact absurd this hS.ne'

lemma pos_ball_of_ac {μ : Measure ℝ} (hac : (volume : Measure ℝ) ≪ μ) (c w : ℝ) (hw : 0 < w) :
    0 < μ {x : ℝ | |x - c| < w} := by
  rw [ball_eq_abs]
  exact pos_of_ac hac (Metric.measure_ball_pos _ c hw)

/-- Mass of a draw coordinate near `c`, from the mass of its law. -/
lemma lmr_draw (id : String) (d : Dist) (c : ℝ) (hd : d.wellFormed = true)
    (h : ∀ w : ℝ, 0 < w → 0 < d.law {x : ℝ | |x - c| < w}) : LMR (.draw id d) c := by
  intro w hw
  have hS : MeasurableSet {x : ℝ | |x - c| < w} :=
    measurableSet_lt (measurable_id.sub_const c).abs measurable_const
  have : PE {ω | |evalE (.draw id d) ω - c| < w} = d.law {x : ℝ | |x - c| < w} := by
    have e1 : {ω : Key → ℝ | |evalE (.draw id d) ω - c| < w} =
        (fun ω : Key → ℝ => ω (id, d)) ⁻¹' {x : ℝ | |x - c| < w} := rfl
    rw [e1, ← Measure.map_apply (measurable_pi_apply (id, d)) hS, map_eval_PE]
    show pLaw d _ = _
    rw [pLaw_of_wellFormed hd]
  rw [this]
  exact h w hw

/-- A ball around an interior point of `[a, b]` fits into `[a, b] ∩ ball c w`. -/
lemma ball_sub_Icc (a b c w : ℝ) (ha : a < c) (hb : c < b) (hw : 0 < w) :
    ∃ r, 0 < r ∧ Metric.ball c r ⊆ Icc a b ∩ {x : ℝ | |x - c| < w} := by
  refine ⟨min w (min (c - a) (b - c)), by positivity, fun x hx => ?_⟩
  rw [Metric.mem_ball, Real.dist_eq] at hx
  have h1 : |x - c| < w := lt_of_lt_of_le hx (min_le_left _ _)
  have h2 : |x - c| < c - a := lt_of_lt_of_le hx ((min_le_right _ _).trans (min_le_left _ _))
  have h3 : |x - c| < b - c := lt_of_lt_of_le hx ((min_le_right _ _).trans (min_le_right _ _))
  rw [abs_lt] at h2 h3
  exact ⟨⟨by linarith, by linarith⟩, h1⟩

lemma pos_cond_Icc {μ : Measure ℝ} (hac : (volume : Measure ℝ) ≪ μ)
    (a b c w : ℝ) (hfin : μ (Icc a b) ≠ ⊤) (ha : a < c) (hb : c < b) (hw : 0 < w) :
    0 < μ[|Icc a b] {x : ℝ | |x - c| < w} := by
  have hS : MeasurableSet {x : ℝ | |x - c| < w} :=
    measurableSet_lt (measurable_id.sub_const c).abs measurable_const
  rw [cond_apply' hS]
  refine ENNReal.mul_pos (ENNReal.inv_ne_zero.2 hfin) ?_
  obtain ⟨r, hr, hsub⟩ := ball_sub_Icc a b c w ha hb hw
  have := pos_of_ac hac (Metric.measure_ball_pos (volume : Measure ℝ) c hr)
  exact (lt_of_lt_of_le this (measure_mono hsub)).ne'

lemma lmr_draw_check (id : String) (d : Dist) (c : ℚ) (h : (Expr.draw id d).massCenter = some c) :
    LMR (.draw id d) (c : ℝ) := by
  cases d with
  | normal mu sigma =>
    simp only [Expr.massCenter] at h
    split at h
    · rename_i hs
      obtain rfl := Option.some.inj h
      refine lmr_draw id _ _ (by simpa [Dist.wellFormed] using hs) fun w hw => ?_
      exact pos_ball_of_ac (volume_ac_gaussian mu hs) _ w hw
    · cases h
  | studentT nu =>
    simp only [Expr.massCenter] at h
    split at h
    · rename_i hs
      obtain rfl := Option.some.inj h
      have hνR : (0 : ℝ) < nu := by exact_mod_cast hs
      have hsq : 0 < √(nu : ℝ) := Real.sqrt_pos.2 hνR
      refine lmr_draw id _ _ (by simpa [Dist.wellFormed] using hs) fun w hw => ?_
      simp only [Dist.law, studentTLaw]
      have hmeas : Measurable fun y : ℝ => √(nu : ℝ) * y := by fun_prop
      have hS : MeasurableSet {x : ℝ | |x - ((0 : ℚ) : ℝ)| < w} :=
        measurableSet_lt (measurable_id.sub_const _).abs measurable_const
      rw [Measure.map_apply hmeas hS]
      have hpre : (fun y : ℝ => √(nu : ℝ) * y) ⁻¹' {x : ℝ | |x - ((0 : ℚ) : ℝ)| < w} =
          {y : ℝ | |y - 0| < w / √(nu : ℝ)} := by
        ext y
        simp only [mem_preimage, mem_setOf_eq, Rat.cast_zero, sub_zero, abs_mul,
          abs_of_pos hsq]
        rw [lt_div_iff₀ hsq, mul_comm]
      rw [hpre, cond_tShape_eq, Measure.coe_smul, Pi.smul_apply, smul_eq_mul]
      refine ENNReal.mul_pos (ENNReal.inv_ne_zero.2 (tShape_univ_ne_top hνR)) ?_
      unfold tShape
      rw [Ne, withDensity_apply_eq_zero' (measurable_tKernel nu).ennreal_ofReal.aemeasurable]
      have hset : {y : ℝ | ENNReal.ofReal (tKernel nu y) ≠ 0} ∩ {y : ℝ | |y - 0| < w / √(nu : ℝ)} =
          {y : ℝ | |y - 0| < w / √(nu : ℝ)} := by
        ext y; simp [tKernel_pos nu y]
      rw [hset, ball_eq_abs]
      exact (Metric.measure_ball_pos (volume : Measure ℝ) 0 (div_pos hw hsq)).ne'
    · cases h
  | uniform a b =>
    simp only [Expr.massCenter] at h
    split at h
    · rename_i hab
      obtain rfl := Option.some.inj h
      have hab' : (a : ℝ) < b := by exact_mod_cast hab
      refine lmr_draw id _ _ (by simpa [Dist.wellFormed] using hab) fun w hw => ?_
      simp only [Dist.law]
      have h1 : (a : ℝ) < (((a + b) / 2 : ℚ) : ℝ) := by push_cast; linarith
      have h2 : (((a + b) / 2 : ℚ) : ℝ) < b := by push_cast; linarith
      exact pos_cond_Icc (μ := (volume : Measure ℝ)) Measure.AbsolutelyContinuous.rfl _ _ _ _
        measure_Icc_lt_top.ne h1 h2 hw
    · cases h
  | truncNormal mu sigma a b =>
    simp only [Expr.massCenter, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    split at h
    · rename_i hc
      obtain rfl := Option.some.inj h
      obtain ⟨⟨hs, hab⟩, hmid⟩ := hc
      have hab' : (a : ℝ) < b := by exact_mod_cast hab
      have hmid' : (a : ℝ) + b = 2 * mu := by exact_mod_cast hmid
      refine lmr_draw id _ _ (by simp [Dist.wellFormed, hs, hab]) fun w hw => ?_
      simp only [Dist.law]
      exact pos_cond_Icc (volume_ac_gaussian mu hs) _ _ _ _ (measure_ne_top _ _)
        (by linarith) (by linarith) hw
    · cases h
  | gamma k =>
    simp only [Expr.massCenter] at h
    split at h
    · rename_i hk
      obtain rfl := Option.some.inj h
      have hkR : (0 : ℝ) < k := by exact_mod_cast hk
      refine lmr_draw id _ _ (by simpa [Dist.wellFormed] using hk) fun w hw => ?_
      simp only [Dist.law, gammaMeasure]
      have hS : MeasurableSet {x : ℝ | |x - ((0 : ℚ) : ℝ)| < w} :=
        measurableSet_lt (measurable_id.sub_const _).abs measurable_const
      have hgm : AEMeasurable (gammaPDF (k : ℝ) 1) volume :=
        (measurable_gammaPDFReal _ _).ennreal_ofReal.aemeasurable
      rw [pos_iff_ne_zero, Ne, withDensity_apply_eq_zero' hgm]
      intro h0
      have hsub : Ioo (0 : ℝ) w ⊆ {x : ℝ | gammaPDF (k : ℝ) 1 x ≠ 0} ∩
          {x : ℝ | |x - ((0 : ℚ) : ℝ)| < w} := by
        intro x hx
        refine ⟨?_, ?_⟩
        · simp only [mem_setOf_eq]
          rw [gammaPDF_of_nonneg hx.1.le]
          have : 0 < (1 : ℝ) ^ (k : ℝ) / Real.Gamma k * x ^ ((k : ℝ) - 1) * Real.exp (-(1 * x)) := by
            have := Real.Gamma_pos_of_pos hkR
            have := Real.rpow_pos_of_pos hx.1 ((k : ℝ) - 1)
            positivity
          exact (ENNReal.ofReal_pos.2 this).ne'
        · simp only [mem_setOf_eq, Rat.cast_zero, sub_zero]
          rw [abs_of_pos hx.1]; exact hx.2
      have := measure_mono_null hsub h0
      rw [Real.volume_Ioo] at this
      simp only [ENNReal.ofReal_eq_zero] at this
      linarith
    · cases h
  | _ => simp [Expr.massCenter] at h

lemma lmr_comp (f : ℝ → ℝ) (hf : Continuous f) (e g : Expr)
    (hg : ∀ ω, evalE g ω = f (evalE e ω)) (c c'' : ℝ) (hfc : f c = c'') (h : LMR e c) :
    LMR g c'' := by
  intro w hw
  obtain ⟨δ, hδ, hδw⟩ := Metric.continuousAt_iff.1 hf.continuousAt w hw
  refine lt_of_lt_of_le (h δ hδ) (measure_mono fun ω hω => ?_)
  simp only [mem_setOf_eq] at hω ⊢
  rw [hg ω, ← hfc]
  have := hδw (x := evalE e ω) (by rwa [Real.dist_eq])
  rwa [Real.dist_eq] at this

lemma continuous_tanh' : Continuous Real.tanh := by
  have : Real.tanh = fun x => Real.sinh x / Real.cosh x := by
    funext x; exact Real.tanh_eq_sinh_div_cosh x
  rw [this]
  exact Real.continuous_sinh.div Real.continuous_cosh (fun x => (Real.cosh_pos x).ne')

lemma lmr_full (e : Expr) (c : ℝ) (he : ∀ ω, evalE e ω = c) : LMR e c := by
  intro w hw
  have : {ω : Key → ℝ | |evalE e ω - c| < w} = univ := by
    ext ω; simp [he ω, hw]
  rw [this]; simp

/-- The checker's `massCenter` is a point of the support: local mass. -/
theorem localMass_of_check (e : Expr) : ∀ c, e.massCenter = some c → ExprLocalMass e c := by
  induction e with
  | draw id d => intro c h; exact lmr_draw_check id d c h
  | const c' =>
    intro c h
    simp only [Expr.massCenter, Option.some.injEq] at h
    subst h
    exact lmr_full _ _ fun ω => rfl
  | scale k e ih =>
    intro c h
    simp only [Expr.massCenter] at h
    split at h
    · rename_i hk0
      obtain rfl := Option.some.inj h
      have hk : k = 0 := beq_iff_eq.1 hk0
      subst hk
      exact lmr_full _ _ fun ω => by simp [evalE]
    · rename_i hk0
      cases hm : e.massCenter with
      | none => simp [hm] at h
      | some c' =>
        simp only [hm, Option.map_some, Option.some.injEq] at h
        subst h
        intro w hw
        have hk : k ≠ 0 := by simpa using hk0
        have hkR : 0 < |(k : ℝ)| := abs_pos.2 (by exact_mod_cast hk)
        refine lt_of_lt_of_le (ih c' hm (w / |(k : ℝ)|) (div_pos hw hkR))
          (measure_mono fun ω hω => ?_)
        simp only [mem_setOf_eq] at hω ⊢
        show |(k : ℝ) * evalE e ω - ((k * c' : ℚ) : ℝ)| < w
        have : (k : ℝ) * evalE e ω - ((k * c' : ℚ) : ℝ) = (k : ℝ) * (evalE e ω - c') := by
          push_cast; ring
        rw [this, abs_mul]
        rw [lt_div_iff₀ hkR] at hω
        linarith [mul_comm |(k : ℝ)| |evalE e ω - c'|]
  | sqrtScale c' e ih =>
    intro c h
    simp only [Expr.massCenter, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    split at h
    · rename_i hc
      obtain rfl := Option.some.inj h
      obtain ⟨hc0, hm⟩ := hc
      have hcR : (0 : ℝ) < c' := by exact_mod_cast hc0
      have hsq : 0 < Real.sqrt (c' : ℝ) := Real.sqrt_pos.2 hcR
      intro w hw
      refine lt_of_lt_of_le (ih 0 hm (w / Real.sqrt c') (div_pos hw hsq))
        (measure_mono fun ω hω => ?_)
      simp only [mem_setOf_eq, Rat.cast_zero, sub_zero] at hω ⊢
      show |Real.sqrt (c' : ℝ) * evalE e ω| < w
      rw [abs_mul, abs_of_pos hsq]
      rw [lt_div_iff₀ hsq] at hω
      linarith [mul_comm (Real.sqrt (c' : ℝ)) |evalE e ω|]
    · cases h
  | add e1 e2 ih1 ih2 =>
    intro c h
    simp only [Expr.massCenter] at h
    split at h
    · rename_i hd
      cases hm1 : e1.massCenter with
      | none => simp [hm1] at h
      | some a =>
        cases hm2 : e2.massCenter with
        | none => simp [hm1, hm2] at h
        | some b =>
          simp only [hm1, hm2, Option.some.injEq] at h
          subst h
          intro w hw
          have hind : IndepFun (evalE e1) (evalE e2) PE := indep_of_disjoint e1 e2 hd
          have hs1 : MeasurableSet {x : ℝ | |x - (a : ℝ)| < w / 2} :=
            measurableSet_lt (measurable_id.sub_const _).abs measurable_const
          have hs2 : MeasurableSet {x : ℝ | |x - (b : ℝ)| < w / 2} :=
            measurableSet_lt (measurable_id.sub_const _).abs measurable_const
          have hprod := hind.measure_inter_preimage_eq_mul _ _ hs1 hs2
          have hpos : 0 < PE (evalE e1 ⁻¹' {x : ℝ | |x - (a : ℝ)| < w / 2} ∩
              evalE e2 ⁻¹' {x : ℝ | |x - (b : ℝ)| < w / 2}) := by
            rw [hprod]
            exact ENNReal.mul_pos (ih1 a hm1 (w / 2) (by linarith)).ne'
              (ih2 b hm2 (w / 2) (by linarith)).ne'
          refine lt_of_lt_of_le hpos (measure_mono fun ω hω => ?_)
          obtain ⟨h1, h2⟩ := hω
          simp only [mem_preimage, mem_setOf_eq] at h1 h2 ⊢
          show |evalE e1 ω + evalE e2 ω - (((a + b : ℚ)) : ℝ)| < w
          push_cast
          have := abs_add_le (evalE e1 ω - a) (evalE e2 ω - b)
          calc |evalE e1 ω + evalE e2 ω - ((a : ℝ) + b)|
              = |(evalE e1 ω - a) + (evalE e2 ω - b)| := by ring_nf
            _ ≤ |evalE e1 ω - a| + |evalE e2 ω - b| := this
            _ < w := by linarith
    · cases h
  | sin e ih =>
    intro c h
    simp only [Expr.massCenter] at h
    split at h
    · rename_i h0
      obtain rfl := Option.some.inj h
      have hm := ih 0 (beq_iff_eq.1 h0)
      have h0' : LMR e 0 := by simpa [ExprLocalMass] using hm
      rw [ExprLocalMass, Rat.cast_zero]
      exact lmr_comp Real.sin Real.continuous_sin e _ (fun ω => rfl) 0 0 Real.sin_zero h0'
    · cases h
  | tanh e ih =>
    intro c h
    simp only [Expr.massCenter] at h
    split at h
    · rename_i h0
      obtain rfl := Option.some.inj h
      have hm := ih 0 (beq_iff_eq.1 h0)
      have h0' : LMR e 0 := by simpa [ExprLocalMass] using hm
      rw [ExprLocalMass, Rat.cast_zero]
      exact lmr_comp Real.tanh continuous_tanh' e _ (fun ω => rfl) 0 0 Real.tanh_zero h0'
    · cases h
  | logistic e ih =>
    intro c h
    simp only [Expr.massCenter] at h
    split at h
    · rename_i h0
      obtain rfl := Option.some.inj h
      have hm := ih 0 (beq_iff_eq.1 h0)
      have h0' : LMR e 0 := by simpa [ExprLocalMass] using hm
      rw [ExprLocalMass]
      exact lmr_comp Real.sigmoid continuous_sigmoid e _ (fun ω => rfl) 0 _
        (by rw [Real.sigmoid_zero]; norm_num) h0'
    · cases h
  | clip e a b ih =>
    intro c h
    simp only [Expr.massCenter, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    split at h
    · rename_i hc
      obtain rfl := Option.some.inj h
      obtain ⟨⟨h0, ha⟩, hb⟩ := hc
      have hm := ih 0 h0
      have h0' : LMR e 0 := by simpa [ExprLocalMass] using hm
      have ha' : (a : ℝ) ≤ 0 := by exact_mod_cast ha
      have hb' : (0 : ℝ) ≤ b := by exact_mod_cast hb
      rw [ExprLocalMass, Rat.cast_zero]
      refine lmr_comp (fun x => max (a : ℝ) (min (b : ℝ) x))
        (continuous_const.max (continuous_const.min continuous_id)) e _ (fun ω => rfl) 0 0 ?_ h0'
      simp only [min_eq_right hb', max_eq_right ha']
    · cases h
  | mul _ _ _ _ => intro c h; simp [Expr.massCenter] at h
  | exp _ _ => intro c h; simp [Expr.massCenter] at h
  | abs _ _ => intro c h; simp [Expr.massCenter] at h
  | ncdf _ _ => intro c h; simp [Expr.massCenter] at h
  | ind _ _ _ => intro c h; simp [Expr.massCenter] at h
  | center _ _ => intro c h; simp [Expr.massCenter] at h

end DGPType.Model
