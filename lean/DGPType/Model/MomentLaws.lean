import DGPType.Model.Basic

/-!
# DGPType.Model.MomentLaws

Moment, mean, non-degeneracy and exogeneity laws of `ProbSemantics` for the concrete
denotation `evalE` under `PE` (`DGPType.Model.Basic`).
-/

open MeasureTheory ProbabilityTheory

namespace DGPType.Model

-- ---------------------------------------------------------------------------
-- Pointwise equations and small helpers
-- ---------------------------------------------------------------------------

private lemma evalE_add_fun (e1 e2 : Expr) : evalE (.add e1 e2) = evalE e1 + evalE e2 := by
  funext ω; simp [evalE]

private lemma evalE_mul_fun (e1 e2 : Expr) : evalE (.mul e1 e2) = evalE e1 * evalE e2 := by
  funext ω; simp [evalE]

private lemma evalE_scale_fun (c : ℚ) (e : Expr) :
    evalE (.scale c e) = fun ω => (c : ℝ) * evalE e ω := by
  funext ω; simp [evalE]

private lemma evalE_sqrtScale_fun (c : ℚ) (e : Expr) :
    evalE (.sqrtScale c e) = fun ω => Real.sqrt (c : ℝ) * evalE e ω := by
  funext ω; simp [evalE]

private lemma memLp_of_const_mul {f : (Key → ℝ) → ℝ} {q : ENNReal} {c : ℝ} (hc : c ≠ 0)
    (h : MemLp (fun ω => c * f ω) q PE) : MemLp f q PE := by
  have h2 : MemLp (fun ω => c⁻¹ * (c * f ω)) q PE := h.const_mul _
  have h3 : (fun ω => c⁻¹ * (c * f ω)) = f := by
    funext ω; field_simp
  rwa [h3] at h2

private lemma inLp_two_iff (e : Expr) : ExprInLp e 2 ↔ MemLp (evalE e) 2 PE := by
  unfold ExprInLp
  have : ENNReal.ofReal (((2 : ℚ) : ℝ)) = 2 := by norm_num
  rw [this]

private lemma fst_mem_drawIds {e : Expr} {k : Key} (hk : k ∈ keys e) : k.1 ∈ e.drawIds := by
  have hk' : k ∈ e.drawDecls := by simpa [keys] using hk
  rw [drawIds_eq_map]; exact List.mem_map_of_mem hk'

-- ---------------------------------------------------------------------------
-- L^p
-- ---------------------------------------------------------------------------

theorem inLp_of_bounded (e : Expr) (p : ℚ) (hp : p ≥ 1) (h : ExprBounded e) : ExprInLp e p := by
  unfold ExprBounded at h
  unfold ExprInLp
  exact h.mono_exponent le_top

theorem inLp_add (e1 e2 : Expr) (p : ℚ) (hp : p ≥ 1) (h1 : ExprInLp e1 p) (h2 : ExprInLp e2 p) :
    ExprInLp (.add e1 e2) p := by
  unfold ExprInLp at *
  rw [evalE_add_fun]
  exact h1.add h2

theorem inLp_scale (c : ℚ) (e : Expr) (p : ℚ) (hp : p ≥ 1) (h : ExprInLp e p) :
    ExprInLp (.scale c e) p := by
  unfold ExprInLp at *
  rw [evalE_scale_fun]
  exact h.const_mul _

theorem not_inLp_scale (c : ℚ) (e : Expr) (p : ℚ) (hc : c ≠ 0) (hp : p ≥ 1)
    (h : ¬ ExprInLp e p) : ¬ ExprInLp (.scale c e) p := by
  intro hs
  apply h
  have hc' : (c : ℝ) ≠ 0 := by exact_mod_cast hc
  unfold ExprInLp at *
  rw [evalE_scale_fun] at hs
  exact memLp_of_const_mul hc' hs

theorem inLp_sqrtScale (c : ℚ) (e : Expr) (p : ℚ) (hp : p ≥ 1) (h : ExprInLp e p) :
    ExprInLp (.sqrtScale c e) p := by
  unfold ExprInLp at *
  rw [evalE_sqrtScale_fun]
  exact h.const_mul _

theorem not_inLp_sqrtScale (c : ℚ) (e : Expr) (p : ℚ) (hc : c > 0) (hp : p ≥ 1)
    (h : ¬ ExprInLp e p) : ¬ ExprInLp (.sqrtScale c e) p := by
  intro hs
  apply h
  have hc' : Real.sqrt (c : ℝ) ≠ 0 :=
    (Real.sqrt_pos.2 (by exact_mod_cast hc)).ne'
  unfold ExprInLp at *
  rw [evalE_sqrtScale_fun] at hs
  exact memLp_of_const_mul hc' hs

theorem inLp_mul_bounded_left (e1 e2 : Expr) (p : ℚ) (hp : p ≥ 1) (h1 : ExprBounded e1)
    (h2 : ExprInLp e2 p) : ExprInLp (.mul e1 e2) p := by
  unfold ExprBounded at h1
  unfold ExprInLp at *
  rw [evalE_mul_fun]
  exact h1.mul h2

theorem inLp_mul_bounded_right (e1 e2 : Expr) (p : ℚ) (hp : p ≥ 1) (h1 : ExprInLp e1 p)
    (h2 : ExprBounded e2) : ExprInLp (.mul e1 e2) p := by
  unfold ExprBounded at h2
  unfold ExprInLp at *
  rw [evalE_mul_fun]
  exact h1.mul h2

theorem inLp_mul_indep (e1 e2 : Expr) (p : ℚ) (hp : p ≥ 1) (hi : ExprIndep e1 e2)
    (h1 : ExprInLp e1 p) (h2 : ExprInLp e2 p) : ExprInLp (.mul e1 e2) p := by
  have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hp0 : (0 : ℝ) < (p : ℝ) := by linarith
  have hq0 : ENNReal.ofReal (p : ℝ) ≠ 0 := by simpa using hp0
  have hqt : ENNReal.ofReal (p : ℝ) ≠ ⊤ := ENNReal.ofReal_ne_top
  have hqr : (ENNReal.ofReal (p : ℝ)).toReal = (p : ℝ) := ENNReal.toReal_ofReal hp0.le
  have hm1 := measurable_evalE e1
  have hm2 := measurable_evalE e2
  have i1 : Integrable (fun ω => ‖evalE e1 ω‖ ^ (p : ℝ)) PE := by
    have := (integrable_norm_rpow_iff hm1.aestronglyMeasurable hq0 hqt).2 h1
    simpa [hqr] using this
  have i2 : Integrable (fun ω => ‖evalE e2 ω‖ ^ (p : ℝ)) PE := by
    have := (integrable_norm_rpow_iff hm2.aestronglyMeasurable hq0 hqt).2 h2
    simpa [hqr] using this
  have hφ : Measurable fun x : ℝ => ‖x‖ ^ (p : ℝ) := by fun_prop
  have ind : IndepFun (fun ω => ‖evalE e1 ω‖ ^ (p : ℝ)) (fun ω => ‖evalE e2 ω‖ ^ (p : ℝ)) PE :=
    IndepFun.comp (φ := fun x : ℝ => ‖x‖ ^ (p : ℝ)) (ψ := fun x : ℝ => ‖x‖ ^ (p : ℝ))
      hi hφ hφ
  have hint := ind.integrable_mul i1 i2
  have hmul : AEStronglyMeasurable (evalE (.mul e1 e2)) PE := by
    rw [evalE_mul_fun]; exact (hm1.mul hm2).aestronglyMeasurable
  unfold ExprInLp
  rw [← integrable_norm_rpow_iff hmul hq0 hqt, hqr]
  convert hint using 2 with ω
  simp [evalE_mul_fun, norm_mul, Real.mul_rpow]

theorem inLp_mul_holder (e1 e2 : Expr) (p : ℚ) (hp : p ≥ 1) (h1 : ExprInLp e1 (2 * p))
    (h2 : ExprInLp e2 (2 * p)) : ExprInLp (.mul e1 e2) p := by
  have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hp0 : (0 : ℝ) < (p : ℝ) := by linarith
  have : ENNReal.HolderTriple (ENNReal.ofReal (2 * (p : ℝ))) (ENNReal.ofReal (2 * (p : ℝ)))
      (ENNReal.ofReal (p : ℝ)) := by
    refine ⟨?_⟩
    rw [← ENNReal.ofReal_inv_of_pos (by positivity), ← ENNReal.ofReal_inv_of_pos hp0,
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    field_simp
    ring
  unfold ExprInLp at *
  push_cast at h1 h2
  rw [evalE_mul_fun]
  exact h1.mul h2

theorem indep_of_disjoint (e1 e2 : Expr) (h : listsDisjoint e1.drawIds e2.drawIds = true) :
    ExprIndep e1 e2 :=
  indepFun_evalE h

-- ---------------------------------------------------------------------------
-- Means and non-degeneracy
-- ---------------------------------------------------------------------------

theorem hasMean_const (c : ℚ) : ExprHasMean (.const c) c := by
  refine ⟨?_, ?_⟩
  · have : evalE (.const c) = fun _ => (c : ℝ) := by funext ω; simp [evalE]
    rw [this]; exact integrable_const _
  · simp [evalE]

theorem hasMean_add (e1 e2 : Expr) (a b : ℚ) (h1 : ExprHasMean e1 a) (h2 : ExprHasMean e2 b) :
    ExprHasMean (.add e1 e2) (a + b) := by
  obtain ⟨i1, m1⟩ := h1
  obtain ⟨i2, m2⟩ := h2
  refine ⟨?_, ?_⟩
  · rw [evalE_add_fun]; exact i1.add i2
  · rw [evalE_add_fun]
    have : ∫ ω, (evalE e1 + evalE e2) ω ∂PE = ∫ ω, evalE e1 ω ∂PE + ∫ ω, evalE e2 ω ∂PE :=
      integral_add i1 i2
    rw [this, m1, m2]; push_cast; rfl

theorem hasMean_scale (c : ℚ) (e : Expr) (a : ℚ) (h : ExprHasMean e a) :
    ExprHasMean (.scale c e) (c * a) := by
  obtain ⟨i, m⟩ := h
  refine ⟨?_, ?_⟩
  · rw [evalE_scale_fun]; exact i.const_mul _
  · rw [evalE_scale_fun, integral_const_mul, m]; push_cast; rfl

theorem hasMean_sqrtScale (c : ℚ) (e : Expr) (h : ExprHasMean e 0) :
    ExprHasMean (.sqrtScale c e) 0 := by
  obtain ⟨i, m⟩ := h
  refine ⟨?_, ?_⟩
  · rw [evalE_sqrtScale_fun]; exact i.const_mul _
  · rw [evalE_sqrtScale_fun, integral_const_mul, m]; simp

theorem nonDegen_scale (c : ℚ) (e : Expr) (hc : c ≠ 0) (h : ExprNonDegenerate e) :
    ExprNonDegenerate (.scale c e) := by
  intro d hd
  have hc' : (c : ℝ) ≠ 0 := by exact_mod_cast hc
  apply h (d / c)
  filter_upwards [hd] with ω hω
  simp only [evalE] at hω
  exact eq_div_of_mul_eq hc' (by rw [mul_comm]; exact hω)

theorem nonDegen_sqrtScale (c : ℚ) (e : Expr) (hc : c > 0) (h : ExprNonDegenerate e) :
    ExprNonDegenerate (.sqrtScale c e) := by
  intro d hd
  have hc' : Real.sqrt (c : ℝ) ≠ 0 := (Real.sqrt_pos.2 (by exact_mod_cast hc)).ne'
  apply h (d / Real.sqrt (c : ℝ))
  filter_upwards [hd] with ω hω
  simp only [evalE] at hω
  exact eq_div_of_mul_eq hc' (by rw [mul_comm]; exact hω)

private lemma nonDegen_add_aux {X Y : (Key → ℝ) → ℝ} (hX : Measurable X) (hY : Measurable Y)
    (hi : IndepFun X Y PE) (h : ∀ c : ℝ, ¬ ∀ᵐ ω ∂PE, X ω = c) :
    ∀ d : ℝ, ¬ ∀ᵐ ω ∂PE, (X + Y) ω = d := by
  intro d hd
  have hψ : Measurable fun y : ℝ => d - y := measurable_const.sub measurable_id
  have h1 : IndepFun X (fun ω => d - Y ω) PE :=
    IndepFun.comp (φ := fun x : ℝ => x) (ψ := fun y : ℝ => d - y) hi measurable_id hψ
  have h2 : (fun ω => d - Y ω) =ᵐ[PE] X := by
    filter_upwards [hd] with ω hω
    simp only [Pi.add_apply] at hω
    linarith
  have h3 : IndepFun X X PE := h1.congr (Filter.EventuallyEq.refl _ _) h2
  obtain ⟨c, hc⟩ := ae_eq_const_of_indepFun_self hX h3
  exact h c hc

theorem nonDegen_add_left (e1 e2 : Expr) (hi : ExprIndep e1 e2) (h : ExprNonDegenerate e1) :
    ExprNonDegenerate (.add e1 e2) := by
  intro d hd
  rw [evalE_add_fun] at hd
  exact nonDegen_add_aux (measurable_evalE e1) (measurable_evalE e2) hi h d hd

theorem nonDegen_add_right (e1 e2 : Expr) (hi : ExprIndep e1 e2) (h : ExprNonDegenerate e2) :
    ExprNonDegenerate (.add e1 e2) := by
  intro d hd
  rw [evalE_add_fun] at hd
  refine nonDegen_add_aux (measurable_evalE e2) (measurable_evalE e1) hi.symm h d ?_
  filter_upwards [hd] with ω hω
  simp only [Pi.add_apply] at hω ⊢
  linarith

-- ---------------------------------------------------------------------------
-- Exogeneity
-- ---------------------------------------------------------------------------

theorem uncorr_add (x u1 u2 : Expr) (h1 : ExprUncorr x u1) (h2 : ExprUncorr x u2) :
    ExprUncorr x (.add u1 u2) := by
  obtain ⟨hx, hu1, c1⟩ := h1
  obtain ⟨-, hu2, c2⟩ := h2
  refine ⟨hx, ?_, ?_⟩
  · rw [evalE_add_fun]; exact hu1.add hu2
  · rw [evalE_add_fun, covariance_add_right hx hu1 hu2, c1, c2, add_zero]

theorem uncorr_indep (x eps : Expr) (hx : ExprInLp x 2) (he : ExprInLp eps 2)
    (hm : ExprHasMean eps 0) (hd : listsDisjoint eps.drawIds x.drawIds = true) :
    ExprUncorr x eps := by
  have hx' := (inLp_two_iff x).1 hx
  have he' := (inLp_two_iff eps).1 he
  exact ⟨hx', he', (indepFun_evalE hd).symm.covariance_eq_zero hx' he'⟩

private lemma uncorr_mul_aux (x h eps : Expr) (hx : ExprInLp x 2) (hh : ExprInLp h 2)
    (he : ExprInLp eps 2) (hm : ExprHasMean eps 0)
    (hd : listsDisjoint eps.drawIds (x.drawIds ++ h.drawIds) = true) :
    ExprUncorr x (.mul h eps) := by
  have hx' := (inLp_two_iff x).1 hx
  have hh' := (inLp_two_iff h).1 hh
  have he' := (inLp_two_iff eps).1 he
  have hind : IndepFun (fun ω => (evalE x ω, evalE h ω)) (evalE eps) PE := by
    refine indepFun_of_disjoint (S := keys x ∪ keys h) (T := keys eps) ?_
      ((measurable_evalE x).prodMk (measurable_evalE h)) (measurable_evalE eps) ?_ ?_
    · rw [Finset.disjoint_left]
      intro k hk hkT
      have h1 := keys_fst_notMem hd k hkT
      rcases Finset.mem_union.1 hk with hk | hk
      · exact h1 (List.mem_append_left _ (fst_mem_drawIds hk))
      · exact h1 (List.mem_append_right _ (fst_mem_drawIds hk))
    · intro ω ω' hω
      exact Prod.ext (evalE_congr x fun k hk => hω k (Finset.mem_union_left _ hk))
        (evalE_congr h fun k hk => hω k (Finset.mem_union_right _ hk))
    · intro ω ω' hω
      exact evalE_congr eps hω
  have hxh_e : IndepFun (evalE x * evalE h) (evalE eps) PE :=
    IndepFun.comp (φ := fun q : ℝ × ℝ => q.1 * q.2) (ψ := fun y : ℝ => y) hind
      (measurable_fst.mul measurable_snd) measurable_id
  have hh_e : IndepFun (evalE h) (evalE eps) PE :=
    IndepFun.comp (φ := fun q : ℝ × ℝ => q.2) (ψ := fun y : ℝ => y) hind
      measurable_snd measurable_id
  have hhe : MemLp (evalE h * evalE eps) 2 PE := by
    have := (inLp_two_iff _).1 (inLp_mul_indep h eps 2 (by norm_num) hh_e hh he)
    rwa [evalE_mul_fun] at this
  have ix : Integrable (evalE x) PE := hx'.integrable (by norm_num)
  have ih : Integrable (evalE h) PE := hh'.integrable (by norm_num)
  have ie : Integrable (evalE eps) PE := he'.integrable (by norm_num)
  have ixh : Integrable (evalE x * evalE h) PE := hx'.integrable_mul hh'
  have m_e : ∫ ω, evalE eps ω ∂PE = 0 := by simpa using hm.2
  have e1 : PE[evalE h * evalE eps] = 0 := by
    rw [hh_e.integral_mul_eq_mul_integral ih.aestronglyMeasurable ie.aestronglyMeasurable]
    simp [m_e]
  have e2 : PE[evalE x * (evalE h * evalE eps)] = 0 := by
    rw [← mul_assoc,
      hxh_e.integral_mul_eq_mul_integral ixh.aestronglyMeasurable ie.aestronglyMeasurable]
    simp [m_e]
  refine ⟨hx', ?_, ?_⟩
  · rw [evalE_mul_fun]; exact hhe
  · rw [evalE_mul_fun, covariance_eq_sub hx' hhe, e1, e2]; simp

theorem uncorr_mul_left (x h eps : Expr) (hx : ExprInLp x 2) (hh : ExprInLp h 2)
    (he : ExprInLp eps 2) (hm : ExprHasMean eps 0)
    (hd : listsDisjoint eps.drawIds (x.drawIds ++ h.drawIds) = true) :
    ExprUncorr x (.mul h eps) :=
  uncorr_mul_aux x h eps hx hh he hm hd

theorem uncorr_mul_right (x h eps : Expr) (hx : ExprInLp x 2) (hh : ExprInLp h 2)
    (he : ExprInLp eps 2) (hm : ExprHasMean eps 0)
    (hd : listsDisjoint eps.drawIds (x.drawIds ++ h.drawIds) = true) :
    ExprUncorr x (.mul eps h) := by
  have e : evalE (.mul eps h) = evalE (.mul h eps) := by
    funext ω; simp [evalE, mul_comm]
  unfold ExprUncorr
  rw [e]
  exact uncorr_mul_aux x h eps hx hh he hm hd

-- ---------------------------------------------------------------------------
-- Full-support (both tails positive) laws
-- ---------------------------------------------------------------------------

theorem draw_fullSupport (id : String) (d : Dist) (hwf : d.wellFormed = true)
    (h : LawFullSupport d.law) : ExprFullSupport (.draw id d) := by
  intro M
  have hm : Measurable (fun ω : Key → ℝ => ω (id, d)) := measurable_pi_apply (id, d)
  have hmap : PE.map (fun ω => ω (id, d)) = d.law := by
    rw [map_eval_PE, pLaw_of_wellFormed hwf]
  obtain ⟨hl, hr⟩ := h M
  constructor
  · have : PE {ω | evalE (.draw id d) ω < -M} = d.law (Set.Iio (-M)) := by
      rw [← hmap, Measure.map_apply hm measurableSet_Iio]; rfl
    rwa [this]
  · have : PE {ω | M < evalE (.draw id d) ω} = d.law (Set.Ioi M) := by
      rw [← hmap, Measure.map_apply hm measurableSet_Ioi]; rfl
    rwa [this]

private lemma fullSupport_const_mul {e : Expr} {c : ℝ} (hc : c ≠ 0) (h : ExprFullSupport e) :
    ∀ M : ℝ, 0 < PE {ω | c * evalE e ω < -M} ∧ 0 < PE {ω | M < c * evalE e ω} := by
  intro M
  rcases lt_or_gt_of_ne hc with hneg | hpos
  · have hpos' : 0 < -c := neg_pos.2 hneg
    obtain ⟨hl, hr⟩ := h (M / (-c))
    constructor
    · have heq : {ω | c * evalE e ω < -M} = {ω | M / (-c) < evalE e ω} := by
        ext ω; simp only [Set.mem_ofPred_eq, div_lt_iff₀' hpos']; constructor <;> intro hx <;> linarith
      rwa [heq]
    · have heq : {ω | M < c * evalE e ω} = {ω | evalE e ω < -(M / (-c))} := by
        ext ω; simp only [Set.mem_ofPred_eq]
        rw [show -(M / (-c)) = (-M) / (-c) by ring, lt_div_iff₀' hpos']
        constructor <;> intro hx <;> linarith
      rwa [heq]
  · obtain ⟨hl, hr⟩ := h (M / c)
    constructor
    · have heq : {ω | c * evalE e ω < -M} = {ω | evalE e ω < -(M / c)} := by
        ext ω; simp only [Set.mem_ofPred_eq]
        rw [show -(M / c) = (-M) / c by ring, lt_div_iff₀' hpos]
      rwa [heq]
    · have heq : {ω | M < c * evalE e ω} = {ω | M / c < evalE e ω} := by
        ext ω; simp only [Set.mem_ofPred_eq, div_lt_iff₀' hpos]
      rwa [heq]

theorem fullSupport_scale (c : ℚ) (e : Expr) (hc : c ≠ 0) (h : ExprFullSupport e) :
    ExprFullSupport (.scale c e) :=
  fullSupport_const_mul (by exact_mod_cast hc) h

theorem fullSupport_sqrtScale (c : ℚ) (e : Expr) (hc : c > 0) (h : ExprFullSupport e) :
    ExprFullSupport (.sqrtScale c e) :=
  fullSupport_const_mul (Real.sqrt_pos.2 (by exact_mod_cast hc)).ne' h

private lemma exists_pos_abs_le (e : Expr) : ∃ B : ℝ, 0 < PE {ω | |evalE e ω| ≤ B} := by
  have huniv : (⋃ n : ℕ, {ω | |evalE e ω| ≤ (n : ℝ)}) = Set.univ := by
    ext ω; simp only [Set.mem_iUnion, Set.mem_setOf_eq, Set.mem_univ, iff_true]
    exact exists_nat_ge |evalE e ω|
  by_contra hall
  push_neg at hall
  have hzero : ∀ n : ℕ, PE {ω | |evalE e ω| ≤ (n : ℝ)} = 0 :=
    fun n => le_antisymm (hall n) zero_le
  have h0 : PE Set.univ = 0 := by
    rw [← huniv, measure_iUnion_null hzero]
  simp at h0

theorem fullSupport_add_left (e1 e2 : Expr) (hi : ExprIndep e1 e2) (h1 : ExprFullSupport e1) :
    ExprFullSupport (.add e1 e2) := by
  obtain ⟨B, hB⟩ := exists_pos_abs_le e2
  intro M
  obtain ⟨hl, hr⟩ := h1 (M + B)
  have hS2 : MeasurableSet (Set.Icc (-B) B) := measurableSet_Icc
  have hB' : 0 < PE (evalE e2 ⁻¹' Set.Icc (-B) B) := by
    have : evalE e2 ⁻¹' Set.Icc (-B) B = {ω | |evalE e2 ω| ≤ B} := by
      ext ω; simp [abs_le]
    rwa [this]
  constructor
  · have hsub : (evalE e1 ⁻¹' Set.Iio (-(M + B))) ∩ (evalE e2 ⁻¹' Set.Icc (-B) B) ⊆
        {ω | evalE (.add e1 e2) ω < -M} := by
      intro ω ⟨hω1, hω2⟩
      simp only [Set.mem_preimage, Set.mem_Iio, Set.mem_Icc] at hω1 hω2
      simp only [Set.mem_setOf_eq, evalE]; linarith
    have hind := hi.measure_inter_preimage_eq_mul (Set.Iio (-(M + B))) (Set.Icc (-B) B)
      measurableSet_Iio hS2
    have hpos : 0 < PE ((evalE e1 ⁻¹' Set.Iio (-(M + B))) ∩ (evalE e2 ⁻¹' Set.Icc (-B) B)) := by
      rw [hind]; exact ENNReal.mul_pos hl.ne' hB'.ne'
    exact lt_of_lt_of_le hpos (measure_mono hsub)
  · have hsub : (evalE e1 ⁻¹' Set.Ioi (M + B)) ∩ (evalE e2 ⁻¹' Set.Icc (-B) B) ⊆
        {ω | M < evalE (.add e1 e2) ω} := by
      intro ω ⟨hω1, hω2⟩
      simp only [Set.mem_preimage, Set.mem_Ioi, Set.mem_Icc] at hω1 hω2
      simp only [Set.mem_setOf_eq, evalE]; linarith
    have hind := hi.measure_inter_preimage_eq_mul (Set.Ioi (M + B)) (Set.Icc (-B) B)
      measurableSet_Ioi hS2
    have hpos : 0 < PE ((evalE e1 ⁻¹' Set.Ioi (M + B)) ∩ (evalE e2 ⁻¹' Set.Icc (-B) B)) := by
      rw [hind]; exact ENNReal.mul_pos hr.ne' hB'.ne'
    exact lt_of_lt_of_le hpos (measure_mono hsub)

theorem fullSupport_add_right (e1 e2 : Expr) (hi : ExprIndep e1 e2) (h2 : ExprFullSupport e2) :
    ExprFullSupport (.add e1 e2) := by
  have heq : evalE (.add e1 e2) = evalE (.add e2 e1) := by
    funext ω; simp [evalE, add_comm]
  unfold ExprFullSupport
  rw [heq]
  exact fullSupport_add_left e2 e1 hi.symm h2

theorem not_support_logistic_of_fullSupport (e : Expr) (lo hi : ℚ) (h : ExprFullSupport e)
    (hlohi : lo > 0 ∨ hi < 1) : ¬ ExprSupport (.logistic e) ⟨.fin lo, .fin hi⟩ := by
  intro hae
  simp only [ExprSupport, evalE, Interval.Contains, ExtRat.LeR, ExtRat.GeR] at hae
  rcases hlohi with hlo | hhi
  · have hloR : (0 : ℝ) < lo := by exact_mod_cast hlo
    obtain ⟨t, ht⟩ := (Real.tendsto_sigmoid_atBot.eventually (gt_mem_nhds hloR)).exists
    have hnull : PE {ω | evalE e ω < -(-t)} = 0 := by
      rw [measure_eq_zero_iff_ae_notMem]
      filter_upwards [hae] with ω hω hlt
      simp only [Set.mem_setOf_eq, neg_neg] at hlt
      exact absurd hω.1 (not_le.2 (lt_trans (Real.sigmoid_lt hlt) ht))
    exact (h (-t)).1.ne' hnull
  · have hhiR : (hi : ℝ) < 1 := by exact_mod_cast hhi
    obtain ⟨t, ht⟩ := (Real.tendsto_sigmoid_atTop.eventually (lt_mem_nhds hhiR)).exists
    have hnull : PE {ω | t < evalE e ω} = 0 := by
      rw [measure_eq_zero_iff_ae_notMem]
      filter_upwards [hae] with ω hω hgt
      exact absurd hω.2 (not_le.2 (lt_trans ht (Real.sigmoid_lt hgt)))
    exact (h t).2.ne' hnull

-- ---------------------------------------------------------------------------
-- Finite-MGF (`exp(e) ∈ L^p` for all finite `p ≥ 1`) laws
-- ---------------------------------------------------------------------------

theorem draw_expAllLp (id : String) (d : Dist) (hwf : d.wellFormed = true)
    (h : LawExpAllLp d.law) : ExprExpAllLp (.draw id d) := by
  intro t
  have hm : Measurable (fun ω : Key → ℝ => ω (id, d)) := measurable_pi_apply (id, d)
  have hmap : PE.map (fun ω => ω (id, d)) = d.law := by
    rw [map_eval_PE, pLaw_of_wellFormed hwf]
  have ht := h t
  rw [← hmap] at ht
  exact (integrable_map_measure
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).aestronglyMeasurable
    hm.aemeasurable).1 ht

theorem expAllLp_const (c : ℚ) : ExprExpAllLp (.const c) := by
  intro t; simp [evalE]

theorem expAllLp_of_bounded (e : Expr) (h : ExprBounded e) : ExprExpAllLp e := by
  intro t
  have hM : eLpNormEssSup (evalE e) PE ≠ ⊤ := by
    have := h.eLpNorm_ne_top
    rwa [eLpNorm_exponent_top (measurable_evalE e).aestronglyMeasurable] at this
  set B := (eLpNormEssSup (evalE e) PE).toReal
  have hbound : ∀ᵐ ω ∂PE, ‖Real.exp (t * evalE e ω)‖ ≤ Real.exp (|t| * B) := by
    filter_upwards [ae_le_eLpNormEssSup (μ := PE) (f := evalE e)] with ω hω
    rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_le_iff_le_toReal hM] at hω
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    refine Real.exp_le_exp.2 ?_
    calc t * evalE e ω ≤ |t * evalE e ω| := le_abs_self _
      _ = |t| * |evalE e ω| := abs_mul t _
      _ ≤ |t| * B := mul_le_mul_of_nonneg_left hω (abs_nonneg t)
  exact Integrable.of_bound
    ((Real.continuous_exp.measurable.comp ((measurable_evalE e).const_mul t)).aestronglyMeasurable)
    (Real.exp (|t| * B)) hbound

theorem expAllLp_scale (c : ℚ) (e : Expr) (h : ExprExpAllLp e) : ExprExpAllLp (.scale c e) := by
  intro t
  have : (fun ω => Real.exp (t * evalE (.scale c e) ω)) =
      fun ω => Real.exp ((t * (c : ℝ)) * evalE e ω) := by
    funext ω; simp [evalE, mul_assoc]
  rw [this]; exact h (t * (c : ℝ))

theorem expAllLp_sqrtScale (c : ℚ) (e : Expr) (_ : c ≥ 0) (h : ExprExpAllLp e) :
    ExprExpAllLp (.sqrtScale c e) := by
  intro t
  have : (fun ω => Real.exp (t * evalE (.sqrtScale c e) ω)) =
      fun ω => Real.exp ((t * Real.sqrt (c : ℝ)) * evalE e ω) := by
    funext ω; simp [evalE, mul_assoc]
  rw [this]; exact h (t * Real.sqrt (c : ℝ))

theorem expAllLp_add (e1 e2 : Expr) (h1 : ExprExpAllLp e1) (h2 : ExprExpAllLp e2) :
    ExprExpAllLp (.add e1 e2) := by
  intro t
  have hdom : Integrable (fun ω => Real.exp ((2 * t) * evalE e1 ω) + Real.exp ((2 * t) * evalE e2 ω)) PE :=
    (h1 (2 * t)).add (h2 (2 * t))
  refine Integrable.mono' hdom
    ((Real.continuous_exp.measurable.comp ((measurable_evalE (.add e1 e2)).const_mul t)).aestronglyMeasurable)
    (ae_of_all _ fun ω => ?_)
  simp only [evalE, Real.norm_of_nonneg (Real.exp_pos _).le]
  have h1' : Real.exp (t * (evalE e1 ω + evalE e2 ω)) =
      Real.exp (t * evalE e1 ω) * Real.exp (t * evalE e2 ω) := by
    rw [mul_add, Real.exp_add]
  have hsq1 : Real.exp (t * evalE e1 ω) ^ 2 = Real.exp ((2 * t) * evalE e1 ω) := by
    rw [sq, ← Real.exp_add]; congr 1; ring
  have hsq2 : Real.exp (t * evalE e2 ω) ^ 2 = Real.exp ((2 * t) * evalE e2 ω) := by
    rw [sq, ← Real.exp_add]; congr 1; ring
  rw [h1', ← hsq1, ← hsq2]
  nlinarith [sq_nonneg (Real.exp (t * evalE e1 ω) - Real.exp (t * evalE e2 ω))]

theorem inLp_exp_of_expAllLp (e : Expr) (p : ℚ) (hp : p ≥ 1) (h : ExprExpAllLp e) :
    ExprInLp (.exp e) p := by
  have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hp0 : (0 : ℝ) < (p : ℝ) := by linarith
  have hq0 : ENNReal.ofReal (p : ℝ) ≠ 0 := by simpa using hp0
  have hqt : ENNReal.ofReal (p : ℝ) ≠ ⊤ := ENNReal.ofReal_ne_top
  have hqr : (ENNReal.ofReal (p : ℝ)).toReal = (p : ℝ) := ENNReal.toReal_ofReal hp0.le
  unfold ExprInLp
  rw [← integrable_norm_rpow_iff (measurable_evalE (.exp e)).aestronglyMeasurable hq0 hqt, hqr]
  have heq : (fun ω => ‖evalE (.exp e) ω‖ ^ (p : ℝ)) = fun ω => Real.exp ((p : ℝ) * evalE e ω) := by
    funext ω
    simp only [evalE, Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_mul, mul_comm]
  rw [heq]
  exact h (p : ℝ)

-- ---------------------------------------------------------------------------
-- Additive cancellation mean laws (for ATE `Y1 - Y0`)
-- ---------------------------------------------------------------------------

theorem hasMean_sub_self (a : Expr) (_ : ExprInLp a 1) :
    ExprHasMean (.add a (.scale (-1) a)) 0 := by
  have heq : evalE (.add a (.scale (-1) a)) = fun _ => (0 : ℝ) := by
    funext ω; simp [evalE]
  unfold ExprHasMean
  rw [heq]
  exact ⟨integrable_const 0, by simp⟩

theorem hasMean_sub_add_left (a b : Expr) (m : ℚ) (_ : ExprInLp a 1) (hb : ExprHasMean b m) :
    ExprHasMean (.add (.add a b) (.scale (-1) a)) m := by
  have heq : evalE (.add (.add a b) (.scale (-1) a)) = evalE b := by
    funext ω; simp [evalE]
  unfold ExprHasMean at *
  rwa [heq]

theorem hasMean_sub_add_right (a b : Expr) (m : ℚ) (_ : ExprInLp b 1) (ha : ExprHasMean a m) :
    ExprHasMean (.add (.add a b) (.scale (-1) b)) m := by
  have heq : evalE (.add (.add a b) (.scale (-1) b)) = evalE a := by
    funext ω; simp [evalE]
  unfold ExprHasMean at *
  rwa [heq]

-- ---------------------------------------------------------------------------
-- Additional refutation laws (independent sums, self-squares, exp of full-support)
-- ---------------------------------------------------------------------------

private lemma ae_abs_le_of_bounded (e : Expr) (hb : ExprBounded e) :
    ∃ C : ℝ, ∀ᵐ ω ∂PE, |evalE e ω| ≤ C := by
  have hM : eLpNormEssSup (evalE e) PE ≠ ⊤ := by
    have := hb.eLpNorm_lt_top.ne
    rwa [eLpNorm_exponent_top (measurable_evalE e).aestronglyMeasurable] at this
  refine ⟨(eLpNormEssSup (evalE e) PE).toReal, ?_⟩
  filter_upwards [ae_le_eLpNormEssSup (μ := PE) (f := evalE e)] with ω hω
  rwa [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_le_iff_le_toReal hM] at hω

theorem not_bounded_add_left (e1 e2 : Expr) (hi : ExprIndep e1 e2) (h1 : ¬ ExprBounded e1) :
    ¬ ExprBounded (.add e1 e2) := by
  intro hb
  obtain ⟨C, hC⟩ := ae_abs_le_of_bounded (.add e1 e2) hb
  obtain ⟨B, hB⟩ := exists_pos_abs_le e2
  have hB' : 0 < PE (evalE e2 ⁻¹' Set.Icc (-B) B) := by
    have : evalE e2 ⁻¹' Set.Icc (-B) B = {ω | |evalE e2 ω| ≤ B} := by
      ext ω; simp [abs_le]
    rwa [this]
  have hM : 0 < PE (evalE e1 ⁻¹' (Set.Icc (-(C + B)) (C + B))ᶜ) := by
    by_contra h0
    have hzero : PE (evalE e1 ⁻¹' (Set.Icc (-(C + B)) (C + B))ᶜ) = 0 :=
      le_antisymm (not_lt.mp h0) zero_le
    apply h1
    refine memLp_top_of_bound (measurable_evalE e1).aestronglyMeasurable (C + B) ?_
    rw [ae_iff]
    have hsub : {ω | ¬ ‖evalE e1 ω‖ ≤ C + B} ⊆ evalE e1 ⁻¹' (Set.Icc (-(C + B)) (C + B))ᶜ := by
      intro ω hω
      simp only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_Icc, Set.mem_setOf_eq,
        Real.norm_eq_abs, abs_le] at hω ⊢
      exact hω
    exact measure_mono_null hsub hzero
  have hind := hi.measure_inter_preimage_eq_mul
    (Set.Icc (-(C + B)) (C + B))ᶜ (Set.Icc (-B) B) measurableSet_Icc.compl measurableSet_Icc
  have hpos : 0 < PE ((evalE e1 ⁻¹' (Set.Icc (-(C + B)) (C + B))ᶜ) ∩
      (evalE e2 ⁻¹' Set.Icc (-B) B)) := by
    rw [hind]; exact ENNReal.mul_pos hM.ne' hB'.ne'
  have hnull : PE ((evalE e1 ⁻¹' (Set.Icc (-(C + B)) (C + B))ᶜ) ∩
      (evalE e2 ⁻¹' Set.Icc (-B) B)) = 0 := by
    rw [measure_eq_zero_iff_ae_notMem]
    filter_upwards [hC] with ω hω ⟨hω1, hω2⟩
    simp only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_Icc] at hω1 hω2
    simp only [evalE, abs_le] at hω
    exact hω1 ⟨by linarith, by linarith⟩
  exact hpos.ne' hnull

theorem not_bounded_add_right (e1 e2 : Expr) (hi : ExprIndep e1 e2) (h2 : ¬ ExprBounded e2) :
    ¬ ExprBounded (.add e1 e2) := by
  have heq : evalE (.add e1 e2) = evalE (.add e2 e1) := by
    funext ω; simp [evalE, add_comm]
  unfold ExprBounded
  rw [heq]
  exact not_bounded_add_left e2 e1 hi.symm h2

theorem not_bounded_exp_of_fullSupport (e : Expr) (h : ExprFullSupport e) :
    ¬ ExprBounded (.exp e) := by
  intro hb
  obtain ⟨C, hC⟩ := ae_abs_le_of_bounded (.exp e) hb
  let M : ℝ := Real.log (max C 1 + 1)
  have hpos : 0 < max C 1 + 1 := by positivity
  have hnull : PE {ω | M < evalE e ω} = 0 := by
    rw [measure_eq_zero_iff_ae_notMem]
    filter_upwards [hC] with ω hω hgt
    simp only [evalE, abs_of_pos (Real.exp_pos _)] at hω
    have hexp : max C 1 + 1 < Real.exp (evalE e ω) := by
      calc max C 1 + 1 = Real.exp M := (Real.exp_log hpos).symm
        _ < Real.exp (evalE e ω) := Real.exp_lt_exp.mpr hgt
    linarith [le_max_left C 1]
  exact (h M).2.ne' hnull

theorem not_inLp_add_left (e1 e2 : Expr) (p : ℚ) (hp : p ≥ 1) (hi : ExprIndep e1 e2)
    (h1 : ¬ ExprInLp e1 p) : ¬ ExprInLp (.add e1 e2) p := by
  intro hadd
  apply h1
  have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hp0 : (0 : ℝ) < (p : ℝ) := by linarith
  have hq0 : ENNReal.ofReal (p : ℝ) ≠ 0 := by simpa using hp0
  have hqt : ENNReal.ofReal (p : ℝ) ≠ ⊤ := ENNReal.ofReal_ne_top
  have hqr : (ENNReal.ofReal (p : ℝ)).toReal = (p : ℝ) := ENNReal.toReal_ofReal hp0.le
  obtain ⟨B, hB⟩ := exists_pos_abs_le e2
  have hB0 : (0 : ℝ) ≤ B := by
    by_contra hlt
    have hempty : {ω | |evalE e2 ω| ≤ B} = ∅ := by
      ext ω; simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_le]
      exact lt_of_lt_of_le (not_le.mp hlt) (abs_nonneg _)
    rw [hempty, measure_empty] at hB
    exact lt_irrefl 0 hB
  let S2 : Set ℝ := Set.Icc (-B) B
  have hS2m : MeasurableSet S2 := measurableSet_Icc
  have hB' : 0 < PE (evalE e2 ⁻¹' S2) := by
    have : evalE e2 ⁻¹' S2 = {ω | |evalE e2 ω| ≤ B} := by ext ω; simp [S2, abs_le]
    rwa [this]
  have hm1 := measurable_evalE e1
  have hm2 := measurable_evalE e2
  have hmadd : Measurable (evalE (.add e1 e2)) := by
    rw [evalE_add_fun]; exact hm1.add hm2
  have iadd : Integrable (fun ω => ‖evalE (.add e1 e2) ω‖ ^ (p : ℝ)) PE := by
    have := (integrable_norm_rpow_iff hmadd.aestronglyMeasurable hq0 hqt).2 hadd
    simpa [hqr] using this
  let g1 : (Key → ℝ) → ENNReal := fun ω => ENNReal.ofReal (‖evalE e1 ω‖ ^ (p : ℝ))
  let g2 : (Key → ℝ) → ENNReal := (evalE e2 ⁻¹' S2).indicator (fun _ => (1 : ENNReal))
  have hg1m : Measurable g1 := by
    refine Measurable.ennreal_ofReal ?_
    exact (hm1.norm).pow_const (p : ℝ)
  have hg2m : Measurable g2 := measurable_const.indicator (hm2 hS2m)
  have hind_g : IndepFun g1 g2 PE := by
    have hφ : Measurable (fun x : ℝ => ENNReal.ofReal (‖x‖ ^ (p : ℝ))) :=
      Measurable.ennreal_ofReal (measurable_norm.pow_const (p : ℝ))
    have hψ : Measurable (S2.indicator (fun _ : ℝ => (1 : ENNReal))) :=
      measurable_const.indicator hS2m
    have heq1 : g1 = (fun x : ℝ => ENNReal.ofReal (‖x‖ ^ (p : ℝ))) ∘ evalE e1 := rfl
    have heq2 : g2 = (S2.indicator (fun _ : ℝ => (1 : ENNReal))) ∘ evalE e2 := by
      funext ω; by_cases hω : evalE e2 ω ∈ S2 <;> simp [g2, Set.indicator, hω]
    rw [heq1, heq2]
    exact IndepFun.comp hi hφ hψ
  have hprod_eq : ∫⁻ ω, g1 ω * g2 ω ∂PE = (∫⁻ ω, g1 ω ∂PE) * (∫⁻ ω, g2 ω ∂PE) :=
    lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun hg1m hg2m hind_g
  have hg2_int : ∫⁻ ω, g2 ω ∂PE = PE (evalE e2 ⁻¹' S2) := by
    simp [g2, lintegral_indicator (hm2 hS2m)]
  have hle : ∀ ω, g1 ω * g2 ω ≤
      ENNReal.ofReal ((2 : ℝ) ^ (p : ℝ) * (‖evalE (.add e1 e2) ω‖ ^ (p : ℝ) + B ^ (p : ℝ))) := by
    intro ω
    by_cases hω : ω ∈ evalE e2 ⁻¹' S2
    · simp only [g1, g2, Set.indicator_of_mem hω, mul_one]
      apply ENNReal.ofReal_le_ofReal
      have he2 : |evalE e2 ω| ≤ B := abs_le.mpr hω
      have htri : ‖evalE e1 ω‖ ≤ ‖evalE (.add e1 e2) ω‖ + B := by
        simp only [evalE, Real.norm_eq_abs]
        have := abs_add_le (evalE e1 ω + evalE e2 ω) (-evalE e2 ω)
        rw [add_neg_cancel_right, abs_neg] at this
        linarith
      have hmax : ‖evalE (.add e1 e2) ω‖ + B ≤ 2 * max ‖evalE (.add e1 e2) ω‖ B := by
        linarith [le_max_left ‖evalE (.add e1 e2) ω‖ B, le_max_right ‖evalE (.add e1 e2) ω‖ B]
      have hpow : ‖evalE e1 ω‖ ^ (p : ℝ) ≤ (2 * max ‖evalE (.add e1 e2) ω‖ B) ^ (p : ℝ) :=
        Real.rpow_le_rpow (norm_nonneg _) (htri.trans hmax) hp0.le
      rw [Real.mul_rpow (by norm_num) (le_trans hB0 (le_max_right _ _))] at hpow
      have hmaxp : (max ‖evalE (.add e1 e2) ω‖ B) ^ (p : ℝ) ≤
          ‖evalE (.add e1 e2) ω‖ ^ (p : ℝ) + B ^ (p : ℝ) := by
        rcases le_total ‖evalE (.add e1 e2) ω‖ B with hle' | hle'
        · rw [max_eq_right hle']
          linarith [Real.rpow_nonneg (norm_nonneg (evalE (.add e1 e2) ω)) (p : ℝ)]
        · rw [max_eq_left hle']
          linarith [Real.rpow_nonneg hB0 (p : ℝ)]
      exact hpow.trans (mul_le_mul_of_nonneg_left hmaxp (Real.rpow_nonneg (by norm_num) _))
    · simp [g2, Set.indicator_of_notMem hω]
  have hrhs_lt : ∫⁻ ω, ENNReal.ofReal ((2 : ℝ) ^ (p : ℝ) *
      (‖evalE (.add e1 e2) ω‖ ^ (p : ℝ) + B ^ (p : ℝ))) ∂PE < ⊤ := by
    have hint : Integrable (fun ω => (2 : ℝ) ^ (p : ℝ) *
        (‖evalE (.add e1 e2) ω‖ ^ (p : ℝ) + B ^ (p : ℝ))) PE :=
      (iadd.add (integrable_const _)).const_mul _
    have hfi : ∫⁻ ω, ‖(2 : ℝ) ^ (p : ℝ) *
        (‖evalE (.add e1 e2) ω‖ ^ (p : ℝ) + B ^ (p : ℝ))‖ₑ ∂PE < ⊤ := hint.hasFiniteIntegral
    have heq_fn : (fun ω => ENNReal.ofReal ((2 : ℝ) ^ (p : ℝ) *
        (‖evalE (.add e1 e2) ω‖ ^ (p : ℝ) + B ^ (p : ℝ)))) =
        (fun ω => ‖(2 : ℝ) ^ (p : ℝ) *
        (‖evalE (.add e1 e2) ω‖ ^ (p : ℝ) + B ^ (p : ℝ))‖ₑ) := by
      funext ω
      have hnn : 0 ≤ (2 : ℝ) ^ (p : ℝ) * (‖evalE (.add e1 e2) ω‖ ^ (p : ℝ) + B ^ (p : ℝ)) :=
        mul_nonneg (Real.rpow_nonneg (by norm_num) _)
          (add_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (Real.rpow_nonneg hB0 _))
      rw [← ofReal_norm, Real.norm_of_nonneg hnn]
    rwa [heq_fn]
  have hmul_lt : (∫⁻ ω, g1 ω ∂PE) * PE (evalE e2 ⁻¹' S2) < ⊤ := by
    rw [← hg2_int, ← hprod_eq]
    exact lt_of_le_of_lt (lintegral_mono hle) hrhs_lt
  have hg1_lt : ∫⁻ ω, g1 ω ∂PE < ⊤ := by
    by_contra htop
    rw [not_lt, top_le_iff] at htop
    rw [htop, ENNReal.top_mul hB'.ne'] at hmul_lt
    exact lt_irrefl ⊤ hmul_lt
  unfold ExprInLp
  rw [← integrable_norm_rpow_iff hm1.aestronglyMeasurable hq0 hqt, hqr]
  refine ⟨(hm1.norm.pow_const (p : ℝ)).aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral]
  convert hg1_lt using 1
  congr 1; ext ω
  rw [← ofReal_norm_eq_enorm, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]

theorem not_inLp_add_right (e1 e2 : Expr) (p : ℚ) (hp : p ≥ 1) (hi : ExprIndep e1 e2)
    (h2 : ¬ ExprInLp e2 p) : ¬ ExprInLp (.add e1 e2) p := by
  have heq : evalE (.add e1 e2) = evalE (.add e2 e1) := by
    funext ω; simp [evalE, add_comm]
  unfold ExprInLp
  rw [heq]
  exact not_inLp_add_left e2 e1 p hp hi.symm h2

theorem not_inLp_mul_self (e : Expr) (p : ℚ) (hp : p ≥ 1) (h : ¬ ExprInLp e (2 * p)) :
    ¬ ExprInLp (.mul e e) p := by
  intro hmul
  apply h
  have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hp0 : (0 : ℝ) < (p : ℝ) := by linarith
  have h2p0 : (0 : ℝ) < (2 * p : ℚ) := by push_cast; linarith
  have hq0 : ENNReal.ofReal (p : ℝ) ≠ 0 := by simpa using hp0
  have h2q0 : ENNReal.ofReal ((2 * p : ℚ) : ℝ) ≠ 0 := by simpa using h2p0
  have hqt : ENNReal.ofReal (p : ℝ) ≠ ⊤ := ENNReal.ofReal_ne_top
  have h2qt : ENNReal.ofReal ((2 * p : ℚ) : ℝ) ≠ ⊤ := ENNReal.ofReal_ne_top
  have hm := measurable_evalE e
  have hmmul : Measurable (evalE (.mul e e)) := by rw [evalE_mul_fun]; exact hm.mul hm
  have imul : Integrable (fun ω => ‖evalE (.mul e e) ω‖ ^ (p : ℝ)) PE := by
    have := (integrable_norm_rpow_iff hmmul.aestronglyMeasurable hq0 hqt).2 hmul
    simpa [ENNReal.toReal_ofReal hp0.le] using this
  unfold ExprInLp
  rw [← integrable_norm_rpow_iff hm.aestronglyMeasurable h2q0 h2qt,
    ENNReal.toReal_ofReal h2p0.le]
  convert imul using 2 with ω
  simp only [evalE_mul_fun, Pi.mul_apply, norm_mul, Rat.cast_mul, Rat.cast_ofNat]
  rw [← sq, ← Real.rpow_natCast ‖evalE e ω‖ 2, ← Real.rpow_mul (norm_nonneg _)]
  norm_num

-- ---------------------------------------------------------------------------
-- Tier 0 moment, symmetry, and mean laws
-- ---------------------------------------------------------------------------

theorem draw_hasSecondMean (id : String) (d : Dist) (m : ℚ) (h : d.wellFormed = true)
    (hm : LawHasSecondMean d.law m) : ExprHasMean (.mul (.draw id d) (.draw id d)) m := by
  have hmap : PE.map (fun ω => ω (id, d)) = d.law := by
    rw [map_eval_PE, pLaw_of_wellFormed h]
  have hmeas : Measurable (fun ω : Key → ℝ => ω (id, d)) := measurable_pi_apply (id, d)
  have hsq : Measurable (fun x : ℝ => x * x) := measurable_id.mul measurable_id
  have heq : evalE (.mul (.draw id d) (.draw id d)) = (fun x : ℝ => x * x) ∘ (fun ω => ω (id, d)) := by
    funext ω; rfl
  unfold ExprHasMean
  rw [heq]
  constructor
  · exact (integrable_map_measure hsq.aestronglyMeasurable hmeas.aemeasurable).1 (by
      rw [hmap]; exact hm.1)
  · change ∫ ω, (fun x : ℝ => x * x) (ω (id, d)) ∂PE = m
    rw [← integral_map hmeas.aemeasurable hsq.aestronglyMeasurable, hmap]
    exact hm.2

theorem draw_symZero (id : String) (d : Dist) (h : d.wellFormed = true)
    (hs : LawSymZero d.law) : ExprSymZero (.draw id d) := by
  have hmap : PE.map (fun ω => ω (id, d)) = d.law := by
    rw [map_eval_PE, pLaw_of_wellFormed h]
  have hmeas : Measurable (fun ω : Key → ℝ => ω (id, d)) := measurable_pi_apply (id, d)
  unfold ExprSymZero
  have hcomp : (fun ω : Key → ℝ => -evalE (.draw id d) ω) = (fun x : ℝ => -x) ∘ (fun ω => ω (id, d)) := rfl
  rw [hcomp, ← Measure.map_map measurable_neg hmeas]
  change PE.map (fun ω => ω (id, d)) = (PE.map (fun ω => ω (id, d))).map (fun x => -x)
  rw [hmap, hs]

theorem inLp_abs (e : Expr) (p : ℚ) (_ : p ≥ 1) (h : ExprInLp e p) : ExprInLp (.abs e) p := by
  unfold ExprInLp at *
  have heq : evalE (.abs e) = fun ω => |evalE e ω| := rfl
  rw [heq]
  exact h.abs

theorem not_inLp_abs (e : Expr) (p : ℚ) (_ : p ≥ 1) (h : ¬ ExprInLp e p) :
    ¬ ExprInLp (.abs e) p := by
  intro habs
  apply h
  exact habs.mono' (measurable_evalE e).aestronglyMeasurable (ae_of_all _ fun ω => by simp [evalE])

theorem inLp_center (e : Expr) (p : ℚ) (_ : p ≥ 1) (h : ExprInLp e p) :
    ExprInLp (.center e) p := by
  unfold ExprInLp at *
  exact h.sub (memLp_const _)

theorem not_inLp_center (e : Expr) (p : ℚ) (_ : p ≥ 1) (h : ¬ ExprInLp e p) :
    ¬ ExprInLp (.center e) p := by
  intro hc
  apply h
  have : evalE e = fun ω => evalE (.center e) ω + ∫ ω', evalE e ω' ∂PE := by
    funext ω; simp [evalE]
  unfold ExprInLp at *
  rw [this]
  exact hc.add (memLp_const _)

theorem fullSupport_center (e : Expr) (h : ExprFullSupport e) : ExprFullSupport (.center e) := by
  set μ := ∫ ω', evalE e ω' ∂PE
  intro M
  constructor
  · have hsub : {ω | evalE e ω < -(M + |μ|)} ⊆ {ω | evalE (.center e) ω < -M} := by
      intro ω hω
      simp only [Set.mem_setOf_eq, evalE] at hω ⊢
      linarith [le_abs_self μ, neg_abs_le μ]
    exact lt_of_lt_of_le (h (M + |μ|)).1 (measure_mono hsub)
  · have hsub : {ω | M + |μ| < evalE e ω} ⊆ {ω | M < evalE (.center e) ω} := by
      intro ω hω
      simp only [Set.mem_setOf_eq, evalE] at hω ⊢
      linarith [le_abs_self μ, neg_abs_le μ]
    exact lt_of_lt_of_le (h (M + |μ|)).2 (measure_mono hsub)

theorem expAllLp_center (e : Expr) (h : ExprExpAllLp e) : ExprExpAllLp (.center e) := by
  set μ := ∫ ω', evalE e ω' ∂PE
  intro t
  have heq : (fun ω => Real.exp (t * evalE (.center e) ω)) =
      fun ω => Real.exp (-(t * μ)) * Real.exp (t * evalE e ω) := by
    funext ω
    simp only [evalE]
    rw [← Real.exp_add]
    congr 1; ring
  rw [heq]
  exact (h t).const_mul _

theorem nonDegen_ind (e : Expr) (c : ℚ) (h : ExprFullSupport e) :
    ExprNonDegenerate (.ind e c) := by
  intro v hv
  have h1 : 0 < PE {ω | (c : ℝ) < evalE e ω} := (h (c : ℝ)).2
  have h0 : 0 < PE {ω | evalE e ω < -(max (|(c : ℝ)|) 0)} := (h (max |(c : ℝ)| 0)).1
  have hle : {ω | evalE e ω < -(max |(c : ℝ)| 0)} ⊆ {ω | ¬ (evalE e ω > (c : ℝ))} := by
    intro ω hω
    simp only [Set.mem_setOf_eq, gt_iff_lt, not_lt] at hω ⊢
    linarith [neg_abs_le (c : ℝ), le_max_left |(c : ℝ)| (0 : ℝ)]
  have h0' : 0 < PE {ω | ¬ (evalE e ω > (c : ℝ))} := lt_of_lt_of_le h0 (measure_mono hle)
  by_cases hv1 : v = 1
  · subst hv1
    have hnull : PE {ω | ¬ (evalE e ω > (c : ℝ))} = 0 := by
      rw [measure_eq_zero_iff_ae_notMem]
      filter_upwards [hv] with ω hω hnot
      simp only [evalE, Set.mem_setOf_eq] at hω hnot
      rw [if_neg hnot] at hω
      norm_num at hω
    exact h0'.ne' hnull
  · have hnull : PE {ω | (c : ℝ) < evalE e ω} = 0 := by
      rw [measure_eq_zero_iff_ae_notMem]
      filter_upwards [hv] with ω hω hgt
      simp only [evalE, Set.mem_setOf_eq] at hω hgt
      rw [if_pos hgt] at hω
      exact hv1 hω.symm
    exact h1.ne' hnull

theorem nonDegen_center (e : Expr) (h : ExprNonDegenerate e) : ExprNonDegenerate (.center e) := by
  intro c hc
  apply h (c + ∫ ω', evalE e ω' ∂PE)
  filter_upwards [hc] with ω hω
  simp only [evalE] at hω
  linarith

private lemma symZero_comp_odd {e : Expr} {f : ℝ → ℝ} (hf : Measurable f)
    (hodd : ∀ x, f (-x) = -f x) (hs : ExprSymZero e) :
    PE.map (fun ω => f (evalE e ω)) = PE.map (fun ω => -f (evalE e ω)) := by
  have hm := measurable_evalE e
  have hmn : Measurable (fun ω => -evalE e ω) := measurable_neg.comp hm
  have h1 : PE.map (fun ω => f (evalE e ω)) = (PE.map (evalE e)).map f :=
    (Measure.map_map hf hm).symm
  have h2 : PE.map (fun ω => -f (evalE e ω)) = (PE.map (fun ω => -evalE e ω)).map f := by
    rw [Measure.map_map hf hmn]
    congr 1; funext ω; exact (hodd (evalE e ω)).symm
  rw [h1, h2, hs]

theorem symZero_const_zero : ExprSymZero (.const 0) := by
  unfold ExprSymZero
  simp [evalE]

theorem symZero_scale (c : ℚ) (e : Expr) (h : ExprSymZero e) : ExprSymZero (.scale c e) :=
  symZero_comp_odd (f := fun x => (c : ℝ) * x) (measurable_const.mul measurable_id)
    (fun x => by ring) h

theorem symZero_sqrtScale (c : ℚ) (e : Expr) (_ : c ≥ 0) (h : ExprSymZero e) :
    ExprSymZero (.sqrtScale c e) :=
  symZero_comp_odd (f := fun x => Real.sqrt (c : ℝ) * x) (measurable_const.mul measurable_id)
    (fun x => by ring) h

theorem symZero_sin (e : Expr) (h : ExprSymZero e) : ExprSymZero (.sin e) :=
  symZero_comp_odd Real.continuous_sin.measurable Real.sin_neg h

theorem symZero_tanh (e : Expr) (h : ExprSymZero e) : ExprSymZero (.tanh e) := by
  have hc : Continuous Real.tanh := by
    have : Real.tanh = fun x => Real.sinh x / Real.cosh x := by
      funext x; exact Real.tanh_eq_sinh_div_cosh x
    rw [this]
    exact Real.continuous_sinh.div Real.continuous_cosh (fun x => (Real.cosh_pos x).ne')
  exact symZero_comp_odd hc.measurable Real.tanh_neg h

theorem symZero_add (e1 e2 : Expr) (hi : ExprIndep e1 e2)
    (h1 : ExprSymZero e1) (h2 : ExprSymZero e2) : ExprSymZero (.add e1 e2) := by
  have hm1 := measurable_evalE e1
  have hm2 := measurable_evalE e2
  have hm1n : Measurable (fun ω => -evalE e1 ω) := measurable_neg.comp hm1
  have hm2n : Measurable (fun ω => -evalE e2 ω) := measurable_neg.comp hm2
  have hpair1 : PE.map (fun ω => (evalE e1 ω, evalE e2 ω)) =
      (PE.map (evalE e1)).prod (PE.map (evalE e2)) :=
    (indepFun_iff_map_prod_eq_prod_map_map hm1.aemeasurable hm2.aemeasurable).1 hi
  have hi_neg : IndepFun (fun ω => -evalE e1 ω) (fun ω => -evalE e2 ω) PE :=
    hi.comp measurable_neg measurable_neg
  have hpair2 : PE.map (fun ω => (-evalE e1 ω, -evalE e2 ω)) =
      (PE.map (fun ω => -evalE e1 ω)).prod (PE.map (fun ω => -evalE e2 ω)) :=
    (indepFun_iff_map_prod_eq_prod_map_map hm1n.aemeasurable hm2n.aemeasurable).1 hi_neg
  have hpair : PE.map (fun ω => (evalE e1 ω, evalE e2 ω)) =
      PE.map (fun ω => (-evalE e1 ω, -evalE e2 ω)) := by
    rw [hpair1, hpair2, h1, h2]
  have hadd : Measurable (fun p : ℝ × ℝ => p.1 + p.2) := measurable_fst.add measurable_snd
  unfold ExprSymZero
  have hlhs : PE.map (evalE (.add e1 e2)) = (PE.map (fun ω => (evalE e1 ω, evalE e2 ω))).map (fun p => p.1 + p.2) := by
    rw [Measure.map_map hadd (hm1.prodMk hm2)]; rfl
  have hrhs : PE.map (fun ω => -evalE (.add e1 e2) ω) =
      (PE.map (fun ω => (-evalE e1 ω, -evalE e2 ω))).map (fun p => p.1 + p.2) := by
    rw [Measure.map_map hadd (hm1n.prodMk hm2n)]
    congr 1; funext ω; simp [evalE]; ring
  rw [hlhs, hrhs, hpair]

theorem hasMean_mul_indep (e1 e2 : Expr) (a b : ℚ) (hi : ExprIndep e1 e2)
    (h1 : ExprHasMean e1 a) (h2 : ExprHasMean e2 b) :
    ExprHasMean (.mul e1 e2) (a * b) := by
  unfold ExprHasMean at *
  have heq : evalE (.mul e1 e2) = evalE e1 * evalE e2 := rfl
  rw [heq]
  constructor
  · exact hi.integrable_mul h1.1 h2.1
  · have hm := hi.integral_mul_eq_mul_integral h1.1.aestronglyMeasurable h2.1.aestronglyMeasurable
    simp only [Pi.mul_apply] at hm ⊢
    rw [hm, h1.2, h2.2]
    push_cast; rfl

private lemma integral_eq_zero_of_symZero {e : Expr} (h : ExprSymZero e) :
    ∫ ω, evalE e ω ∂PE = 0 := by
  have hm := measurable_evalE e
  have h1 : ∫ ω, evalE e ω ∂PE = ∫ x, x ∂(PE.map (evalE e)) :=
    (integral_map hm.aemeasurable measurable_id'.aestronglyMeasurable).symm
  have h2 : ∫ ω, -evalE e ω ∂PE = ∫ x, x ∂(PE.map (fun ω => -evalE e ω)) :=
    (integral_map hm.neg.aemeasurable measurable_id'.aestronglyMeasurable).symm
  have heq : ∫ ω, evalE e ω ∂PE = ∫ ω, -evalE e ω ∂PE := by rw [h1, h2, h]
  rw [integral_neg] at heq
  linarith

theorem hasMean_sin_symZero (e : Expr) (h : ExprSymZero e) : ExprHasMean (.sin e) 0 := by
  refine ⟨Integrable.of_bound (measurable_evalE _).aestronglyMeasurable 1
    (ae_of_all _ fun ω => by simpa [evalE] using Real.abs_sin_le_one (evalE e ω)), ?_⟩
  rw [Rat.cast_zero]
  exact integral_eq_zero_of_symZero (symZero_sin e h)

theorem hasMean_tanh_symZero (e : Expr) (h : ExprSymZero e) : ExprHasMean (.tanh e) 0 := by
  refine ⟨Integrable.of_bound (measurable_evalE _).aestronglyMeasurable 1
    (ae_of_all _ fun ω => by simpa [evalE] using (Real.abs_tanh_lt_one (evalE e ω)).le), ?_⟩
  rw [Rat.cast_zero]
  exact integral_eq_zero_of_symZero (symZero_tanh e h)

theorem hasMean_center (e : Expr) (h : ExprInLp e 1) : ExprHasMean (.center e) 0 := by
  have hint : Integrable (evalE e) PE := by
    unfold ExprInLp at h
    simpa [ENNReal.ofReal_one, memLp_one_iff_integrable] using h
  refine ⟨hint.sub (integrable_const _), ?_⟩
  simp only [evalE, Rat.cast_zero]
  rw [integral_sub hint (integrable_const _), integral_const]
  simp

end DGPType.Model
