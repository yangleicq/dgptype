import DGPType.Model.ExprLaws
import DGPType.Model.MomentLaws
import DGPType.Model.DGPLaws

/-!
# DGPType.Model.T1VecLaws

Concrete semantics and proofs for the Tier 1 `t1vec` slice:

* vector rows (`DGP.iidVec`) and their exchangeability / cluster independence,
* Gaussian and jointly Gaussian laws of expressions (affine forms of independent normals),
* equal law (draw-ID renaming) and equal scale (equal variance) of two-sample arms,
  and the generalised two-sample exchangeability / cluster independence.

No axioms: everything is derived from Mathlib.
-/

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace DGPType.Model

-- ---------------------------------------------------------------------------
-- Affine forms of independent normal coordinates
-- ---------------------------------------------------------------------------

/-- `f` is a constant plus a finite real combination of independent normal coordinates. -/
def AffFn (f : (Key → ℝ) → ℝ) : Prop :=
  ∃ (s : Finset Key) (a : Key → ℝ) (b : ℝ),
    (∀ k ∈ s, ∃ mu sigma : ℚ, 0 < sigma ∧ k.2 = Dist.normal mu sigma) ∧
    (∀ k, k ∉ s → a k = 0) ∧ ∀ ω, f ω = b + ∑ k ∈ s, a k * ω k

lemma AffFn.congr {f g : (Key → ℝ) → ℝ} (hfg : ∀ ω, f ω = g ω) (h : AffFn f) : AffFn g := by
  obtain ⟨s, a, b, hs, ha, hf⟩ := h
  exact ⟨s, a, b, hs, ha, fun ω => (hfg ω).symm.trans (hf ω)⟩

lemma AffFn.const (b : ℝ) : AffFn (fun _ => b) :=
  ⟨∅, fun _ => 0, b, by simp, by simp, by simp⟩

lemma AffFn.smul (c : ℝ) {f : (Key → ℝ) → ℝ} (h : AffFn f) : AffFn (fun ω => c * f ω) := by
  obtain ⟨s, a, b, hs, ha, hf⟩ := h
  refine ⟨s, fun k => c * a k, c * b, hs, fun k hk => by simp [ha k hk], fun ω => ?_⟩
  show c * f ω = c * b + ∑ k ∈ s, (c * a k) * ω k
  rw [hf, mul_add, Finset.mul_sum]
  simp only [mul_assoc]

lemma AffFn.add {f g : (Key → ℝ) → ℝ} (hf : AffFn f) (hg : AffFn g) :
    AffFn (fun ω => f ω + g ω) := by
  classical
  obtain ⟨s1, a1, b1, hs1, ha1, hf1⟩ := hf
  obtain ⟨s2, a2, b2, hs2, ha2, hf2⟩ := hg
  refine ⟨s1 ∪ s2, fun k => a1 k + a2 k, b1 + b2, ?_, ?_, fun ω => ?_⟩
  · intro k hk
    rcases Finset.mem_union.1 hk with h | h
    exacts [hs1 k h, hs2 k h]
  · intro k hk
    rw [Finset.mem_union, not_or] at hk
    show a1 k + a2 k = 0
    rw [ha1 k hk.1, ha2 k hk.2, add_zero]
  · have e1 : ∑ k ∈ s1 ∪ s2, a1 k * ω k = ∑ k ∈ s1, a1 k * ω k :=
      (Finset.sum_subset Finset.subset_union_left
        (fun k _ hk => by simp [ha1 k hk])).symm
    have e2 : ∑ k ∈ s1 ∪ s2, a2 k * ω k = ∑ k ∈ s2, a2 k * ω k :=
      (Finset.sum_subset Finset.subset_union_right
        (fun k _ hk => by simp [ha2 k hk])).symm
    simp only [add_mul, Finset.sum_add_distrib, e1, e2]
    rw [hf1, hf2]
    ring

lemma AffFn.sum {ι : Type*} (t : Finset ι) (g : ι → (Key → ℝ) → ℝ)
    (h : ∀ i ∈ t, AffFn (g i)) : AffFn (fun ω => ∑ i ∈ t, g i ω) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using AffFn.const 0
  | insert i t hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

/-- `e` is a.s. a constant plus a real combination of independent normal coordinates. -/
def ExprAffNormal (e : Expr) : Prop := AffFn (evalE e)

/-- The law of `e` is a (possibly degenerate) real Gaussian. -/
def ExprGaussian (e : Expr) : Prop := ∃ (μ : ℝ) (v : ℝ≥0), PE.map (evalE e) = gaussianReal μ v

/-- Every real linear combination of the components has a Gaussian law. -/
def ExprJointGaussian (es : List Expr) : Prop :=
  ∀ a : Fin es.length → ℝ, ∃ (μ : ℝ) (v : ℝ≥0),
    PE.map (fun ω => ∑ c, a c * evalE (es.get c) ω) = gaussianReal μ v

theorem affNormal_draw (id : String) (mu sigma : ℚ) (hs : sigma > 0) :
    ExprAffNormal (.draw id (.normal mu sigma)) := by
  classical
  refine ⟨{(id, Dist.normal mu sigma)}, fun k => if k = (id, Dist.normal mu sigma) then 1 else 0,
    0, ?_, ?_, fun ω => ?_⟩
  · intro k hk
    rw [Finset.mem_singleton] at hk
    subst hk
    exact ⟨mu, sigma, hs, rfl⟩
  · intro k hk
    rw [Finset.mem_singleton] at hk
    simp [hk]
  · simp [evalE]

theorem affNormal_const (c : ℚ) : ExprAffNormal (.const c) := AffFn.const (c : ℝ)

theorem affNormal_scale (c : ℚ) (e : Expr) (h : ExprAffNormal e) : ExprAffNormal (.scale c e) :=
  (AffFn.smul (c : ℝ) h).congr (fun ω => by simp [evalE])

theorem affNormal_sqrtScale (c : ℚ) (e : Expr) (_ : c ≥ 0) (h : ExprAffNormal e) :
    ExprAffNormal (.sqrtScale c e) :=
  (AffFn.smul (Real.sqrt c) h).congr (fun ω => by simp [evalE])

theorem affNormal_add (e1 e2 : Expr) (h1 : ExprAffNormal e1) (h2 : ExprAffNormal e2) :
    ExprAffNormal (.add e1 e2) :=
  (AffFn.add h1 h2).congr (fun ω => by simp [evalE])

private lemma measurable_affSum (s : Finset Key) (a : Key → ℝ) :
    Measurable (fun ω : Key → ℝ => ∑ k ∈ s, a k * ω k) :=
  Finset.measurable_sum s fun k _ => measurable_const.mul (measurable_pi_apply k)

private lemma coord_law (k : Key) (mu sigma : ℚ) (hs : 0 < sigma) (hk : k.2 = Dist.normal mu sigma) :
    PE.map (fun ω => ω k) = gaussianReal mu (ratVar sigma) := by
  rw [map_eval_PE, hk, pLaw_of_wellFormed (by simpa [Dist.wellFormed] using hs)]
  rfl

private lemma gaussian_sum (s : Finset Key) (a : Key → ℝ)
    (hs : ∀ k ∈ s, ∃ mu sigma : ℚ, 0 < sigma ∧ k.2 = Dist.normal mu sigma) :
    ∃ (μ : ℝ) (v : ℝ≥0), PE.map (fun ω => ∑ k ∈ s, a k * ω k) = gaussianReal μ v := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨0, 0, ?_⟩
    simp [gaussianReal_zero_var, Measure.map_const]
  | insert k s hk ih =>
    obtain ⟨μ, v, h⟩ := ih fun j hj => hs j (Finset.mem_insert_of_mem hj)
    obtain ⟨mu, sigma, hsig, hk2⟩ := hs k (Finset.mem_insert_self _ _)
    have hX : HasLaw (fun ω : Key → ℝ => a k * ω k)
        (gaussianReal (a k * mu) (NNReal.mk ((a k) ^ 2) (sq_nonneg _) * ratVar sigma)) PE := by
      refine ⟨(measurable_const.mul (measurable_pi_apply k)).aemeasurable, ?_⟩
      have : PE.map (fun ω : Key → ℝ => a k * ω k) =
          (PE.map (fun ω : Key → ℝ => ω k)).map (fun x => a k * x) :=
        (Measure.map_map (measurable_const.mul measurable_id) (measurable_pi_apply k)).symm
      rw [this, coord_law k mu sigma hsig hk2]
      exact gaussianReal_map_const_mul (a k)
    have hY : HasLaw (fun ω : Key → ℝ => ∑ j ∈ s, a j * ω j) (gaussianReal μ v) PE :=
      ⟨(measurable_affSum s a).aemeasurable, h⟩
    have hind : IndepFun (fun ω : Key → ℝ => a k * ω k) (fun ω : Key → ℝ => ∑ j ∈ s, a j * ω j)
        PE :=
      indepFun_of_disjoint (S := {k}) (T := s) (Finset.disjoint_singleton_left.2 hk)
        (measurable_const.mul (measurable_pi_apply k)) (measurable_affSum s a)
        (fun ω ω' h => by simp [h k (Finset.mem_singleton_self _)])
        (fun ω ω' h => Finset.sum_congr rfl fun j hj => by rw [h j hj])
    have := gaussianReal_add_gaussianReal_of_indepFun hind hX hY
    have e : (fun ω : Key → ℝ => ∑ j ∈ insert k s, a j * ω j) =
        (fun ω : Key → ℝ => a k * ω k) + (fun ω : Key → ℝ => ∑ j ∈ s, a j * ω j) := by
      funext ω
      simp [Finset.sum_insert hk]
    rw [e]
    exact ⟨_, _, this⟩

private lemma affFn_gaussian {f : (Key → ℝ) → ℝ} (hf : AffFn f) :
    ∃ (μ : ℝ) (v : ℝ≥0), PE.map f = gaussianReal μ v := by
  obtain ⟨s, a, b, hs, _, hfe⟩ := hf
  obtain ⟨μ, v, h⟩ := gaussian_sum s a hs
  have e : f = (fun x => b + x) ∘ (fun ω : Key → ℝ => ∑ k ∈ s, a k * ω k) := funext hfe
  refine ⟨μ + b, v, ?_⟩
  rw [e, ← Measure.map_map (show Measurable (fun x : ℝ => b + x) from
    measurable_const.add measurable_id) (measurable_affSum s a), h, gaussianReal_map_const_add]

theorem gaussian_of_affNormal (e : Expr) (h : ExprAffNormal e) : ExprGaussian e :=
  affFn_gaussian h

theorem jointGaussian_of_affNormal (es : List Expr) (h : ∀ e ∈ es, ExprAffNormal e) :
    ExprJointGaussian es := by
  intro a
  exact affFn_gaussian
    (AffFn.sum (Finset.univ : Finset (Fin es.length))
      (fun c ω => a c * evalE (es.get c) ω)
      (fun c _ => AffFn.smul (a c) (h _ (List.get_mem es c))))

private lemma exists_ae_bound' {f : (Key → ℝ) → ℝ} (h : MemLp f ⊤ PE) :
    ∃ C : ℝ, ∀ᵐ ω ∂PE, |f ω| ≤ C := by
  have hM : eLpNormEssSup f PE ≠ ⊤ := by
    have := h.eLpNorm_ne_top
    rwa [eLpNorm_exponent_top h.aestronglyMeasurable] at this
  refine ⟨(eLpNormEssSup f PE).toReal, ?_⟩
  filter_upwards [ae_le_eLpNormEssSup (μ := PE) (f := f)] with x hx
  rwa [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_le_iff_le_toReal hM] at hx

theorem not_gaussian_of_bounded (e : Expr) (hb : ExprBounded e) (hnd : ExprNonDegenerate e) :
    ¬ ExprGaussian e := by
  rintro ⟨μ, v, h⟩
  by_cases hv : v = 0
  · subst hv
    rw [gaussianReal_zero_var] at h
    apply hnd μ
    have h1 : ∀ᵐ x ∂(PE.map (evalE e)), x = μ := by
      rw [h]; exact (ae_dirac_iff (measurableSet_singleton μ)).2 rfl
    exact (ae_map_iff (measurable_evalE e).aemeasurable (measurableSet_singleton μ)).1 h1
  · obtain ⟨C, hC⟩ := exists_ae_bound' hb
    have h0 : PE.map (evalE e) (Set.Ioi C) = 0 := by
      rw [Measure.map_apply (measurable_evalE e) measurableSet_Ioi]
      refine measure_eq_zero_iff_ae_notMem.2 ?_
      filter_upwards [hC] with ω hω
      simp only [Set.mem_preimage, Set.mem_Ioi, not_lt]
      exact (le_abs_self _).trans hω
    rw [h] at h0
    have := gaussianReal_absolutelyContinuous' μ hv h0
    simp [Real.volume_Ioi] at this

theorem not_jointGaussian_of_component (es : List Expr) (e : Expr) (he : e ∈ es)
    (hng : ¬ ExprGaussian e) : ¬ ExprJointGaussian es := by
  classical
  intro hj
  obtain ⟨i, hi⟩ := List.mem_iff_get.1 he
  subst hi
  obtain ⟨μ, v, h⟩ := hj (fun c => if c = i then 1 else 0)
  apply hng
  refine ⟨μ, v, ?_⟩
  rw [← h]
  congr 1
  funext ω
  simp

-- ---------------------------------------------------------------------------
-- Equal law by renaming draw IDs
-- ---------------------------------------------------------------------------

/-- `e1` and `e2` have the same law. -/
def ExprEqLaw (e1 e2 : Expr) : Prop := PE.map (evalE e1) = PE.map (evalE e2)

private lemma evalE_renameBy (π : Equiv.Perm String) (f : String → String)
    (hT : PE.map (fun (ω : Key → ℝ) (k : Key) => ω (π k.1, k.2)) = PE) :
    ∀ e : Expr, (∀ id d, (id, d) ∈ e.drawDecls → π id = f id) →
      ∀ ω, evalE (e.renameBy f) ω = evalE e (fun k => ω (π k.1, k.2)) := by
  have hmeas : Measurable (fun (ω : Key → ℝ) (k : Key) => ω (π k.1, k.2)) :=
    Measurable.of_eval fun k => measurable_pi_apply _
  intro e
  induction e with
  | draw id d =>
    intro h ω
    simp only [Expr.renameBy, evalE]
    rw [h id d (by simp [Expr.drawDecls])]
  | const c => intro _ ω; simp [Expr.renameBy, evalE]
  | add e1 e2 ih1 ih2 =>
    intro h ω
    simp only [Expr.renameBy, evalE]
    rw [ih1 (fun id d hm => h id d (by simp [Expr.drawDecls, hm])) ω,
      ih2 (fun id d hm => h id d (by simp [Expr.drawDecls, hm])) ω]
  | scale c e ih =>
    intro h ω
    simp only [Expr.renameBy, evalE]
    rw [ih (fun id d hm => h id d (by simp [Expr.drawDecls, hm])) ω]
  | mul e1 e2 ih1 ih2 =>
    intro h ω
    simp only [Expr.renameBy, evalE]
    rw [ih1 (fun id d hm => h id d (by simp [Expr.drawDecls, hm])) ω,
      ih2 (fun id d hm => h id d (by simp [Expr.drawDecls, hm])) ω]
  | logistic e ih =>
    intro h ω
    simp only [Expr.renameBy, evalE]
    rw [ih (fun id d hm => h id d (by simp [Expr.drawDecls, hm])) ω]
  | clip e a b ih =>
    intro h ω
    simp only [Expr.renameBy, evalE]
    rw [ih (fun id d hm => h id d (by simp [Expr.drawDecls, hm])) ω]
  | tanh e ih =>
    intro h ω
    simp only [Expr.renameBy, evalE]
    rw [ih (fun id d hm => h id d (by simp [Expr.drawDecls, hm])) ω]
  | exp e ih =>
    intro h ω
    simp only [Expr.renameBy, evalE]
    rw [ih (fun id d hm => h id d (by simp [Expr.drawDecls, hm])) ω]
  | sqrtScale c e ih =>
    intro h ω
    simp only [Expr.renameBy, evalE]
    rw [ih (fun id d hm => h id d (by simp [Expr.drawDecls, hm])) ω]
  | abs e ih =>
    intro h ω
    simp only [Expr.renameBy, evalE]
    rw [ih (fun id d hm => h id d (by simp [Expr.drawDecls, hm])) ω]
  | ncdf e ih =>
    intro h ω
    simp only [Expr.renameBy, evalE]
    rw [ih (fun id d hm => h id d (by simp [Expr.drawDecls, hm])) ω]
  | sin e ih =>
    intro h ω
    simp only [Expr.renameBy, evalE]
    rw [ih (fun id d hm => h id d (by simp [Expr.drawDecls, hm])) ω]
  | ind e c ih =>
    intro h ω
    simp only [Expr.renameBy, evalE]
    rw [ih (fun id d hm => h id d (by simp [Expr.drawDecls, hm])) ω]
  | center e ih =>
    intro h ω
    have ih' := ih (fun id d hm => h id d (by simp [Expr.drawDecls, hm]))
    simp only [Expr.renameBy, evalE]
    rw [ih' ω]
    congr 1
    simp_rw [ih']
    have := integral_map (μ := PE) (φ := fun (ω : Key → ℝ) (k : Key) => ω (π k.1, k.2))
      hmeas.aemeasurable (f := evalE e) (measurable_evalE e).aestronglyMeasurable
    rw [hT] at this
    exact this.symm

theorem eqLaw_rename (f : String → String) (e : Expr)
    (hinj : ∀ x ∈ e.drawIds, ∀ y ∈ e.drawIds, f x = f y → x = y) :
    ExprEqLaw e (e.renameBy f) := by
  classical
  obtain ⟨π, hπ⟩ := Equiv.Perm.exists_extending_pair
    (α := {x // x ∈ e.drawIds.toFinset}) (β := String) (fun x => x.1) (fun x => f x.1)
    Subtype.val_injective
    (fun x y hxy => Subtype.ext
      (hinj x.1 (List.mem_toFinset.1 x.2) y.1 (List.mem_toFinset.1 y.2) hxy))
  have hdecl : ∀ id d, (id, d) ∈ e.drawDecls → π id = f id := by
    intro id d hm
    exact hπ ⟨id, List.mem_toFinset.2 (by
      rw [drawIds_eq_map]; exact List.mem_map.2 ⟨(id, d), hm, rfl⟩)⟩
  have hinjK : Function.Injective (fun k : Key => (π k.1, k.2)) := fun a b h => by
    have h' := Prod.mk.inj h
    exact Prod.ext (π.injective h'.1) h'.2
  have hT : PE.map (fun (ω : Key → ℝ) (k : Key) => ω (π k.1, k.2)) = PE :=
    Measure.map_infinitePi_infinitePi_of_inj (P := fun k : Key => pLaw k.2) hinjK
  have hmeas : Measurable (fun (ω : Key → ℝ) (k : Key) => ω (π k.1, k.2)) :=
    Measurable.of_eval fun k => measurable_pi_apply _
  have hev : evalE (e.renameBy f) =
      evalE e ∘ (fun (ω : Key → ℝ) (k : Key) => ω (π k.1, k.2)) :=
    funext (evalE_renameBy π f hT e hdecl)
  unfold ExprEqLaw
  rw [hev, ← Measure.map_map (measurable_evalE e) hmeas, hT]

-- ---------------------------------------------------------------------------
-- Means and variances
-- ---------------------------------------------------------------------------

theorem not_eqLaw_of_hasMean (e1 e2 : Expr) (a b : ℚ) (h1 : ExprHasMean e1 a)
    (h2 : ExprHasMean e2 b) (hne : a ≠ b) : ¬ ExprEqLaw e1 e2 := by
  intro heq
  have key : ∀ e : Expr, ∫ x, x ∂(PE.map (evalE e)) = ∫ ω, evalE e ω ∂PE := fun e =>
    integral_map (measurable_evalE e).aemeasurable aestronglyMeasurable_id
  have := h1.2
  rw [← key, heq, key, h2.2] at this
  exact hne (by exact_mod_cast this.symm)

/-- `e ∈ L²` with variance exactly `v`. -/
def ExprVar (e : Expr) (v : ℚ) : Prop := MemLp (evalE e) 2 PE ∧ variance (evalE e) PE = v

/-- `e1, e2 ∈ L²` with equal variance. -/
def ExprEqScale (e1 e2 : Expr) : Prop :=
  MemLp (evalE e1) 2 PE ∧ MemLp (evalE e2) 2 PE ∧ variance (evalE e1) PE = variance (evalE e2) PE

private lemma variance_eq_map (e : Expr) :
    variance (evalE e) PE = variance id (PE.map (evalE e)) := by
  have := variance_map (X := (id : ℝ → ℝ)) (Y := evalE e) (μ := PE) aemeasurable_id
    (measurable_evalE e).aemeasurable
  simpa using this.symm

theorem not_eqLaw_of_var (e1 e2 : Expr) (a b : ℚ) (h1 : ExprVar e1 a) (h2 : ExprVar e2 b)
    (hne : a ≠ b) : ¬ ExprEqLaw e1 e2 := by
  intro heq
  have := h1.2
  rw [variance_eq_map, heq, ← variance_eq_map, h2.2] at this
  exact hne (by exact_mod_cast this.symm)

theorem var_draw_normal (id : String) (mu sigma : ℚ) (hs : sigma > 0) :
    ExprVar (.draw id (.normal mu sigma)) (sigma * sigma) := by
  have hlaw := coord_law (id, Dist.normal mu sigma) mu sigma hs rfl
  have e : evalE (.draw id (.normal mu sigma)) = fun ω => ω (id, Dist.normal mu sigma) := by
    funext ω; simp [evalE]
  unfold ExprVar
  rw [e]
  refine ⟨?_, ?_⟩
  · have h1 : MemLp (_root_.id : ℝ → ℝ) 2 (PE.map (fun ω => ω (id, Dist.normal mu sigma))) := by
      rw [hlaw]; exact memLp_id_gaussianReal' 2 (by simp)
    exact (memLp_map_measure_iff aestronglyMeasurable_id
      (measurable_pi_apply (id, Dist.normal mu sigma)).aemeasurable).1 h1
  · have := variance_map (X := (_root_.id : ℝ → ℝ)) (Y := fun ω : Key → ℝ => ω (id, Dist.normal mu sigma))
      (μ := PE) aemeasurable_id (measurable_pi_apply (id, Dist.normal mu sigma)).aemeasurable
    rw [hlaw, variance_id_gaussianReal] at this
    have h2 : variance (fun ω : Key → ℝ => ω (id, Dist.normal mu sigma)) PE =
        variance (_root_.id ∘ fun ω : Key → ℝ => ω (id, Dist.normal mu sigma)) PE := rfl
    rw [h2, ← this]
    simp [ratVar, sq]
    rfl

theorem var_const (c : ℚ) : ExprVar (.const c) 0 := by
  have e : evalE (.const c) = fun _ => (c : ℝ) := by funext ω; simp [evalE]
  unfold ExprVar
  rw [e]
  refine ⟨memLp_const _, ?_⟩
  have := variance_const_add (μ := PE) (X := (0 : (Key → ℝ) → ℝ)) aestronglyMeasurable_zero c
  simpa [variance_zero] using this

theorem var_scale (c : ℚ) (e : Expr) (v : ℚ) (h : ExprVar e v) : ExprVar (.scale c e) (c * c * v) := by
  have ev : evalE (.scale c e) = fun ω => (c : ℝ) * evalE e ω := by funext ω; simp [evalE]
  unfold ExprVar
  rw [ev]
  refine ⟨h.1.const_mul _, ?_⟩
  rw [variance_const_mul, h.2]
  push_cast; ring

theorem var_sqrtScale (c : ℚ) (e : Expr) (v : ℚ) (hc : c ≥ 0) (h : ExprVar e v) :
    ExprVar (.sqrtScale c e) (c * v) := by
  have ev : evalE (.sqrtScale c e) = fun ω => Real.sqrt c * evalE e ω := by
    funext ω; simp [evalE]
  unfold ExprVar
  rw [ev]
  refine ⟨h.1.const_mul _, ?_⟩
  rw [variance_const_mul, h.2, Real.sq_sqrt (by exact_mod_cast hc)]
  push_cast; ring

theorem var_add_indep (e1 e2 : Expr) (a b : ℚ) (hi : ExprIndep e1 e2) (h1 : ExprVar e1 a)
    (h2 : ExprVar e2 b) : ExprVar (.add e1 e2) (a + b) := by
  have ev : evalE (.add e1 e2) = evalE e1 + evalE e2 := by funext ω; simp [evalE]
  unfold ExprVar
  rw [ev]
  refine ⟨h1.1.add h2.1, ?_⟩
  rw [IndepFun.variance_add h1.1 h2.1 hi, h1.2, h2.2]
  push_cast; ring

theorem eqScale_of_var (e1 e2 : Expr) (v : ℚ) (h1 : ExprVar e1 v) (h2 : ExprVar e2 v) :
    ExprEqScale e1 e2 := ⟨h1.1, h2.1, h1.2.trans h2.2.symm⟩

theorem not_eqScale_of_var (e1 e2 : Expr) (a b : ℚ) (h1 : ExprVar e1 a) (h2 : ExprVar e2 b)
    (hne : a ≠ b) : ¬ ExprEqScale e1 e2 := by
  intro h
  have := h1.2.symm.trans (h.2.2.trans h2.2)
  exact hne (by exact_mod_cast this)

-- ---------------------------------------------------------------------------
-- Rows: row `i` reads the coordinates `(i, 1, k)` of `PD`
-- ---------------------------------------------------------------------------

/-- Draw environment of row `i`. -/
def rowEnv (i : ℕ) (ω : Ω) : Key → ℝ := fun k => ω (i, 1, k)

lemma measurable_rowEnv (i : ℕ) : Measurable (rowEnv i) :=
  Measurable.of_eval fun k => measurable_pi_apply _

lemma map_rowEnv (i : ℕ) : PD.map (rowEnv i) = PE := by
  have hinj : Function.Injective (fun k : Key => ((i, 1, k) : ℕ × ℕ × Key)) := fun a b h => by
    simpa using h
  exact Measure.map_infinitePi_infinitePi_of_inj
    (P := fun j : ℕ × ℕ × Key => pLaw j.2.2.2) hinj

/-- Row observables `F i (rowEnv i ω)` of distinct rows are independent. -/
lemma iIndepFun_rows {N : ℕ} {β : Type*} [MeasurableSpace β] (F : Fin N → (Key → ℝ) → β)
    (hF : ∀ i, Measurable (F i)) :
    iIndepFun (fun (i : Fin N) (ω : Ω) => F i (rowEnv (i : ℕ) ω)) PD := by
  have hI := iIndepFun_blocks.precomp (g := fun i : Fin N => (i : ℕ)) Fin.val_injective
  exact hI.comp (fun (i : Fin N) (b : ℕ × Key → ℝ) => F i (fun k => b (1, k)))
    (fun i => (hF i).comp (Measurable.of_eval fun k => measurable_pi_apply _))

/-- Independent rows with a common marginal are exchangeable. -/
lemma exchangeable_of_rows {N : ℕ} {β : Type*} [MeasurableSpace β] (F : Fin N → (Key → ℝ) → β)
    (hF : ∀ i, Measurable (F i)) (μ : Measure β) (hμ : ∀ i, PE.map (F i) = μ)
    (σ : Equiv.Perm (Fin N)) :
    PD.map (fun ω (i : Fin N) => F (σ i) (rowEnv ((σ i : Fin N) : ℕ) ω)) =
      PD.map (fun ω (i : Fin N) => F i (rowEnv (i : ℕ) ω)) := by
  have hX := iIndepFun_rows F hF
  have hXm : ∀ i : Fin N, Measurable (fun ω : Ω => F i (rowEnv (i : ℕ) ω)) :=
    fun i => (hF i).comp (measurable_rowEnv _)
  have hmarg : ∀ i : Fin N, PD.map (fun ω : Ω => F i (rowEnv (i : ℕ) ω)) = μ := by
    intro i
    rw [← hμ i]
    show PD.map (F i ∘ rowEnv (i : ℕ)) = _
    rw [← Measure.map_map (hF i) (measurable_rowEnv _), map_rowEnv]
  have hXσ := hX.precomp (g := σ) σ.injective
  have e1 := (iIndepFun_iff_map_fun_eq_pi_map (fun i => (hXm i).aemeasurable)).1 hX
  have e2 := (iIndepFun_iff_map_fun_eq_pi_map (fun i => (hXm (σ i)).aemeasurable)).1 hXσ
  refine e2.trans (Eq.trans ?_ e1.symm)
  congr 1
  funext i
  rw [hmarg, hmarg]

/-- Observables of row `i` of an `iidVec` DGP. -/
noncomputable def vecF (es : List Expr) (env : Key → ℝ) : Fin es.length → ℝ :=
  fun c => evalE (es.get c) env

lemma measurable_vecF (es : List Expr) : Measurable (vecF es) :=
  Measurable.of_eval fun c => measurable_evalE _

/-- Observable of row `i` of a two-sample DGP: arm 1 for `i < n1`, arm 2 otherwise. -/
noncomputable def twoF (n1 : ℕ) (e1 e2 : Expr) (i : ℕ) (env : Key → ℝ) : ℝ :=
  if i < n1 then evalE e1 env else evalE e2 env

lemma measurable_twoF (n1 : ℕ) (e1 e2 : Expr) (i : ℕ) : Measurable (twoF n1 e1 e2 i) := by
  unfold twoF
  split_ifs
  · exact measurable_evalE _
  · exact measurable_evalE _

/-- Vector row `i` of `iidVec es`. -/
noncomputable def vecRow (es : List Expr) (i : ℕ) (ω : Ω) : Fin es.length → ℝ :=
  vecF es (rowEnv i ω)

/-- Row `i` of `twoSample n1 n2 e1 e2`. -/
noncomputable def twoRow (n1 : ℕ) (e1 e2 : Expr) (i : ℕ) (ω : Ω) : ℝ :=
  twoF n1 e1 e2 i (rowEnv i ω)

/-- DGPs whose observation is a vector row: `iidVec n es` has rows `es`; `linearVec n xs b0 b u`
    has rows `(x_1, …, x_K, y)`. -/
def _root_.DGPType.DGP.vecRows : DGP → Option (ℕ × List Expr)
  | .iidVec n es => some (n, es)
  | .linearVec n xs b0 b u => some (n, xs ++ [linVecY b0 b xs u])
  | _ => none

/-- The joint law of the vector rows is invariant under every permutation of the rows. -/
def DgpVecRowExch (q : DGP) : Prop :=
  ∃ n es, q.vecRows = some (n, es) ∧ ∀ σ : Equiv.Perm (Fin n),
    PD.map (fun ω (i : Fin n) => vecRow es (σ i : ℕ) ω) = PD.map (fun ω (i : Fin n) => vecRow es i ω)

/-- At least `minG` vector rows, mutually independent. -/
def DgpVecClusterIndep (q : DGP) (minG : ℕ) : Prop :=
  ∃ n es, q.vecRows = some (n, es) ∧ minG ≤ n ∧
    iIndepFun (fun (i : Fin n) (ω : Ω) => vecRow es i ω) PD

/-- The joint law of the `n1 + n2` two-sample observations is invariant under every permutation. -/
def DgpTwoRowExch (q : DGP) : Prop :=
  ∃ n1 n2 e1 e2, q = .twoSample n1 n2 e1 e2 ∧ ∀ σ : Equiv.Perm (Fin (n1 + n2)),
    PD.map (fun ω (i : Fin (n1 + n2)) => twoRow n1 e1 e2 (σ i : ℕ) ω) =
      PD.map (fun ω (i : Fin (n1 + n2)) => twoRow n1 e1 e2 i ω)

/-- At least `minG` two-sample observations, mutually independent. -/
def DgpTwoClusterIndep (q : DGP) (minG : ℕ) : Prop :=
  ∃ n1 n2 e1 e2, q = .twoSample n1 n2 e1 e2 ∧ minG ≤ n1 + n2 ∧
    iIndepFun (fun (i : Fin (n1 + n2)) (ω : Ω) => twoRow n1 e1 e2 i ω) PD

/-- Row exchangeability: single-expression designs, vector rows or two-sample rows. -/
def DgpRowExchangeableX (q : DGP) : Prop :=
  DgpRowExchangeable q ∨ DgpVecRowExch q ∨ DgpTwoRowExch q

/-- Cluster independence: single-expression designs, vector rows or two-sample rows. -/
def DgpClusterIndepX (q : DGP) (minG : ℕ) : Prop :=
  DgpClusterIndep q minG ∨ DgpVecClusterIndep q minG ∨ DgpTwoClusterIndep q minG

theorem iidVec_exchangeable (n : ℕ) (es : List Expr) (_ : n ≥ 1) (_ : es.all Expr.wellFormed = true) :
    DgpRowExchangeableX (.iidVec n es) :=
  Or.inr (Or.inl ⟨n, es, rfl, fun σ =>
    exchangeable_of_rows (N := n) (fun _ => vecF es) (fun _ => measurable_vecF es)
      (PE.map (vecF es)) (fun _ => rfl) σ⟩)

theorem iidVec_clusterIndep (n minG : ℕ) (es : List Expr) (hn : n ≥ minG)
    (_ : es.all Expr.wellFormed = true) : DgpClusterIndepX (.iidVec n es) minG :=
  Or.inr (Or.inl ⟨n, es, rfl, hn,
    iIndepFun_rows (N := n) (fun _ => vecF es) (fun _ => measurable_vecF es)⟩)

theorem twoSample_exchangeable_of_eqLaw (n1 n2 : ℕ) (e1 e2 : Expr) (_ : n1 ≥ 1) (_ : n2 ≥ 1)
    (_ : e1.wellFormed = true) (_ : e2.wellFormed = true) (h : ExprEqLaw e1 e2) :
    DgpRowExchangeableX (.twoSample n1 n2 e1 e2) :=
  Or.inr (Or.inr ⟨n1, n2, e1, e2, rfl, fun σ =>
    exchangeable_of_rows (N := n1 + n2) (fun i => twoF n1 e1 e2 (i : ℕ))
      (fun i => measurable_twoF n1 e1 e2 i) (PE.map (evalE e1))
      (fun i => by
        unfold twoF
        split_ifs
        · rfl
        · exact h.symm) σ⟩)

theorem twoSample_clusterIndep_general (n1 n2 minG : ℕ) (e1 e2 : Expr) (_ : n1 ≥ 1) (_ : n2 ≥ 1)
    (hs : n1 + n2 ≥ minG) (_ : e1.wellFormed = true) (_ : e2.wellFormed = true) :
    DgpClusterIndepX (.twoSample n1 n2 e1 e2) minG :=
  Or.inr (Or.inr ⟨n1, n2, e1, e2, rfl, hs,
    iIndepFun_rows (N := n1 + n2) (fun i => twoF n1 e1 e2 (i : ℕ))
      (fun i => measurable_twoF n1 e1 e2 i)⟩)

/-- Exchangeable two-sample rows have one law: swap the first row of each arm. -/
theorem eqLaw_of_twoSample_exchangeable (n1 n2 : ℕ) (e1 e2 : Expr) (h1 : n1 ≥ 1) (h2 : n2 ≥ 1)
    (h : DgpRowExchangeableX (.twoSample n1 n2 e1 e2)) : ExprEqLaw e1 e2 := by
  rcases h with ⟨D, hD, _⟩ | ⟨_, _, hq, _⟩ | ⟨_, _, _, _, hq, hex⟩
  · by_cases he : e1 = e2
    · subst he; rfl
    · simp [DGP.design, he] at hD
  · simp [DGP.vecRows] at hq
  · cases hq
    let i : Fin (n1 + n2) := ⟨0, by omega⟩
    let k : Fin (n1 + n2) := ⟨n1, by omega⟩
    have hm (r : Fin (n1 + n2)) : Measurable (fun ω : Ω => twoRow n1 e1 e2 r ω) :=
      (measurable_twoF n1 e1 e2 r).comp (measurable_rowEnv _)
    have hrow (r : ℕ) : PD.map (fun ω : Ω => twoRow n1 e1 e2 r ω) = PE.map (twoF n1 e1 e2 r) := by
      show PD.map (twoF n1 e1 e2 r ∘ rowEnv r) = _
      rw [← Measure.map_map (measurable_twoF n1 e1 e2 r) (measurable_rowEnv _), map_rowEnv]
    have key := congrArg (Measure.map (fun f : Fin (n1 + n2) → ℝ => f i)) (hex (Equiv.swap i k))
    rw [Measure.map_map (measurable_pi_apply i) (Measurable.of_eval fun r => hm _),
      Measure.map_map (measurable_pi_apply i) (Measurable.of_eval fun r => hm r)] at key
    have key' : PD.map (fun ω : Ω => twoRow n1 e1 e2 n1 ω) =
        PD.map (fun ω : Ω => twoRow n1 e1 e2 0 ω) := by
      simpa [Function.comp_def, i, k] using key
    rw [hrow, hrow] at key'
    have a1 : twoF n1 e1 e2 0 = evalE e1 := by
      funext env; simp [twoF, show 0 < n1 from h1]
    have a2 : twoF n1 e1 e2 n1 = evalE e2 := by
      funext env; simp [twoF]
    rw [a1, a2] at key'
    exact key'.symm

/-- A design with fewer than `minG` clusters is not cluster independent at level `minG`. -/
theorem not_clusterIndep_of_few (q : DGP) (minG : ℕ) (h : q.tooFewClusters minG = true) :
    ¬ DgpClusterIndepX q minG := by
  rintro (⟨D, hD, hn, _⟩ | ⟨n, es, hq, hn, _⟩ | ⟨_, _, _, _, rfl, hn, _⟩)
  · cases q <;> simp [DGP.tooFewClusters, DGP.clusterCount, DGP.design] at h hD <;>
      first
      | (obtain ⟨_, rfl⟩ := hD; simp at hn; omega)
      | (subst hD; simp at hn; omega)
  · cases q <;> simp [DGP.tooFewClusters, DGP.clusterCount, DGP.vecRows] at h hq <;> omega
  · simp [DGP.tooFewClusters, DGP.clusterCount] at h
    omega

end DGPType.Model
