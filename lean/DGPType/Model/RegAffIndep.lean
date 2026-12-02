import DGPType.Model.DGPLaws
import DGPType.Model.T1VecLaws

/-!
# DGPType.Model.RegAffIndep

Affine independence of regressors (`ExprsAffIndep`, the `t2ai` interface) and non-degeneracy of
strictly increasing maps (`exp`, `logistic`, `tanh`, `ncdf`).

`affIndep_of_check`: when `affIndepCheck xs = true`, the components of `xs` split into groups with
pairwise draw-disjoint members across groups; each group is either one non-degenerate expression,
or consists of affine combinations of independent non-degenerate draws whose coefficient rows are
linearly independent (exact `Rat` elimination, `rowsIndepAux`).  Proof outline: independent
summands adding up to an a.s. constant are a.s. constant (`sum_const_of_indep`), which gives a
block-by-block argument (`blocks_affG`), applied to the groups and, inside an affine group, to the
single draws.
-/

open MeasureTheory ProbabilityTheory

namespace DGPType.Model

-- ---------------------------------------------------------------------------
-- Non-degeneracy of strictly increasing maps
-- ---------------------------------------------------------------------------

lemma nonDegen_of_injective (f : ℝ → ℝ) (hf : Function.Injective f) (e : Expr)
    (h : ExprNonDegenerate e) : ∀ c : ℝ, ¬ ∀ᵐ ω ∂PE, f (evalE e ω) = c := by
  intro c hc
  obtain ⟨ω0, hω0⟩ := hc.exists
  exact h (evalE e ω0) (by filter_upwards [hc] with ω hω; exact hf (hω.trans hω0.symm))

theorem nonDegen_exp (e : Expr) (h : ExprNonDegenerate e) : ExprNonDegenerate (.exp e) :=
  nonDegen_of_injective Real.exp Real.exp_injective e h

theorem nonDegen_logistic (e : Expr) (h : ExprNonDegenerate e) :
    ExprNonDegenerate (.logistic e) :=
  nonDegen_of_injective Real.sigmoid Real.sigmoid_injective e h

theorem nonDegen_tanh (e : Expr) (h : ExprNonDegenerate e) : ExprNonDegenerate (.tanh e) :=
  nonDegen_of_injective Real.tanh Real.tanh_injective e h

lemma ncdf_injective : Function.Injective (fun x : ℝ => (gaussianReal 0 1 (Set.Iic x)).toReal) := by
  have hmono : StrictMono (fun x : ℝ => (gaussianReal 0 1 (Set.Iic x)).toReal) := by
    intro a b hab
    have hac : (volume : Measure ℝ) ≪ gaussianReal 0 1 :=
      gaussianReal_absolutelyContinuous' 0 one_ne_zero
    have hpos : gaussianReal 0 1 (Set.Ioc a b) ≠ 0 := by
      intro h
      have := hac h
      rw [Real.volume_Ioc, ENNReal.ofReal_eq_zero] at this
      linarith
    have hsplit : gaussianReal 0 1 (Set.Iic b) =
        gaussianReal 0 1 (Set.Iic a) + gaussianReal 0 1 (Set.Ioc a b) := by
      rw [← measure_union (Set.Iic_disjoint_Ioc le_rfl) measurableSet_Ioc,
        Set.Iic_union_Ioc_eq_Iic hab.le]
    exact (ENNReal.toReal_lt_toReal (measure_ne_top _ _) (measure_ne_top _ _)).2
      (by rw [hsplit]; exact ENNReal.lt_add_right (measure_ne_top _ _) hpos)
  exact hmono.injective

theorem nonDegen_ncdf (e : Expr) (h : ExprNonDegenerate e) : ExprNonDegenerate (.ncdf e) :=
  nonDegen_of_injective _ ncdf_injective e h

/-- Soundness of the checker's `ndCore` non-degeneracy test. -/
theorem ndCore_model (e : Expr) : e.ndCore = true → ExprNonDegenerate e := by
  induction e with
  | draw id d =>
    intro h
    exact draw_nonDegenerate id d (Dist.wellFormed_of_nonDegenerate h) (d.lawNonDegenerate h)
  | scale c e ih =>
    intro h
    simp only [Expr.ndCore, Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at h
    exact nonDegen_scale c e h.1 (ih h.2)
  | sqrtScale c e ih =>
    intro h
    simp only [Expr.ndCore, Bool.and_eq_true, decide_eq_true_eq] at h
    exact nonDegen_sqrtScale c e h.1 (ih h.2)
  | add e1 e2 ih1 ih2 =>
    intro h
    simp only [Expr.ndCore, Bool.and_eq_true, Bool.or_eq_true] at h
    obtain ⟨hd, h1 | h2⟩ := h
    · exact nonDegen_add_left e1 e2 (indep_of_disjoint e1 e2 hd) (ih1 h1)
    · exact nonDegen_add_right e1 e2 (indep_of_disjoint e1 e2 hd) (ih2 h2)
  | const _ => intro h; simp [Expr.ndCore] at h
  | mul _ _ _ _ => intro h; simp [Expr.ndCore] at h
  | logistic e ih => intro h; exact nonDegen_logistic e (ih h)
  | clip _ _ _ _ => intro h; simp [Expr.ndCore] at h
  | tanh e ih => intro h; exact nonDegen_tanh e (ih h)
  | exp e ih => intro h; exact nonDegen_exp e (ih h)
  | abs _ _ => intro h; simp [Expr.ndCore] at h
  | ncdf e ih => intro h; exact nonDegen_ncdf e (ih h)
  | sin _ _ => intro h; simp [Expr.ndCore] at h
  | ind e c _ =>
    intro h
    cases e with
    | draw id d =>
      refine nonDegen_ind _ c ?_
      cases d with
      | normal mu sigma =>
        simp only [Expr.ndCore, Dist.hasFullSupport, decide_eq_true_eq] at h
        exact draw_fullSupport id _ (by simpa [Dist.wellFormed] using h)
          (lawFullSupport_normal mu sigma h)
      | studentT nu =>
        simp only [Expr.ndCore, Dist.hasFullSupport, decide_eq_true_eq] at h
        exact draw_fullSupport id _ (by simpa [Dist.wellFormed] using h)
          (lawFullSupport_studentT h)
      | _ => simp [Expr.ndCore, Dist.hasFullSupport] at h
    | _ => simp [Expr.ndCore] at h
  | center e ih => intro h; exact nonDegen_center e (ih h)

-- ---------------------------------------------------------------------------
-- The `ExprsAffIndep` predicate (interface `t2ai`)
-- ---------------------------------------------------------------------------

/-- `1, x_1, …, x_K` are affinely independent: `d₀ + Σ d_k x_k = 0` a.s. forces `d₀ = 0` and
`d = 0`. -/
def ExprsAffIndep (xs : List Expr) : Prop :=
  ∀ (d0 : ℝ) (d : Fin xs.length → ℝ),
    (∀ᵐ ω ∂PE, d0 + ∑ k, d k * evalE (xs.get k) ω = 0) → d0 = 0 ∧ d = 0

-- ---------------------------------------------------------------------------
-- Rows: exact elimination is sound
-- ---------------------------------------------------------------------------

/-- Rows (padded by zeros) are linearly independent over `ℝ`. -/
def RowsIndepProp (rows : List (List ℚ)) : Prop :=
  ∀ d : ℕ → ℝ, (∀ p : ℕ, ∑ t ∈ Finset.range rows.length,
      d t * (((rows.getD t []).getD p 0 : ℚ) : ℝ) = 0) →
    ∀ t < rows.length, d t = 0

lemma vecSub_getD (s r : List ℚ) (c : ℚ) (p : ℕ) :
    (vecSub s r c).getD p 0 = s.getD p 0 - c * r.getD p 0 := by
  unfold vecSub
  by_cases hp : p < max s.length r.length
  · simp [List.getD_eq_getElem?_getD, hp]
  · have h1 : s.length ≤ p := by omega
    have h2 : r.length ≤ p := by omega
    simp [List.getD_eq_getElem?_getD, hp, List.getElem?_eq_none h1, List.getElem?_eq_none h2]

lemma firstNZ_spec {r : List ℚ} {c : ℕ} (h : firstNZ r = some c) : r.getD c 0 ≠ 0 := by
  unfold firstNZ at h
  have := List.find?_some h
  simpa using this

theorem rowsIndepAux_sound : ∀ (f : ℕ) (rows : List (List ℚ)),
    rowsIndepAux f rows = true → RowsIndepProp rows := by
  intro f
  induction f with
  | zero =>
    intro rows h
    simp only [rowsIndepAux, List.isEmpty_iff] at h
    subst h
    intro d _ t ht
    simp at ht
  | succ f ih =>
    intro rows h
    cases rows with
    | nil => intro d _ t ht; simp at ht
    | cons r rs =>
      simp only [rowsIndepAux] at h
      cases hc : firstNZ r with
      | none => simp [hc] at h
      | some c =>
        simp only [hc] at h
        have hIH := ih _ h
        have ha : r.getD c 0 ≠ 0 := firstNZ_spec hc
        have haR : ((r.getD c 0 : ℚ) : ℝ) ≠ 0 := by exact_mod_cast ha
        intro d hd t ht
        -- the shifted rows
        have hlen : (rs.map fun s => vecSub s r (s.getD c 0 / r.getD c 0)).length = rs.length := by
          simp
        have hget : ∀ j, j < rs.length →
            ((rs.map fun s => vecSub s r (s.getD c 0 / r.getD c 0)).getD j []) =
              vecSub (rs.getD j []) r ((rs.getD j []).getD c 0 / r.getD c 0) := by
          intro j hj
          simp [List.getD_eq_getElem?_getD, hj]
        -- equations of the original system, split off row 0
        have hd' : ∀ p : ℕ, d 0 * ((r.getD p 0 : ℚ) : ℝ) +
            ∑ j ∈ Finset.range rs.length, d (j + 1) * (((rs.getD j []).getD p 0 : ℚ) : ℝ) = 0 := by
          intro p
          have := hd p
          rw [List.length_cons, Finset.sum_range_succ'] at this
          simpa [add_comm] using this
        set κ : ℝ := d 0 + ∑ j ∈ Finset.range rs.length,
          d (j + 1) * (((rs.getD j []).getD c 0 / r.getD c 0 : ℚ) : ℝ) with hκ
        have hnew : ∀ p : ℕ, ∑ j ∈ Finset.range rs.length, d (j + 1) *
            ((((rs.map fun s => vecSub s r (s.getD c 0 / r.getD c 0)).getD j []).getD p 0 : ℚ) : ℝ)
            = -κ * ((r.getD p 0 : ℚ) : ℝ) := by
          intro p
          have e1 : ∀ j ∈ Finset.range rs.length, d (j + 1) *
              ((((rs.map fun s => vecSub s r (s.getD c 0 / r.getD c 0)).getD j []).getD p 0 : ℚ) : ℝ)
              = d (j + 1) * (((rs.getD j []).getD p 0 : ℚ) : ℝ) -
                (d (j + 1) * (((rs.getD j []).getD c 0 / r.getD c 0 : ℚ) : ℝ)) *
                  ((r.getD p 0 : ℚ) : ℝ) := by
            intro j hj
            rw [Finset.mem_range] at hj
            rw [hget j hj, vecSub_getD]
            push_cast
            ring
          rw [Finset.sum_congr rfl e1, Finset.sum_sub_distrib, ← Finset.sum_mul]
          have := hd' p
          rw [hκ]
          linarith
        -- κ = 0, read off at the pivot column
        have hκ0 : κ = 0 := by
          have hc' := hnew c
          have hz : ∑ j ∈ Finset.range rs.length, d (j + 1) *
              ((((rs.map fun s => vecSub s r (s.getD c 0 / r.getD c 0)).getD j []).getD c 0 : ℚ) : ℝ)
              = 0 := by
            refine Finset.sum_eq_zero fun j hj => ?_
            rw [Finset.mem_range] at hj
            rw [hget j hj, vecSub_getD]
            have : (rs.getD j []).getD c 0 / r.getD c 0 * r.getD c 0 = (rs.getD j []).getD c 0 :=
              div_mul_cancel₀ _ ha
            rw [this]
            simp
          rw [hz] at hc'
          have : -κ * ((r.getD c 0 : ℚ) : ℝ) = 0 := hc'.symm
          rcases mul_eq_zero.1 this with h0 | h0
          · linarith
          · exact absurd h0 haR
        have hrest : ∀ j < rs.length, d (j + 1) = 0 := by
          have := hIH (fun j => d (j + 1)) (fun p => by
            rw [hlen]
            have := hnew p
            rw [hκ0] at this
            simpa using this)
          intro j hj
          exact this j (by rw [hlen]; exact hj)
        have hd0 : d 0 = 0 := by
          have := hd' c
          have hs : ∑ j ∈ Finset.range rs.length, d (j + 1) *
              (((rs.getD j []).getD c 0 : ℚ) : ℝ) = 0 :=
            Finset.sum_eq_zero fun j hj => by
              rw [hrest j (Finset.mem_range.1 hj)]; simp
          rw [hs, add_zero] at this
          rcases mul_eq_zero.1 this with h0 | h0
          · exact h0
          · exact absurd h0 haR
        rcases Nat.eq_zero_or_pos t with rfl | htpos
        · exact hd0
        · obtain ⟨j, rfl⟩ : ∃ j, t = j + 1 := ⟨t - 1, by omega⟩
          exact hrest j (by simpa using ht)

-- ---------------------------------------------------------------------------
-- Independent blocks
-- ---------------------------------------------------------------------------

/-- Independent summands adding to an a.s. constant: the first one is a.s. constant. -/
lemma sum_const_of_indep {A B : (Key → ℝ) → ℝ} (hA : Measurable A) (hI : IndepFun A B PE)
    {c : ℝ} (h : ∀ᵐ ω ∂PE, A ω + B ω = c) : ∃ a, ∀ᵐ ω ∂PE, A ω = a := by
  have hI' : IndepFun A (fun ω => c - B ω) PE :=
    hI.comp (φ := id) (ψ := fun x : ℝ => c - x) measurable_id (measurable_const.sub measurable_id)
  have hAA : IndepFun A A PE := by
    refine hI'.congr (Filter.EventuallyEq.refl _ _) ?_
    filter_upwards [h] with ω hω
    linarith
  exact ae_eq_const_of_indepFun_self hA hAA

/-- `G` is affinely independent for the functions `f`: `c + Σ_{i ∈ G} d_i f_i = 0` a.s. forces
`d_i = 0` on `G`. -/
def AffG {ι : Type*} (f : ι → (Key → ℝ) → ℝ) (G : Finset ι) : Prop :=
  ∀ (d : ι → ℝ) (c : ℝ), (∀ᵐ ω ∂PE, c + ∑ i ∈ G, d i * f i ω = 0) → ∀ i ∈ G, d i = 0

lemma blocks_affG {ι κ : Type*} [DecidableEq ι] [DecidableEq κ] (f : ι → (Key → ℝ) → ℝ)
    (S : ι → Finset Key) (hm : ∀ i, Measurable (f i))
    (hS : ∀ i ω ω', (∀ k ∈ S i, ω k = ω' k) → f i ω = f i ω')
    (lab : ι → κ) (I : Finset ι)
    (hdis : ∀ i ∈ I, ∀ j ∈ I, lab i ≠ lab j → Disjoint (S i) (S j))
    (hgrp : ∀ l : κ, AffG f (I.filter fun i => lab i = l)) : AffG f I := by
  have key : ∀ T : Finset κ, AffG f (I.filter fun i => lab i ∈ T) := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
      intro d c _ i hi
      simp at hi
    | insert a T ha ih =>
      intro d c hc i hi
      set GA : Finset ι := I.filter fun i => lab i = a with hGA
      set GT : Finset ι := I.filter fun i => lab i ∈ T with hGT
      have hsplit : I.filter (fun i => lab i ∈ insert a T) = GA ∪ GT := by
        ext x
        simp only [hGA, hGT, Finset.mem_filter, Finset.mem_union, Finset.mem_insert]
        tauto
      have hdisj : Disjoint GA GT := by
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        simp only [hGA, hGT, Finset.mem_filter] at hx1 hx2
        exact ha (hx1.2 ▸ hx2.2)
      rw [hsplit] at hc
      simp only [Finset.sum_union hdisj] at hc
      set A : (Key → ℝ) → ℝ := fun ω => ∑ i ∈ GA, d i * f i ω with hA
      set B : (Key → ℝ) → ℝ := fun ω => ∑ i ∈ GT, d i * f i ω with hB
      have hAm : Measurable A := Finset.measurable_sum _ fun i _ => (hm i).const_mul _
      have hBm : Measurable B := Finset.measurable_sum _ fun i _ => (hm i).const_mul _
      have hkeys : Disjoint (GA.biUnion S) (GT.biUnion S) := by
        rw [Finset.disjoint_left]
        intro k hk1 hk2
        rw [Finset.mem_biUnion] at hk1 hk2
        obtain ⟨i, hi1, hki⟩ := hk1
        obtain ⟨j, hj1, hkj⟩ := hk2
        simp only [hGA, hGT, Finset.mem_filter] at hi1 hj1
        have hne : lab i ≠ lab j := by
          intro h
          have h2 : lab j = a := h.symm.trans hi1.2
          exact ha (by rw [← h2]; exact hj1.2)
        exact Finset.disjoint_left.1 (hdis i hi1.1 j hj1.1 hne) hki hkj
      have hind : IndepFun A B PE := by
        refine indepFun_of_disjoint hkeys hAm hBm ?_ ?_
        · intro ω ω' hω
          exact Finset.sum_congr rfl fun i hi => by
            rw [hS i ω ω' fun k hk => hω k (Finset.mem_biUnion.2 ⟨i, hi, hk⟩)]
        · intro ω ω' hω
          exact Finset.sum_congr rfl fun i hi => by
            rw [hS i ω ω' fun k hk => hω k (Finset.mem_biUnion.2 ⟨i, hi, hk⟩)]
      obtain ⟨a0, ha0⟩ := sum_const_of_indep hAm hind (c := -c) (by
        filter_upwards [hc] with ω hω
        simp only [hA, hB]
        linarith)
      have hGAz := hgrp a d (-a0) (by
        filter_upwards [ha0] with ω hω
        simp only [hA] at hω
        rw [hω]; ring)
      have hGTz := ih d (c + a0) (by
        filter_upwards [ha0, hc] with ω hω hω'
        simp only [hA] at hω
        linarith)
      have hi' : i ∈ GA ∪ GT := by rw [← hsplit]; exact hi
      rcases Finset.mem_union.1 hi' with h | h
      · exact hGAz i h
      · exact hGTz i h
  intro d c hc i hi
  have hfull : I.filter (fun i => lab i ∈ I.image lab) = I := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_image]
    exact ⟨fun h => h.1, fun h => ⟨h, x, h, rfl⟩⟩
  have := key (I.image lab)
  rw [hfull] at this
  exact this d c hc i hi

-- ---------------------------------------------------------------------------
-- Affine expressions
-- ---------------------------------------------------------------------------

/-- Constant part of an affine expression. -/
noncomputable def affC : Expr → ℝ
  | .const c => c
  | .scale c e => c * affC e
  | .add e1 e2 => affC e1 + affC e2
  | _ => 0

lemma evalE_ratAff (e : Expr) (he : e.isRatAff = true) (K : Finset Key)
    (hK : ∀ k ∈ e.drawDecls, k ∈ K) (ω : Key → ℝ) :
    evalE e ω = affC e + ∑ k ∈ K, ((e.affCoef k : ℚ) : ℝ) * ω k := by
  induction e with
  | draw id d =>
    have hmem : (id, d) ∈ K := hK _ (by simp [Expr.drawDecls])
    simp only [evalE, affC, zero_add, Expr.affCoef]
    rw [Finset.sum_eq_single (id, d)]
    · simp
    · intro k _ hk
      have : ¬ ((id, d) == k) = true := by
        rw [beq_iff_eq]; exact fun h => hk h.symm
      simp [this]
    · intro h; exact absurd hmem h
  | const c => simp [evalE, affC, Expr.affCoef]
  | scale c e ih =>
    simp only [Expr.isRatAff] at he
    have hK' : ∀ k ∈ e.drawDecls, k ∈ K := hK
    simp only [evalE, affC, Expr.affCoef]
    rw [ih he hK', mul_add, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    push_cast; ring
  | add e1 e2 ih1 ih2 =>
    simp only [Expr.isRatAff, Bool.and_eq_true] at he
    have h1 : ∀ k ∈ e1.drawDecls, k ∈ K := fun k hk => hK k (by simp [Expr.drawDecls, hk])
    have h2 : ∀ k ∈ e2.drawDecls, k ∈ K := fun k hk => hK k (by simp [Expr.drawDecls, hk])
    simp only [evalE, affC, Expr.affCoef]
    rw [ih1 he.1 h1, ih2 he.2 h2]
    have : ∑ k ∈ K, (((e1.affCoef k + e2.affCoef k : ℚ) : ℝ)) * ω k =
        ∑ k ∈ K, ((e1.affCoef k : ℚ) : ℝ) * ω k + ∑ k ∈ K, ((e2.affCoef k : ℚ) : ℝ) * ω k := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ => by push_cast; ring
    rw [this]; ring
  | mul _ _ _ _ => simp [Expr.isRatAff] at he
  | logistic _ _ => simp [Expr.isRatAff] at he
  | clip _ _ _ _ => simp [Expr.isRatAff] at he
  | tanh _ _ => simp [Expr.isRatAff] at he
  | exp _ _ => simp [Expr.isRatAff] at he
  | sqrtScale _ _ _ => simp [Expr.isRatAff] at he
  | abs _ _ => simp [Expr.isRatAff] at he
  | ncdf _ _ => simp [Expr.isRatAff] at he
  | sin _ _ => simp [Expr.isRatAff] at he
  | ind _ _ _ => simp [Expr.isRatAff] at he
  | center _ _ => simp [Expr.isRatAff] at he

lemma isRatAff_nd (e : Expr) (he : e.isRatAff = true) : ∀ k ∈ e.drawDecls, k.2.nonDegenerate = true := by
  induction e with
  | draw id d =>
    intro k hk
    simp only [Expr.drawDecls, List.mem_singleton] at hk
    subst hk
    simpa [Expr.isRatAff] using he
  | const c => simp [Expr.drawDecls]
  | scale c e ih => exact ih (by simpa [Expr.isRatAff] using he)
  | add e1 e2 ih1 ih2 =>
    simp only [Expr.isRatAff, Bool.and_eq_true] at he
    intro k hk
    simp only [Expr.drawDecls, List.mem_append] at hk
    rcases hk with hk | hk
    · exact ih1 he.1 k hk
    · exact ih2 he.2 k hk
  | mul _ _ _ _ => simp [Expr.isRatAff] at he
  | logistic _ _ => simp [Expr.isRatAff] at he
  | clip _ _ _ _ => simp [Expr.isRatAff] at he
  | tanh _ _ => simp [Expr.isRatAff] at he
  | exp _ _ => simp [Expr.isRatAff] at he
  | sqrtScale _ _ _ => simp [Expr.isRatAff] at he
  | abs _ _ => simp [Expr.isRatAff] at he
  | ncdf _ _ => simp [Expr.isRatAff] at he
  | sin _ _ => simp [Expr.isRatAff] at he
  | ind _ _ _ => simp [Expr.isRatAff] at he
  | center _ _ => simp [Expr.isRatAff] at he

/-- `c + d · X = 0` a.s. with `X` non-degenerate forces `d = 0`. -/
lemma coef_zero_of_nd {X : (Key → ℝ) → ℝ} (hnd : ∀ a : ℝ, ¬ ∀ᵐ ω ∂PE, X ω = a) {d c : ℝ}
    (h : ∀ᵐ ω ∂PE, c + d * X ω = 0) : d = 0 := by
  by_contra hd
  apply hnd (-c / d)
  filter_upwards [h] with ω hω
  field_simp
  linarith

/-- Draw coordinates of non-degenerate keys are affinely independent. -/
lemma coords_affG (K : Finset Key) (hnd : ∀ k ∈ K, k.2.nonDegenerate = true) :
    AffG (fun (k : Key) (ω : Key → ℝ) => ω k) K := by
  refine blocks_affG (κ := Key) (fun (k : Key) (ω : Key → ℝ) => ω k) (fun k => {k})
    (fun k => measurable_pi_apply k) ?_ id K ?_ ?_
  · intro k ω ω' h
    exact h k (Finset.mem_singleton_self k)
  · intro i _ j _ hij
    simpa using hij
  · intro l d c hc i hi
    simp only [Finset.mem_filter, id] at hi
    obtain ⟨hiK, rfl⟩ := hi
    have hfil : K.filter (fun x => id x = i) = {i} := by
      ext x
      simp only [Finset.mem_filter, id, Finset.mem_singleton]
      exact ⟨fun h => h.2, fun h => ⟨h ▸ hiK, h⟩⟩
    rw [hfil] at hc
    simp only [Finset.sum_singleton] at hc
    have hnd' := draw_nonDegenerate i.1 i.2 (Dist.wellFormed_of_nonDegenerate (hnd i hiK))
      (i.2.lawNonDegenerate (hnd i hiK))
    exact coef_zero_of_nd (X := fun ω => ω i) (fun a ha => hnd' a ha) hc

-- ---------------------------------------------------------------------------
-- Groups of components
-- ---------------------------------------------------------------------------

/-- Component `i` of `xs` as a function on `Key → ℝ`. -/
noncomputable def fx (xs : List Expr) (i : ℕ) : (Key → ℝ) → ℝ := evalE (xs.getD i (.const 0))

lemma sum_idx (idx : List ℕ) (hnd : idx.Nodup) (g : ℕ → ℝ) :
    ∑ i ∈ idx.toFinset, g i = ∑ t ∈ Finset.range idx.length, g (idx.getD t 0) := by
  induction idx with
  | nil => simp
  | cons a l ih =>
    have ha : a ∉ l.toFinset := by
      intro h; exact (List.nodup_cons.1 hnd).1 (List.mem_toFinset.1 h)
    rw [List.toFinset_cons, Finset.sum_insert ha, ih (List.nodup_cons.1 hnd).2,
      List.length_cons, Finset.sum_range_succ']
    simp [add_comm]

lemma affGroupOk_sound (xs : List Expr) (idx : List ℕ) (hnd : idx.Nodup)
    (h : affGroupOk xs idx = true) : AffG (fx xs) idx.toFinset := by
  unfold affGroupOk at h
  simp only [Bool.or_eq_true, Bool.and_eq_true, List.all_eq_true] at h
  rcases h with h | ⟨hrat, hrows⟩
  · -- a single non-degenerate expression
    match idx, h with
    | [i], h =>
      intro d c hc j hj
      simp only [List.toFinset_cons, List.toFinset_nil, insert_empty_eq, Finset.mem_singleton] at hj
      subst hj
      simp only [List.toFinset_cons, List.toFinset_nil, insert_empty_eq, Finset.sum_singleton] at hc
      exact coef_zero_of_nd (X := fx xs j) (fun a ha => ndCore_model _ h a ha) hc
    | [], h => simp at h
    | _ :: _ :: _, h => simp at h
  · -- affine combinations of independent non-degenerate draws
    set ks : List (String × Dist) := idx.flatMap fun i' => (xs.getD i' (.const 0)).drawDecls with hks
    set K : Finset Key := ks.toFinset with hK
    have hKnd : ∀ k ∈ K, k.2.nonDegenerate = true := by
      intro k hk
      rw [hK, List.mem_toFinset, hks, List.mem_flatMap] at hk
      obtain ⟨i', hi', hk'⟩ := hk
      exact isRatAff_nd _ (hrat i' hi') k hk'
    have hsub : ∀ i' ∈ idx, ∀ k ∈ (xs.getD i' (.const 0)).drawDecls, k ∈ K := by
      intro i' hi' k hk
      rw [hK, List.mem_toFinset, hks, List.mem_flatMap]
      exact ⟨i', hi', hk⟩
    intro d c hc i hi
    have hcoords := coords_affG K hKnd
    -- expand the linear combination in the draw coordinates
    set γ : Key → ℝ := fun k => ∑ i' ∈ idx.toFinset, d i' * ((((xs.getD i' (.const 0)).affCoef k : ℚ)) : ℝ)
      with hγ
    have hexp : ∀ ω, c + ∑ i' ∈ idx.toFinset, d i' * fx xs i' ω =
        (c + ∑ i' ∈ idx.toFinset, d i' * affC (xs.getD i' (.const 0))) + ∑ k ∈ K, γ k * ω k := by
      intro ω
      have e1 : ∀ i' ∈ idx.toFinset, d i' * fx xs i' ω = d i' * affC (xs.getD i' (.const 0)) +
          ∑ k ∈ K, d i' * ((((xs.getD i' (.const 0)).affCoef k : ℚ)) : ℝ) * ω k := by
        intro i' hi'
        have hi'' : i' ∈ idx := List.mem_toFinset.1 hi'
        show d i' * evalE (xs.getD i' (.const 0)) ω = _
        rw [evalE_ratAff _ (hrat i' hi'') K (hsub i' hi'') ω, mul_add, Finset.mul_sum]
        congr 1
        exact Finset.sum_congr rfl fun k _ => by ring
      rw [Finset.sum_congr rfl e1, Finset.sum_add_distrib, Finset.sum_comm]
      have : ∑ k ∈ K, ∑ i' ∈ idx.toFinset, d i' * ((((xs.getD i' (.const 0)).affCoef k : ℚ)) : ℝ) * ω k
          = ∑ k ∈ K, γ k * ω k := by
        refine Finset.sum_congr rfl fun k _ => ?_
        simp only [hγ, Finset.sum_mul]
      rw [this]; ring
    have hγ0 : ∀ k ∈ K, γ k = 0 := by
      refine hcoords γ (c + ∑ i' ∈ idx.toFinset, d i' * affC (xs.getD i' (.const 0))) ?_
      filter_upwards [hc] with ω hω
      rw [hexp ω] at hω
      exact hω
    -- translate to the rows of the elimination
    let R : List (List ℚ) := idx.map fun i' => rowOf ks (xs.getD i' (.const 0))
    have hRlen : R.length = idx.length := by simp [R]
    have hRidx : RowsIndepProp R := rowsIndepAux_sound _ _ hrows
    have hd0 := hRidx (fun t => d (idx.getD t 0)) (by
      intro p
      rw [hRlen]
      by_cases hp : p < ks.length
      · have hkp : ks[p] ∈ K := by rw [hK]; exact List.mem_toFinset.2 (List.getElem_mem hp)
        have := hγ0 _ hkp
        simp only [hγ] at this
        rw [sum_idx idx hnd] at this
        rw [← this]
        refine Finset.sum_congr rfl fun t ht => ?_
        rw [Finset.mem_range] at ht
        have hR : R.getD t [] = rowOf ks (xs.getD (idx.getD t 0) (.const 0)) := by
          simp [R, List.getD_eq_getElem?_getD, ht]
        rw [hR]
        simp [rowOf, List.getD_eq_getElem?_getD, hp]
      · refine Finset.sum_eq_zero fun t ht => ?_
        rw [Finset.mem_range] at ht
        have hR : R.getD t [] = rowOf ks (xs.getD (idx.getD t 0) (.const 0)) := by
          simp [R, List.getD_eq_getElem?_getD, ht]
        rw [hR]
        simp [rowOf, List.getD_eq_getElem?_getD, hp])
    have hi' : i ∈ idx := List.mem_toFinset.1 hi
    obtain ⟨t, ht, rfl⟩ := List.getElem_of_mem hi'
    have := hd0 t (by rw [hRlen]; exact ht)
    simpa [List.getD_eq_getElem?_getD, ht] using this

-- ---------------------------------------------------------------------------
-- The law `affIndep_of_check`
-- ---------------------------------------------------------------------------

theorem affIndep_of_check (xs : List Expr) (h : affIndepCheck xs = true) : ExprsAffIndep xs := by
  classical
  set n := xs.length with hn
  set L : ℕ → ℕ := fun i => (affLabels xs).getD i 0 with hL
  unfold affIndepCheck at h
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.or_eq_true, beq_iff_eq] at h
  obtain ⟨hdisj, hgrp⟩ := h
  have hdis : ∀ i ∈ Finset.range n, ∀ j ∈ Finset.range n, L i ≠ L j →
      Disjoint (keys (xs.getD i (.const 0))) (keys (xs.getD j (.const 0))) := by
    intro i hi j hj hne
    rw [Finset.mem_range] at hi hj
    rcases hdisj i hi j hj with h | h
    · exact absurd h hne
    · rw [Finset.disjoint_left]
      intro k hk1 hk2
      have h2 := keys_fst_notMem h k hk1
      have h3 : k.1 ∈ (xs.getD j (.const 0)).drawIds := by
        have hk' : k ∈ (xs.getD j (.const 0)).drawDecls := by simpa [keys] using hk2
        rw [drawIds_eq_map]; exact List.mem_map_of_mem hk'
      exact h2 h3
  have hG : AffG (fx xs) (Finset.range n) := by
    refine blocks_affG (fx xs) (fun i => keys (xs.getD i (.const 0)))
      (fun i => measurable_evalE _) (fun i ω ω' hω => evalE_congr _ hω) L (Finset.range n) hdis ?_
    intro l d c hc i hi
    simp only [Finset.mem_filter] at hi
    obtain ⟨hiR, hli⟩ := hi
    have hin : i < n := Finset.mem_range.1 hiR
    have hok := hgrp i hin
    have hfin : (Finset.range n).filter (fun j => L j = l) =
        (((List.range n).filter fun j => (affLabels xs).getD j 0 == (affLabels xs).getD i 0)).toFinset := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_range, List.mem_toFinset, List.mem_filter,
        List.mem_range, beq_iff_eq, hL]
      constructor
      · rintro ⟨hj, hjl⟩
        exact ⟨hj, hjl.trans (by rw [← hli])⟩
      · rintro ⟨hj, hjl⟩
        exact ⟨hj, hjl.trans (by rw [← hli])⟩
    rw [hfin] at hc
    have hnd : ((List.range n).filter fun j => (affLabels xs).getD j 0 == (affLabels xs).getD i 0).Nodup :=
      (List.nodup_range).filter _
    have hgo := affGroupOk_sound xs _ hnd hok
    have hi2 : i ∈ ((List.range n).filter fun j => (affLabels xs).getD j 0 == (affLabels xs).getD i 0).toFinset := by
      rw [← hfin]; simp only [Finset.mem_filter, Finset.mem_range]; exact ⟨hin, hli⟩
    exact hgo d c hc i hi2
  -- back to the `Fin`-indexed statement
  intro d0 d hd
  have hd' : ∀ᵐ ω ∂PE, d0 + ∑ i ∈ Finset.range n,
      (fun i => if hi : i < n then d ⟨i, hi⟩ else 0) i * fx xs i ω = 0 := by
    filter_upwards [hd] with ω hω
    have hsum : ∑ i ∈ Finset.range n, (if hi : i < n then d ⟨i, hi⟩ else 0) * fx xs i ω =
        ∑ k : Fin n, d k * evalE (xs.get k) ω := by
      rw [Finset.sum_range]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hk : (k : ℕ) < n := k.2
      have hk' : (k : ℕ) < xs.length := k.2
      rw [dif_pos hk]
      have hget : xs.getD (k : ℕ) (.const 0) = xs.get k := by
        simp [List.getD_eq_getElem?_getD, hk']
      show d ⟨k, hk⟩ * evalE (xs.getD (k : ℕ) (.const 0)) ω = d k * evalE (xs.get k) ω
      rw [hget]
    show d0 + ∑ i ∈ Finset.range n, (if hi : i < n then d ⟨i, hi⟩ else 0) * fx xs i ω = 0
    rw [hsum]
    exact hω
  have hz := hG _ _ hd'
  have hdz : d = 0 := by
    funext k
    have h' : (if hi : (k : ℕ) < n then d ⟨k, hi⟩ else 0) = 0 := hz k (Finset.mem_range.2 k.2)
    rw [dif_pos k.2] at h'
    exact h'
  refine ⟨?_, hdz⟩
  subst hdz
  obtain ⟨ω, hω⟩ := hd.exists
  simpa using hω

end DGPType.Model
