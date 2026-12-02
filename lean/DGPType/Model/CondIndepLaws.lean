import DGPType.Model.Basic
import DGPType.Model.RegAffIndep

/-!
# DGPType.Model.CondIndepLaws

Soundness of the `condIndep` rule (`condIndepSplit`) for the concrete denotation.

If every `a ∈ as` is a function of the values of the conditioning expressions `cs` and of its own
residual draws (`Expr.residDecls`), likewise every `b ∈ bs`, and the residual draws of `as`, those
of `bs` and the draws of `cs` are pairwise disjoint, then `A ⊥ B | C` in Mathlib's sense
(`ExprCondIndep`, i.e. `CondIndepFun` for the joint law of `(C, A, B)`).

Proof. `evalH cs z e` evaluates `e` with each occurrence of `cs[i]` replaced by `z i`, so
`A = F(C, ω)` and `B = G(C, ω)` where `F z`, `G z` read only the residual coordinates. Under the
product measure, `C` is independent of those coordinates and `F z ⊥ G z`, which gives the
factorization `law(C, A, B) = (id × (κ × η)) ∘ law(C)` with `κ z = law(F z)`, `η z = law(G z)`.
By uniqueness of conditional distributions, `κ` and `η` are the conditional laws of `A` and `B`
given `C`, and Mathlib's characterization
`condIndepFun_iff_map_prod_eq_prod_condDistrib_prod_condDistrib` concludes.
-/

open MeasureTheory ProbabilityTheory

namespace DGPType.Model

-- ---------------------------------------------------------------------------
-- Evaluation with holes at the conditioning expressions
-- ---------------------------------------------------------------------------

/-- Evaluation of `e` with every occurrence of a conditioning expression `cs[i]` replaced by
`z i`. -/
noncomputable def evalH (cs : List Expr) (z : ℕ → ℝ) : Expr → (Key → ℝ) → ℝ
  | e@(.draw id d), ω => if e ∈ cs then z (cs.idxOf e) else ω (id, d)
  | e@(.const c), _ => if e ∈ cs then z (cs.idxOf e) else c
  | e@(.add e1 e2), ω => if e ∈ cs then z (cs.idxOf e) else evalH cs z e1 ω + evalH cs z e2 ω
  | e@(.scale c e1), ω => if e ∈ cs then z (cs.idxOf e) else c * evalH cs z e1 ω
  | e@(.mul e1 e2), ω => if e ∈ cs then z (cs.idxOf e) else evalH cs z e1 ω * evalH cs z e2 ω
  | e@(.logistic e1), ω => if e ∈ cs then z (cs.idxOf e) else Real.sigmoid (evalH cs z e1 ω)
  | e@(.clip e1 a b), ω =>
    if e ∈ cs then z (cs.idxOf e) else max (a : ℝ) (min (b : ℝ) (evalH cs z e1 ω))
  | e@(.tanh e1), ω => if e ∈ cs then z (cs.idxOf e) else Real.tanh (evalH cs z e1 ω)
  | e@(.exp e1), ω => if e ∈ cs then z (cs.idxOf e) else Real.exp (evalH cs z e1 ω)
  | e@(.sqrtScale c e1), ω => if e ∈ cs then z (cs.idxOf e) else Real.sqrt c * evalH cs z e1 ω
  | e@(.abs e1), ω => if e ∈ cs then z (cs.idxOf e) else |evalH cs z e1 ω|
  | e@(.ncdf e1), ω =>
    if e ∈ cs then z (cs.idxOf e) else (gaussianReal 0 1 (Set.Iic (evalH cs z e1 ω))).toReal
  | e@(.sin e1), ω => if e ∈ cs then z (cs.idxOf e) else Real.sin (evalH cs z e1 ω)
  | e@(.ind e1 c), ω =>
    if e ∈ cs then z (cs.idxOf e) else if evalH cs z e1 ω > (c : ℝ) then 1 else 0
  | e@(.center e1), ω =>
    if e ∈ cs then z (cs.idxOf e) else evalH cs z e1 ω - ∫ ω', evalE e1 ω' ∂PE

/-- A hole filled with the values of the conditioning expressions holds the value of the
expression it replaces. -/
lemma evalV_idxOf {cs : List Expr} {e : Expr} (h : e ∈ cs) (ω : Key → ℝ) :
    evalV cs ω (cs.idxOf e) = evalE e ω := by
  have hlt : cs.idxOf e < cs.length := List.idxOf_lt_length_iff.mpr h
  simp only [evalV, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some,
    List.getElem_idxOf hlt]

/-- Filling the holes with the values of `cs` recovers the denotation. -/
lemma evalH_evalV (cs : List Expr) (ω : Key → ℝ) :
    ∀ e, evalH cs (evalV cs ω) e ω = evalE e ω := by
  intro e
  induction e with
  | draw id d => simp only [evalH]; split_ifs with h; exacts [evalV_idxOf h ω, rfl]
  | const c => simp only [evalH]; split_ifs with h; exacts [evalV_idxOf h ω, rfl]
  | add e1 e2 ih1 ih2 =>
    simp only [evalH]; split_ifs with h; exacts [evalV_idxOf h ω, by rw [ih1, ih2]; rfl]
  | scale c e ih => simp only [evalH]; split_ifs with h; exacts [evalV_idxOf h ω, by rw [ih]; rfl]
  | mul e1 e2 ih1 ih2 =>
    simp only [evalH]; split_ifs with h; exacts [evalV_idxOf h ω, by rw [ih1, ih2]; rfl]
  | logistic e ih => simp only [evalH]; split_ifs with h; exacts [evalV_idxOf h ω, by rw [ih]; rfl]
  | clip e a b ih => simp only [evalH]; split_ifs with h; exacts [evalV_idxOf h ω, by rw [ih]; rfl]
  | tanh e ih => simp only [evalH]; split_ifs with h; exacts [evalV_idxOf h ω, by rw [ih]; rfl]
  | exp e ih => simp only [evalH]; split_ifs with h; exacts [evalV_idxOf h ω, by rw [ih]; rfl]
  | sqrtScale c e ih =>
    simp only [evalH]; split_ifs with h; exacts [evalV_idxOf h ω, by rw [ih]; rfl]
  | abs e ih => simp only [evalH]; split_ifs with h; exacts [evalV_idxOf h ω, by rw [ih]; rfl]
  | ncdf e ih => simp only [evalH]; split_ifs with h; exacts [evalV_idxOf h ω, by rw [ih]; rfl]
  | sin e ih => simp only [evalH]; split_ifs with h; exacts [evalV_idxOf h ω, by rw [ih]; rfl]
  | ind e c ih =>
    simp only [evalH]
    by_cases h : Expr.ind e c ∈ cs
    · rw [if_pos h]; exact evalV_idxOf h ω
    · rw [if_neg h, ih]; rfl
  | center e ih => simp only [evalH]; split_ifs with h; exacts [evalV_idxOf h ω, by rw [ih]; rfl]

/-- With the holes fixed, `e` reads only its residual draws. -/
lemma evalH_congr (cs : List Expr) (z : ℕ → ℝ) {ω ω' : Key → ℝ} :
    ∀ e, (∀ k ∈ e.residDecls cs, ω k = ω' k) → evalH cs z e ω = evalH cs z e ω' := by
  intro e
  induction e with
  | draw id d =>
    intro h; simp only [evalH, Expr.residDecls] at h ⊢
    split_ifs with hc
    · rfl
    · simp only [hc, if_false, List.mem_singleton, forall_eq] at h; exact h
  | const c => intro _; rfl
  | add e1 e2 ih1 ih2 =>
    intro h; simp only [evalH, Expr.residDecls] at h ⊢
    split_ifs with hc
    · rfl
    · simp only [hc, if_false, List.mem_append] at h
      rw [ih1 fun k hk => h k (Or.inl hk), ih2 fun k hk => h k (Or.inr hk)]
  | scale c e ih =>
    intro h; simp only [evalH, Expr.residDecls] at h ⊢
    split_ifs with hc
    · rfl
    · simp only [hc, if_false] at h; rw [ih h]
  | mul e1 e2 ih1 ih2 =>
    intro h; simp only [evalH, Expr.residDecls] at h ⊢
    split_ifs with hc
    · rfl
    · simp only [hc, if_false, List.mem_append] at h
      rw [ih1 fun k hk => h k (Or.inl hk), ih2 fun k hk => h k (Or.inr hk)]
  | logistic e ih =>
    intro h; simp only [evalH, Expr.residDecls] at h ⊢
    split_ifs with hc
    · rfl
    · simp only [hc, if_false] at h; rw [ih h]
  | clip e a b ih =>
    intro h; simp only [evalH, Expr.residDecls] at h ⊢
    split_ifs with hc
    · rfl
    · simp only [hc, if_false] at h; rw [ih h]
  | tanh e ih =>
    intro h; simp only [evalH, Expr.residDecls] at h ⊢
    split_ifs with hc
    · rfl
    · simp only [hc, if_false] at h; rw [ih h]
  | exp e ih =>
    intro h; simp only [evalH, Expr.residDecls] at h ⊢
    split_ifs with hc
    · rfl
    · simp only [hc, if_false] at h; rw [ih h]
  | sqrtScale c e ih =>
    intro h; simp only [evalH, Expr.residDecls] at h ⊢
    split_ifs with hc
    · rfl
    · simp only [hc, if_false] at h; rw [ih h]
  | abs e ih =>
    intro h; simp only [evalH, Expr.residDecls] at h ⊢
    split_ifs with hc
    · rfl
    · simp only [hc, if_false] at h; rw [ih h]
  | ncdf e ih =>
    intro h; simp only [evalH, Expr.residDecls] at h ⊢
    split_ifs with hc
    · rfl
    · simp only [hc, if_false] at h; rw [ih h]
  | sin e ih =>
    intro h; simp only [evalH, Expr.residDecls] at h ⊢
    split_ifs with hc
    · rfl
    · simp only [hc, if_false] at h; rw [ih h]
  | ind e c ih =>
    intro h; simp only [evalH, Expr.residDecls] at h ⊢
    by_cases hc : Expr.ind e c ∈ cs
    · rw [if_pos hc, if_pos hc]
    · rw [if_neg hc] at h; rw [if_neg hc, if_neg hc, ih h]
  | center e ih =>
    intro h; simp only [evalH, Expr.residDecls] at h ⊢
    split_ifs with hc
    · rfl
    · simp only [hc, if_false] at h; rw [ih h]

/-- Joint measurability of `(z, ω) ↦ evalH cs z e ω`. -/
lemma measurable_evalH (cs : List Expr) :
    ∀ e, Measurable fun p : (ℕ → ℝ) × (Key → ℝ) => evalH cs p.1 e p.2 := by
  intro e
  have hole : ∀ e' : Expr, Measurable fun p : (ℕ → ℝ) × (Key → ℝ) => p.1 (cs.idxOf e') :=
    fun e' => (measurable_pi_apply _).comp measurable_fst
  induction e with
  | draw id d =>
    simp only [evalH]; split_ifs
    · exact hole _
    · exact (measurable_pi_apply _).comp measurable_snd
  | const c => simp only [evalH]; split_ifs; exacts [hole _, measurable_const]
  | add e1 e2 ih1 ih2 => simp only [evalH]; split_ifs; exacts [hole _, ih1.add ih2]
  | scale c e ih => simp only [evalH]; split_ifs; exacts [hole _, ih.const_mul _]
  | mul e1 e2 ih1 ih2 => simp only [evalH]; split_ifs; exacts [hole _, ih1.mul ih2]
  | logistic e ih =>
    simp only [evalH]; split_ifs; exacts [hole _, continuous_sigmoid.measurable.comp ih]
  | clip e a b ih =>
    simp only [evalH]; split_ifs; exacts [hole _, measurable_const.max (measurable_const.min ih)]
  | tanh e ih =>
    simp only [evalH]; split_ifs
    · exact hole _
    · have hc : Continuous Real.tanh := by
        have : Real.tanh = fun x => Real.sinh x / Real.cosh x := by
          funext x; exact Real.tanh_eq_sinh_div_cosh x
        rw [this]
        exact Real.continuous_sinh.div Real.continuous_cosh (fun x => (Real.cosh_pos x).ne')
      exact hc.measurable.comp ih
  | exp e ih => simp only [evalH]; split_ifs; exacts [hole _, Real.continuous_exp.measurable.comp ih]
  | sqrtScale c e ih => simp only [evalH]; split_ifs; exacts [hole _, ih.const_mul _]
  | abs e ih => simp only [evalH]; split_ifs; exacts [hole _, continuous_abs.measurable.comp ih]
  | ncdf e ih => simp only [evalH]; split_ifs; exacts [hole _, measurable_ncdf.comp ih]
  | sin e ih => simp only [evalH]; split_ifs; exacts [hole _, Real.continuous_sin.measurable.comp ih]
  | ind e c ih =>
    simp only [evalH]; split_ifs
    · exact hole _
    · exact Measurable.ite (measurableSet_lt measurable_const ih) measurable_const measurable_const
  | center e ih => simp only [evalH]; split_ifs; exacts [hole _, ih.sub measurable_const]

-- ---------------------------------------------------------------------------
-- Vectors with holes and their dependence sets
-- ---------------------------------------------------------------------------

/-- The vector of expressions `es` with the holes of `cs` filled by `z`. -/
noncomputable def evalVH (cs es : List Expr) (z : ℕ → ℝ) (ω : Key → ℝ) : ℕ → ℝ :=
  fun i => evalH cs z (es.getD i (.const 0)) ω

lemma measurable_evalVH (cs es : List Expr) :
    Measurable fun p : (ℕ → ℝ) × (Key → ℝ) => evalVH cs es p.1 p.2 :=
  Measurable.of_eval fun i => measurable_evalH cs _

lemma evalV_eq_evalVH (cs es : List Expr) (ω : Key → ℝ) :
    evalV es ω = evalVH cs es (evalV cs ω) ω := by
  funext i; simp only [evalV, evalVH, evalH_evalV]

/-- Residual keys of a list of expressions. -/
def residKeys (cs es : List Expr) : Finset Key := (es.flatMap fun e => e.residDecls cs).toFinset

/-- Keys of a list of expressions. -/
def keysL (es : List Expr) : Finset Key := (es.flatMap Expr.drawDecls).toFinset

lemma evalVH_congr (cs es : List Expr) (z : ℕ → ℝ) {ω ω' : Key → ℝ}
    (h : ∀ k ∈ residKeys cs es, ω k = ω' k) : evalVH cs es z ω = evalVH cs es z ω' := by
  funext i
  simp only [evalVH]
  apply evalH_congr
  intro k hk
  apply h
  by_cases hi : i < es.length
  · simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some] at hk
    simp only [residKeys, List.mem_toFinset, List.mem_flatMap]
    exact ⟨es[i], List.getElem_mem hi, hk⟩
  · simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hi),
      Option.getD_none] at hk
    simp [Expr.residDecls] at hk

lemma evalV_congr (es : List Expr) {ω ω' : Key → ℝ} (h : ∀ k ∈ keysL es, ω k = ω' k) :
    evalV es ω = evalV es ω' := by
  funext i
  simp only [evalV]
  apply evalE_congr
  intro k hk
  apply h
  by_cases hi : i < es.length
  · simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some] at hk
    simp only [keys, List.mem_toFinset] at hk
    simp only [keysL, List.mem_toFinset, List.mem_flatMap]
    exact ⟨es[i], List.getElem_mem hi, hk⟩
  · simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hi),
      Option.getD_none] at hk
    simp [keys, Expr.drawDecls] at hk

/-- ID-level disjointness of the checker gives key-level disjointness. -/
lemma disjoint_of_listsDisjoint {S T : Finset Key} {xs ys : List String}
    (hS : ∀ k ∈ S, k.1 ∈ xs) (hT : ∀ k ∈ T, k.1 ∈ ys) (h : listsDisjoint xs ys = true) :
    Disjoint S T := by
  rw [Finset.disjoint_left]
  intro k hkS hkT
  have hk := List.all_eq_true.mp h k.1 (hS k hkS)
  simp [hT k hkT] at hk

lemma fst_mem_of_residKeys {cs es : List Expr} {k : Key} (hk : k ∈ residKeys cs es) :
    k.1 ∈ es.flatMap fun e => (e.residDecls cs).map Prod.fst := by
  simp only [residKeys, List.mem_toFinset, List.mem_flatMap] at hk
  obtain ⟨e, he, hk⟩ := hk
  exact List.mem_flatMap.mpr ⟨e, he, List.mem_map_of_mem hk⟩

lemma fst_mem_of_keysL {es : List Expr} {k : Key} (hk : k ∈ keysL es) :
    k.1 ∈ es.flatMap Expr.drawIds := by
  simp only [keysL, List.mem_toFinset, List.mem_flatMap] at hk
  obtain ⟨e, he, hk⟩ := hk
  refine List.mem_flatMap.mpr ⟨e, he, ?_⟩
  rw [drawIds_eq_map]; exact List.mem_map_of_mem hk

-- ---------------------------------------------------------------------------
-- Conditional laws given the hole values
-- ---------------------------------------------------------------------------

/-- `z ↦` law of the vector `es` with the holes of `cs` filled by `z`. -/
noncomputable def lawK (cs es : List Expr) : Kernel (ℕ → ℝ) (ℕ → ℝ) :=
  (Kernel.id ×ₖ Kernel.const (ℕ → ℝ) PE).map fun p => evalVH cs es p.1 p.2

instance (cs es : List Expr) : IsMarkovKernel (lawK cs es) :=
  Kernel.IsMarkovKernel.map _ (measurable_evalVH cs es)

lemma lawK_apply (cs es : List Expr) (z : ℕ → ℝ) {t : Set (ℕ → ℝ)} (ht : MeasurableSet t) :
    lawK cs es z t = PE {ω | evalVH cs es z ω ∈ t} := by
  rw [lawK, Kernel.map_apply' _ (measurable_evalVH cs es) _ ht, Kernel.prod_apply,
    Kernel.id_apply, Kernel.const_apply, Measure.dirac_prod,
    Measure.map_apply measurable_prodMk_left ((measurable_evalVH cs es) ht)]
  rfl

-- ---------------------------------------------------------------------------
-- Factorization of the joint law
-- ---------------------------------------------------------------------------

section Factor

variable {as bs cs : List Expr}

/-- Rectangle formula: `P(C ∈ s, A ∈ t, B ∈ u) = ∫_{z ∈ s} κ_z(t) η_z(u) d law(C)`. -/
theorem jointCAB_rect (h : condIndepSplit as bs cs = true) {s t u : Set (ℕ → ℝ)}
    (hs : MeasurableSet s) (ht : MeasurableSet t) (hu : MeasurableSet u) :
    jointCAB as bs cs (s ×ˢ t ×ˢ u) =
      ∫⁻ z in s, lawK cs as z t * lawK cs bs z u ∂(PE.map (evalV cs)) := by
  classical
  simp only [condIndepSplit, Bool.and_eq_true] at h
  obtain ⟨⟨hAB, hAC⟩, hBC⟩ := h
  have dAB : Disjoint (residKeys cs as) (residKeys cs bs) :=
    disjoint_of_listsDisjoint (fun _ hk => fst_mem_of_residKeys hk)
      (fun _ hk => fst_mem_of_residKeys hk) hAB
  have dCA : Disjoint (keysL cs) (residKeys cs as) :=
    (disjoint_of_listsDisjoint (fun _ hk => fst_mem_of_residKeys hk)
      (fun _ hk => fst_mem_of_keysL hk) hAC).symm
  have dCB : Disjoint (keysL cs) (residKeys cs bs) :=
    (disjoint_of_listsDisjoint (fun _ hk => fst_mem_of_residKeys hk)
      (fun _ hk => fst_mem_of_keysL hk) hBC).symm
  set T := residKeys cs as ∪ residKeys cs bs with hT
  set P : (Key → ℝ) → Key → ℝ := fun ω k => if k ∈ T then ω k else 0 with hP
  have hPm : Measurable P := by
    refine Measurable.of_eval fun k => ?_
    by_cases hk : k ∈ T
    · simp only [hP, hk, if_true]; exact measurable_pi_apply k
    · simp only [hP, hk, if_false]; exact measurable_const
  have hZm := measurable_evalV cs
  have hFA := measurable_evalVH cs as
  have hFB := measurable_evalVH cs bs
  -- `C` is independent of the residual coordinates
  have hind : IndepFun (evalV cs) P PE := by
    refine indepFun_of_disjoint (S := keysL cs) (T := T) ?_ hZm hPm
      (fun ω ω' hω => evalV_congr cs hω) (fun ω ω' hω => ?_)
    · exact Finset.disjoint_union_right.mpr ⟨dCA, dCB⟩
    · funext k; by_cases hk : k ∈ T
      · simp only [hP, hk, if_true]; exact hω k hk
      · simp only [hP, hk, if_false]
  -- the residual parts read only `T`
  have hPA : ∀ z ω, evalVH cs as z (P ω) = evalVH cs as z ω := fun z ω =>
    evalVH_congr cs as z fun k hk => by simp [hP, hT, hk]
  have hPB : ∀ z ω, evalVH cs bs z (P ω) = evalVH cs bs z ω := fun z ω =>
    evalVH_congr cs bs z fun k hk => by simp [hP, hT, hk]
  -- given the hole values, the two residual parts are independent
  have hAB' : ∀ z, PE ({ω | evalVH cs as z ω ∈ t} ∩ {ω | evalVH cs bs z ω ∈ u}) =
      lawK cs as z t * lawK cs bs z u := by
    intro z
    have hi : IndepFun (evalVH cs as z) (evalVH cs bs z) PE :=
      indepFun_of_disjoint (S := residKeys cs as) (T := residKeys cs bs) dAB
        (hFA.comp measurable_prodMk_left) (hFB.comp measurable_prodMk_left)
        (fun ω ω' hω => evalVH_congr cs as z hω) (fun ω ω' hω => evalVH_congr cs bs z hω)
    rw [lawK_apply cs as z ht, lawK_apply cs bs z hu]
    exact hi.measure_inter_preimage_eq_mul t u ht hu
  set E : Set ((ℕ → ℝ) × (Key → ℝ)) :=
    {p | p.1 ∈ s ∧ evalVH cs as p.1 p.2 ∈ t ∧ evalVH cs bs p.1 p.2 ∈ u} with hE
  have hEm : MeasurableSet E :=
    (measurable_fst hs).inter ((hFA ht).inter (hFB hu))
  have hlhs : jointCAB as bs cs (s ×ˢ t ×ˢ u) = (PE.map fun ω => (evalV cs ω, P ω)) E := by
    rw [jointCAB, Measure.map_apply (hZm.prodMk ((measurable_evalV as).prodMk
      (measurable_evalV bs))) (hs.prod (ht.prod hu)), Measure.map_apply (hZm.prodMk hPm) hEm]
    congr 1
    ext ω
    simp only [Set.mem_preimage, Set.mem_prod, hE, Set.mem_setOf_eq, hPA, hPB,
      ← evalV_eq_evalVH]
  rw [hlhs, (indepFun_iff_map_prod_eq_prod_map_map hZm.aemeasurable hPm.aemeasurable).1 hind,
    Measure.prod_apply hEm, ← lintegral_indicator hs]
  refine lintegral_congr fun z => ?_
  rw [Measure.map_apply hPm (measurable_prodMk_left hEm)]
  by_cases hz : z ∈ s
  · rw [Set.indicator_of_mem hz, ← hAB' z]
    congr 1
    ext ω
    simp [hE, hz, hPA, hPB]
  · rw [Set.indicator_of_notMem hz]
    convert measure_empty (μ := PE)
    ext ω
    simp [hE, hz]

/-- `law(C, A, B) = (id × (κ × η)) ∘ law(C)`. -/
theorem jointCAB_eq (h : condIndepSplit as bs cs = true) :
    jointCAB as bs cs =
      (Kernel.id ×ₖ (lawK cs as ×ₖ lawK cs bs)) ∘ₘ PE.map (evalV cs) := by
  refine Measure.ext_prod₃_iff.2 fun {s t u} hs ht hu => ?_
  rw [jointCAB_rect h hs ht hu, Measure.bind_apply (hs.prod (ht.prod hu)) (Kernel.aemeasurable _),
    ← lintegral_indicator hs]
  refine lintegral_congr fun z => ?_
  rw [Kernel.prod_apply_prod, Kernel.prod_apply_prod, Kernel.id_apply,
    Measure.dirac_apply' _ hs]
  by_cases hz : z ∈ s <;> simp [hz]

lemma jointCAB_map_fst : (jointCAB as bs cs).map Prod.fst = PE.map (evalV cs) := by
  rw [jointCAB, Measure.map_map measurable_fst ((measurable_evalV cs).prodMk
    ((measurable_evalV as).prodMk (measurable_evalV bs)))]
  rfl

/-- The conditional law of `A` given `C` is `κ`. -/
lemma jointCAB_map_CA (h : condIndepSplit as bs cs = true) :
    (jointCAB as bs cs).map (fun p => (p.1, p.2.1)) =
      (jointCAB as bs cs).map Prod.fst ⊗ₘ lawK cs as := by
  rw [jointCAB_map_fst]
  refine Measure.ext_prod_iff.2 fun {s t} hs ht => ?_
  rw [Measure.map_apply (by fun_prop) (hs.prod ht), Measure.compProd_apply_prod hs ht]
  have : (fun p : (ℕ → ℝ) × (ℕ → ℝ) × (ℕ → ℝ) => (p.1, p.2.1)) ⁻¹' (s ×ˢ t) =
      s ×ˢ t ×ˢ Set.univ := by ext p; simp
  rw [this, jointCAB_rect h hs ht MeasurableSet.univ]
  simp

/-- The conditional law of `B` given `C` is `η`. -/
lemma jointCAB_map_CB (h : condIndepSplit as bs cs = true) :
    (jointCAB as bs cs).map (fun p => (p.1, p.2.2)) =
      (jointCAB as bs cs).map Prod.fst ⊗ₘ lawK cs bs := by
  rw [jointCAB_map_fst]
  refine Measure.ext_prod_iff.2 fun {s u} hs hu => ?_
  rw [Measure.map_apply (by fun_prop) (hs.prod hu), Measure.compProd_apply_prod hs hu]
  have : (fun p : (ℕ → ℝ) × (ℕ → ℝ) × (ℕ → ℝ) => (p.1, p.2.2)) ⁻¹' (s ×ˢ u) =
      s ×ˢ Set.univ ×ˢ u := by ext p; simp
  rw [this, jointCAB_rect h hs MeasurableSet.univ hu]
  simp

/-- **Soundness of the `condIndep` rule**: Mathlib's `A ⟂ᵢ[C] B` for the joint law. -/
theorem condIndep_of_split (as bs cs : List Expr) (h : condIndepSplit as bs cs = true) :
    ExprCondIndep as bs cs := by
  set μ := jointCAB as bs cs with hμ
  have hA : condDistrib (fun p : (ℕ → ℝ) × (ℕ → ℝ) × (ℕ → ℝ) => p.2.1) Prod.fst μ
      =ᵐ[μ.map Prod.fst] lawK cs as :=
    condDistrib_ae_eq_of_measure_eq_compProd measurable_fst.aemeasurable (by fun_prop)
      (jointCAB_map_CA h)
  have hB : condDistrib (fun p : (ℕ → ℝ) × (ℕ → ℝ) × (ℕ → ℝ) => p.2.2) Prod.fst μ
      =ᵐ[μ.map Prod.fst] lawK cs bs :=
    condDistrib_ae_eq_of_measure_eq_compProd measurable_fst.aemeasurable (by fun_prop)
      (jointCAB_map_CB h)
  rw [ExprCondIndep, condIndepFun_iff_map_prod_eq_prod_condDistrib_prod_condDistrib
    (by fun_prop) (by fun_prop) measurable_fst]
  have hid : μ.map (fun p : (ℕ → ℝ) × (ℕ → ℝ) × (ℕ → ℝ) => (p.1, p.2.1, p.2.2)) = μ :=
    Measure.map_id
  rw [hid]
  calc μ = (Kernel.id ×ₖ (lawK cs as ×ₖ lawK cs bs)) ∘ₘ μ.map Prod.fst := by
        rw [jointCAB_map_fst]; exact jointCAB_eq h
    _ = _ := by
        refine Measure.comp_congr ?_
        filter_upwards [hA, hB] with z h1 h2
        rw [Kernel.prod_apply, Kernel.prod_apply, Kernel.prod_apply, Kernel.prod_apply, h1, h2]

end Factor

-- ---------------------------------------------------------------------------
-- Independence from the conditioning values
-- ---------------------------------------------------------------------------

lemma keys_disjoint_keysL {a : Expr} {cs : List Expr} (h : a.indepOfCs cs = true) :
    Disjoint (keys a) (keysL cs) :=
  disjoint_of_listsDisjoint
    (fun k hk => by
      have hk' : k ∈ a.drawDecls := by simpa [keys] using hk
      rw [drawIds_eq_map]; exact List.mem_map_of_mem hk')
    (fun _ hk => fst_mem_of_keysL hk) h

/-- An expression that reads no draw of `cs` is independent of the values of `cs`. -/
lemma indepFun_evalE_evalV {a : Expr} {cs : List Expr} (h : a.indepOfCs cs = true) :
    IndepFun (evalE a) (evalV cs) PE :=
  indepFun_of_disjoint (keys_disjoint_keysL h) (measurable_evalE a) (measurable_evalV cs)
    (fun _ _ hω => evalE_congr a hω) (fun _ _ hω => evalV_congr cs hω)

-- ---------------------------------------------------------------------------
-- Refutation of `A ⊥ B | C`
-- ---------------------------------------------------------------------------

/-- A non-degenerate expression in both `as` and `bs` that is independent of `C` refutes
`A ⊥ B | C`: conditionally on `C` it would be independent of itself, and since its conditional
law given `C` is its law, it would be independent of itself outright, hence a.s. constant. -/
theorem not_condIndep_shared (as bs cs : List Expr) (a : Expr) (ha : a ∈ as) (hb : a ∈ bs)
    (hi : a.indepOfCs cs = true) (hnd : ExprNonDegenerate a) : ¬ ExprCondIndep as bs cs := by
  intro hci
  obtain ⟨i, hil, hia⟩ := List.getElem_of_mem ha
  obtain ⟨j, hjl, hjb⟩ := List.getElem_of_mem hb
  set μ := jointCAB as bs cs with hμ
  set X : (ℕ → ℝ) × (ℕ → ℝ) × (ℕ → ℝ) → ℝ := fun p => p.2.1 i with hX
  set Y : (ℕ → ℝ) × (ℕ → ℝ) × (ℕ → ℝ) → ℝ := fun p => p.2.2 j with hY
  have hXm : Measurable X := (measurable_pi_apply i).comp (measurable_fst.comp measurable_snd)
  have hYm : Measurable Y := (measurable_pi_apply j).comp (measurable_snd.comp measurable_snd)
  have hΦ : Measurable fun ω => (evalV cs ω, evalV as ω, evalV bs ω) :=
    (measurable_evalV cs).prodMk ((measurable_evalV as).prodMk (measurable_evalV bs))
  have hvA : ∀ ω, evalV as ω i = evalE a ω := fun ω => by
    simp only [evalV, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hil, Option.getD_some,
      hia]
  have hvB : ∀ ω, evalV bs ω j = evalE a ω := fun ω => by
    simp only [evalV, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjl, Option.getD_some,
      hjb]
  set ν := PE.map (evalE a) with hν
  set μC := PE.map (evalV cs) with hμC
  have hfst : μ.map Prod.fst = μC := by
    rw [hμ, jointCAB, Measure.map_map measurable_fst hΦ]; rfl
  have hCa : PE.map (fun ω => (evalV cs ω, evalE a ω)) = μC.prod ν :=
    (indepFun_iff_map_prod_eq_prod_map_map (measurable_evalV cs).aemeasurable
      (measurable_evalE a).aemeasurable).1 (indepFun_evalE_evalV hi).symm
  -- the conditional laws of `A_i` and `B_j` given `C` are the law `ν` of `a`
  have hCX : μ.map (fun p => (p.1, X p)) = μ.map Prod.fst ⊗ₘ Kernel.const _ ν := by
    rw [Measure.compProd_const, hfst, ← hCa, hμ, jointCAB, Measure.map_map (by fun_prop) hΦ]
    congr 1; funext ω; simp [hX, hvA]
  have hCY : μ.map (fun p => (p.1, Y p)) = μ.map Prod.fst ⊗ₘ Kernel.const _ ν := by
    rw [Measure.compProd_const, hfst, ← hCa, hμ, jointCAB, Measure.map_map (by fun_prop) hΦ]
    congr 1; funext ω; simp [hY, hvB]
  have hcdX : condDistrib X Prod.fst μ =ᵐ[μ.map Prod.fst] Kernel.const _ ν :=
    condDistrib_ae_eq_of_measure_eq_compProd measurable_fst.aemeasurable hXm.aemeasurable hCX
  have hcdY : condDistrib Y Prod.fst μ =ᵐ[μ.map Prod.fst] Kernel.const _ ν :=
    condDistrib_ae_eq_of_measure_eq_compProd measurable_fst.aemeasurable hYm.aemeasurable hCY
  -- conditional independence of `A_i` and `B_j` given `C`
  have h3 := (condIndepFun_iff_map_prod_eq_prod_condDistrib_prod_condDistrib (f := X) (g := Y)
    hXm hYm measurable_fst).1 (hci.comp (measurable_pi_apply i) (measurable_pi_apply j))
  have h4 : μ.map (fun p => (p.1, X p, Y p)) = μC.prod (ν.prod ν) := by
    rw [h3]
    have hk : (Kernel.id ×ₖ (condDistrib X Prod.fst μ ×ₖ condDistrib Y Prod.fst μ)) ∘ₘ
        μ.map Prod.fst = (Kernel.id ×ₖ (Kernel.const _ ν ×ₖ Kernel.const _ ν)) ∘ₘ μ.map Prod.fst := by
      refine Measure.comp_congr ?_
      filter_upwards [hcdX, hcdY] with z h1 h2
      rw [Kernel.prod_apply, Kernel.prod_apply, Kernel.prod_apply, Kernel.prod_apply, h1, h2]
    rw [hk, Kernel.prod_const, ← Measure.compProd_eq_comp_prod, Measure.compProd_const, hfst]
  -- hence `a` is independent of itself
  have h5 : PE.map (fun ω => (evalE a ω, evalE a ω)) = ν.prod ν := by
    have hsnd : PE.map (fun ω => (evalE a ω, evalE a ω)) =
        (μ.map (fun p => (p.1, X p, Y p))).map Prod.snd := by
      rw [Measure.map_map measurable_snd (by fun_prop), hμ, jointCAB,
        Measure.map_map (by fun_prop) hΦ]
      congr 1; funext ω; simp [hX, hY, hvA, hvB]
    rw [hsnd, h4]
    exact Measure.snd_prod
  have hself : IndepFun (evalE a) (evalE a) PE :=
    (indepFun_iff_map_prod_eq_prod_map_map (measurable_evalE a).aemeasurable
      (measurable_evalE a).aemeasurable).2 h5
  obtain ⟨c, hc⟩ := ae_eq_const_of_indepFun_self (measurable_evalE a) hself
  exact hnd c hc

-- ---------------------------------------------------------------------------
-- Mean independence `E[e | C] = m`
-- ---------------------------------------------------------------------------

theorem not_meanIndep_of_ne (e : Expr) (cs : List Expr) (m m' : ℚ) (h : ExprMeanIndep e cs m)
    (hne : m ≠ m') : ¬ ExprMeanIndep e cs m' := by
  rintro ⟨_, h2⟩
  obtain ⟨ω, hω⟩ := (h.2.symm.trans h2).exists
  simp only at hω
  exact hne (by exact_mod_cast hω)

/-- An expression independent of `C` has `E[e | C] = E[e]`. -/
theorem meanIndep_of_indep (e : Expr) (cs : List Expr) (m : ℚ) (hi : e.indepOfCs cs = true)
    (hm : ExprHasMean e m) : ExprMeanIndep e cs m := by
  refine ⟨hm.1, ?_⟩
  refine (condExp_indep_eq (measurable_evalE e).comap_le (measurable_evalV cs).comap_le
    (comap_measurable (evalE e)).stronglyMeasurable
    ((IndepFun_iff_Indep _ _ _).1 (indepFun_evalE_evalV hi))).trans ?_
  rw [hm.2]

theorem meanIndep_add (e1 e2 : Expr) (cs : List Expr) (a b : ℚ) (h1 : ExprMeanIndep e1 cs a)
    (h2 : ExprMeanIndep e2 cs b) : ExprMeanIndep (.add e1 e2) cs (a + b) := by
  have he : evalE (.add e1 e2) = evalE e1 + evalE e2 := by funext ω; rfl
  refine ⟨?_, ?_⟩
  · rw [he]; exact h1.1.add h2.1
  · rw [he]
    filter_upwards [condExp_add h1.1 h2.1 (MeasurableSpace.comap (evalV cs) inferInstance), h1.2,
      h2.2] with ω hω h1' h2'
    rw [hω, Pi.add_apply, h1', h2']; push_cast; ring

theorem meanIndep_scale (c : ℚ) (e : Expr) (cs : List Expr) (a : ℚ) (h : ExprMeanIndep e cs a) :
    ExprMeanIndep (.scale c e) cs (c * a) := by
  have he : evalE (.scale c e) = (c : ℝ) • evalE e := by funext ω; simp [evalE, smul_eq_mul]
  refine ⟨?_, ?_⟩
  · rw [he]; exact h.1.smul (c : ℝ)
  · rw [he]
    filter_upwards [condExp_smul (c : ℝ) (evalE e) (MeasurableSpace.comap (evalV cs) inferInstance),
      h.2] with ω h1 h2
    rw [h1, Pi.smul_apply, h2, smul_eq_mul]; push_cast; ring

theorem meanIndep_mul_comm (h u : Expr) (cs : List Expr) (m : ℚ)
    (H : ExprMeanIndep (.mul h u) cs m) : ExprMeanIndep (.mul u h) cs m := by
  have he : evalE (.mul u h) = evalE (.mul h u) := by funext ω; simp only [evalE]; ring
  unfold ExprMeanIndep; rw [he]; exact H

/-- `E[h(C) u | C] = h(C) E[u] = 0` for `u` independent of `C` with mean `0`. -/
theorem meanIndep_mul (h u : Expr) (cs : List Expr) (hres : (h.residDecls cs).isEmpty = true)
    (hi : u.indepOfCs cs = true) (hu0 : ExprHasMean u 0) (hh1 : ExprInLp h 1)
    (hu1 : ExprInLp u 1) : ExprMeanIndep (.mul h u) cs 0 := by
  set G : (ℕ → ℝ) → ℝ := fun z => evalH cs z h (fun _ => 0) with hG
  have hGm : Measurable G := (measurable_evalH cs h).comp (measurable_id.prodMk measurable_const)
  -- `h` is a function of the values of `cs`
  have hhG : evalE h = G ∘ evalV cs := by
    funext ω
    rw [Function.comp_apply, ← evalH_evalV cs ω h]
    apply evalH_congr
    intro k hk
    rw [List.isEmpty_iff.mp hres] at hk
    simp at hk
  have hind := indepFun_evalE_evalV hi
  have hL1 : ∀ e : Expr, ExprInLp e 1 → Integrable (evalE e) PE := fun e he => by
    unfold ExprInLp at he
    rw [show ENNReal.ofReal ((1 : ℚ) : ℝ) = 1 by simp] at he
    exact memLp_one_iff_integrable.1 he
  have hint_h := hL1 h hh1
  have hint_u := hL1 u hu1
  have hindhu : IndepFun (evalE h) (evalE u) PE := by
    rw [hhG]; exact hind.symm.comp hGm measurable_id
  have hprod : Integrable (evalE h * evalE u) PE := hindhu.integrable_mul hint_h hint_u
  have hsm : StronglyMeasurable[MeasurableSpace.comap (evalV cs) inferInstance] (evalE h) := by
    rw [hhG]; exact (hGm.comp (comap_measurable (evalV cs))).stronglyMeasurable
  have hu_ce := condExp_indep_eq (measurable_evalE u).comap_le (measurable_evalV cs).comap_le
    (comap_measurable (evalE u)).stronglyMeasurable ((IndepFun_iff_Indep _ _ _).1 hind)
  have he : evalE (.mul h u) = evalE h * evalE u := by funext ω; rfl
  refine ⟨by rw [he]; exact hprod, ?_⟩
  rw [he]
  filter_upwards [condExp_mul_of_stronglyMeasurable_left hsm hprod hint_u, hu_ce] with ω h1 h2
  rw [h1, Pi.mul_apply, h2, hu0.2]
  simp


-- ---------------------------------------------------------------------------
-- Refutation of `A ⊥ B | C` by a covariance witness
-- ---------------------------------------------------------------------------

lemma residDecls_const_zero (cs : List Expr) : ((Expr.const 0).residDecls cs).isEmpty = true := by
  simp [Expr.residDecls]

lemma indepOfCs_const_zero (cs : List Expr) : (Expr.const 0).indepOfCs cs = true := by
  simp [Expr.indepOfCs, listsDisjoint, Expr.drawIds, Expr.drawIdsAcc]

lemma residDecls_add_isEmpty {cs : List Expr} {h1 h2 : Expr}
    (e1 : (h1.residDecls cs).isEmpty = true) (e2 : (h2.residDecls cs).isEmpty = true) :
    ((Expr.add h1 h2).residDecls cs).isEmpty = true := by
  simp only [Expr.residDecls]
  split_ifs
  · rfl
  · simp only [List.isEmpty_iff] at e1 e2 ⊢
    simp [e1, e2]

lemma indepOfCs_add {cs : List Expr} {x1 x2 : Expr} (e1 : x1.indepOfCs cs = true)
    (e2 : x2.indepOfCs cs = true) : (Expr.add x1 x2).indepOfCs cs = true := by
  simp only [Expr.indepOfCs, listsDisjoint, drawIds_eq_map, Expr.drawDecls, List.map_append,
    List.all_append, Bool.and_eq_true] at e1 e2 ⊢
  exact ⟨e1, e2⟩

/-- `splitAdd` splits `e = h + x` with `h` a function of the values of `cs` and `x` independent of
them. -/
theorem splitAdd_spec (cs : List Expr) : ∀ e h x, splitAdd cs e = some (h, x) →
    (∀ ω, evalE e ω = evalE h ω + evalE x ω) ∧ (h.residDecls cs).isEmpty = true ∧
      x.indepOfCs cs = true := by
  have base : ∀ e h x, (if (e.residDecls cs).isEmpty = true then some (e, Expr.const 0)
      else if e.indepOfCs cs = true then some (Expr.const 0, e) else none) = some (h, x) →
      (∀ ω, evalE e ω = evalE h ω + evalE x ω) ∧ (h.residDecls cs).isEmpty = true ∧
        x.indepOfCs cs = true := by
    intro e h x hs
    split_ifs at hs with h1 h2
    · cases hs; exact ⟨fun ω => by simp [evalE], h1, indepOfCs_const_zero cs⟩
    · cases hs; exact ⟨fun ω => by simp [evalE], residDecls_const_zero cs, h2⟩
  intro e
  induction e with
  | add e1 e2 ih1 ih2 =>
    intro h x hs
    simp only [splitAdd] at hs
    by_cases h1 : ((Expr.add e1 e2).residDecls cs).isEmpty = true
    · rw [if_pos h1] at hs
      cases hs; exact ⟨fun ω => by simp [evalE], h1, indepOfCs_const_zero cs⟩
    · rw [if_neg h1] at hs
      by_cases h2 : (Expr.add e1 e2).indepOfCs cs = true
      · rw [if_pos h2] at hs
        cases hs; exact ⟨fun ω => by simp [evalE], residDecls_const_zero cs, h2⟩
      · rw [if_neg h2] at hs
        cases hs1 : splitAdd cs e1 with
        | none => simp [hs1] at hs
        | some p1 =>
          cases hs2 : splitAdd cs e2 with
          | none => simp [hs1, hs2] at hs
          | some p2 =>
            obtain ⟨h1', x1⟩ := p1
            obtain ⟨h2', x2⟩ := p2
            simp only [hs1, hs2, Option.some.injEq, Prod.mk.injEq] at hs
            obtain ⟨rfl, rfl⟩ := hs
            obtain ⟨q1, r1, i1⟩ := ih1 _ _ hs1
            obtain ⟨q2, r2, i2⟩ := ih2 _ _ hs2
            refine ⟨fun ω => ?_, residDecls_add_isEmpty r1 r2, indepOfCs_add i1 i2⟩
            simp only [evalE, q1, q2]; ring
  | draw id d => intro h x hs; exact base _ h x hs
  | const c => intro h x hs; exact base _ h x hs
  | scale c e _ => intro h x hs; exact base _ h x hs
  | mul e1 e2 _ _ => intro h x hs; exact base _ h x hs
  | logistic e _ => intro h x hs; exact base _ h x hs
  | clip e a b _ => intro h x hs; exact base _ h x hs
  | tanh e _ => intro h x hs; exact base _ h x hs
  | exp e _ => intro h x hs; exact base _ h x hs
  | sqrtScale c e _ => intro h x hs; exact base _ h x hs
  | abs e _ => intro h x hs; exact base _ h x hs
  | ncdf e _ => intro h x hs; exact base _ h x hs
  | sin e _ => intro h x hs; exact base _ h x hs
  | ind e c _ => intro h x hs; exact base _ h x hs
  | center e _ => intro h x hs; exact base _ h x hs

/-- An expression without residual draws is a measurable function of the values of `cs`. -/
lemma exists_comp_of_resid {h : Expr} {cs : List Expr} (hres : (h.residDecls cs).isEmpty = true) :
    ∃ G : (ℕ → ℝ) → ℝ, Measurable G ∧ ∀ ω, evalE h ω = G (evalV cs ω) := by
  refine ⟨fun z => evalH cs z h (fun _ => 0),
    (measurable_evalH cs h).comp (measurable_id.prodMk measurable_const), fun ω => ?_⟩
  rw [← evalH_evalV cs ω h]
  apply evalH_congr
  intro k hk
  rw [List.isEmpty_iff.mp hres] at hk
  simp at hk

/-- `z ↦ ν` shifted by `G z`. -/
noncomputable def shK (G : (ℕ → ℝ) → ℝ) (ν : Measure ℝ) : Kernel (ℕ → ℝ) ℝ :=
  (Kernel.id ×ₖ Kernel.const (ℕ → ℝ) ν).map fun p => G p.1 + p.2

lemma measurable_shift {G : (ℕ → ℝ) → ℝ} (hG : Measurable G) :
    Measurable fun p : (ℕ → ℝ) × ℝ => G p.1 + p.2 :=
  (hG.comp measurable_fst).add measurable_snd

lemma shK_markov {G : (ℕ → ℝ) → ℝ} (hG : Measurable G) (ν : Measure ℝ) [IsProbabilityMeasure ν] :
    IsMarkovKernel (shK G ν) :=
  Kernel.IsMarkovKernel.map _ (measurable_shift hG)

lemma shK_apply {G : (ℕ → ℝ) → ℝ} (hG : Measurable G) (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (z : ℕ → ℝ) {t : Set ℝ} (ht : MeasurableSet t) : shK G ν z t = ν {x | G z + x ∈ t} := by
  rw [shK, Kernel.map_apply' _ (measurable_shift hG) _ ht, Kernel.prod_apply, Kernel.id_apply,
    Kernel.const_apply, Measure.dirac_prod,
    Measure.map_apply measurable_prodMk_left ((measurable_shift hG) ht)]
  rfl

/-- If `x` is independent of `C`, then `law(C, G(C) + x) = law(C) ⊗ (law x shifted by G)`. -/
lemma map_C_split {cs : List Expr} {x : Expr} {G : (ℕ → ℝ) → ℝ} (hG : Measurable G)
    (hx : x.indepOfCs cs = true) :
    PE.map (fun ω => (evalV cs ω, G (evalV cs ω) + evalE x ω)) =
      PE.map (evalV cs) ⊗ₘ shK G (PE.map (evalE x)) := by
  haveI := shK_markov hG (PE.map (evalE x))
  have hCx : PE.map (fun ω => (evalV cs ω, evalE x ω)) =
      (PE.map (evalV cs)).prod (PE.map (evalE x)) :=
    (indepFun_iff_map_prod_eq_prod_map_map (measurable_evalV cs).aemeasurable
      (measurable_evalE x).aemeasurable).1 (indepFun_evalE_evalV hx).symm
  refine Measure.ext_prod_iff.2 fun {s t} hs ht => ?_
  rw [Measure.compProd_apply_prod hs ht]
  have hE : MeasurableSet {p : (ℕ → ℝ) × ℝ | p.1 ∈ s ∧ G p.1 + p.2 ∈ t} :=
    (measurable_fst hs).inter ((measurable_shift hG) ht)
  have hmap : PE.map (fun ω => (evalV cs ω, G (evalV cs ω) + evalE x ω)) (s ×ˢ t) =
      PE.map (fun ω => (evalV cs ω, evalE x ω)) {p | p.1 ∈ s ∧ G p.1 + p.2 ∈ t} := by
    have hm : Measurable fun ω => (evalV cs ω, G (evalV cs ω) + evalE x ω) :=
      (measurable_evalV cs).prodMk ((hG.comp (measurable_evalV cs)).add (measurable_evalE x))
    rw [Measure.map_apply hm (hs.prod ht),
      Measure.map_apply ((measurable_evalV cs).prodMk (measurable_evalE x)) hE]
    rfl
  rw [hmap, hCx, Measure.prod_apply hE, ← lintegral_indicator hs]
  refine lintegral_congr fun z => ?_
  by_cases hz : z ∈ s
  · rw [Set.indicator_of_mem hz, shK_apply hG _ z ht]
    congr 1
    ext y
    simp [hz]
  · rw [Set.indicator_of_notMem hz]
    convert measure_empty (μ := PE.map (evalE x))
    ext y
    simp [hz]

lemma memLp_coord_two {k : Key} (hwf : k.2.wellFormed = true) {m : ℚ}
    (hm : k.2.secondMoment = some m) : MemLp (fun ω : Key → ℝ => ω k) 2 PE := by
  have hlaw : PE.map (fun ω : Key → ℝ => ω k) = k.2.law := by
    rw [map_eval_PE, pLaw_of_wellFormed hwf]
  have h2 : MemLp (id : ℝ → ℝ) 2 k.2.law := by
    rw [memLp_two_iff_integrable_sq aestronglyMeasurable_id]
    simpa [pow_two] using (Dist.lawHasSecondMean k.2 hm).1
  rw [← hlaw] at h2
  simpa using (memLp_map_measure_iff aestronglyMeasurable_id
    (measurable_pi_apply k).aemeasurable).1 h2

lemma variance_coord_pos {k : Key} (hnd : k.2.nonDegenerate = true)
    (h2 : MemLp (fun ω : Key → ℝ => ω k) 2 PE) : 0 < variance (fun ω : Key → ℝ => ω k) PE := by
  rcases (variance_nonneg (fun ω : Key → ℝ => ω k) PE).lt_or_eq with h | h
  · exact h
  · exfalso
    have hae := ae_eq_integral_of_variance_eq_zero h2 h.symm
    have hlaw : PE.map (fun ω : Key → ℝ => ω k) = k.2.law := by
      rw [map_eval_PE, pLaw_of_wellFormed (Dist.wellFormed_of_nonDegenerate hnd)]
    apply Dist.lawNonDegenerate k.2 hnd (∫ ω, ω k ∂PE)
    rw [← hlaw]
    exact (ae_map_iff (measurable_pi_apply k).aemeasurable
      (measurableSet_singleton (∫ ω, ω k ∂PE))).2 hae

/-- Covariance of two affine expressions in independent coordinates. -/
lemma cov_ratAff (x y : Expr) (hx : x.isRatAff = true) (hy : y.isRatAff = true) (K : Finset Key)
    (hKx : ∀ k ∈ x.drawDecls, k ∈ K) (hKy : ∀ k ∈ y.drawDecls, k ∈ K)
    (hmem : ∀ k ∈ K, MemLp (fun ω : Key → ℝ => ω k) 2 PE) :
    cov[evalE x, evalE y; PE] = ∑ k ∈ K, ((x.affCoef k : ℚ) : ℝ) * ((y.affCoef k : ℚ) : ℝ) *
      variance (fun ω : Key → ℝ => ω k) PE := by
  classical
  have ex : evalE x = fun ω => affC x + ∑ k ∈ K, ((x.affCoef k : ℚ) : ℝ) * ω k :=
    funext (evalE_ratAff x hx K hKx)
  have ey : evalE y = fun ω => affC y + ∑ k ∈ K, ((y.affCoef k : ℚ) : ℝ) * ω k :=
    funext (evalE_ratAff y hy K hKy)
  have hSx : MemLp (fun ω : Key → ℝ => ∑ k ∈ K, ((x.affCoef k : ℚ) : ℝ) * ω k) 2 PE :=
    memLp_finsetSum K fun k hk => (hmem k hk).const_mul _
  have hSy : MemLp (fun ω : Key → ℝ => ∑ k ∈ K, ((y.affCoef k : ℚ) : ℝ) * ω k) 2 PE :=
    memLp_finsetSum K fun k hk => (hmem k hk).const_mul _
  rw [ex, ey, covariance_const_add_left (hSx.integrable one_le_two),
    covariance_const_add_right (hSy.integrable one_le_two),
    covariance_fun_sum_fun_sum' (fun k hk => (hmem k hk).const_mul _)
      (fun k hk => (hmem k hk).const_mul _)]
  have hcov : ∀ k ∈ K, ∀ l ∈ K,
      cov[fun ω : Key → ℝ => ((x.affCoef k : ℚ) : ℝ) * ω k,
        fun ω : Key → ℝ => ((y.affCoef l : ℚ) : ℝ) * ω l; PE] =
      if k = l then ((x.affCoef k : ℚ) : ℝ) * ((y.affCoef k : ℚ) : ℝ) *
        variance (fun ω : Key → ℝ => ω k) PE else 0 := by
    intro k hk l hl
    rw [covariance_const_mul_left, covariance_const_mul_right]
    by_cases hkl : k = l
    · subst hkl
      rw [if_pos rfl, covariance_self (measurable_pi_apply k).aemeasurable]
      ring
    · rw [if_neg hkl, IndepFun.covariance_eq_zero ?_ (hmem k hk) (hmem l hl)]
      · ring
      · exact indepFun_of_disjoint (S := {k}) (T := {l}) (by simpa using hkl)
          (measurable_pi_apply _) (measurable_pi_apply _)
          (fun _ _ h => h k (by simp)) (fun _ _ h => h l (by simp))
  rw [Finset.sum_congr rfl fun k hk => Finset.sum_congr rfl fun l hl => hcov k hk l hl]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [Finset.sum_ite_eq]
  simp [hk]

/-- The covariance witness of `covRefutePair` gives a non-zero covariance of square-integrable
parts. -/
theorem cov_ne_zero_of_witness (x y : Expr) (hx : x.isRatAff = true) (hy : y.isRatAff = true)
    (hl2 : (x.drawDecls ++ y.drawDecls).all (fun k => k.2.secondMoment.isSome) = true)
    (hs : covSignWitness (x.drawDecls ++ y.drawDecls) x y = true) :
    MemLp (evalE x) 2 PE ∧ MemLp (evalE y) 2 PE ∧ cov[evalE x, evalE y; PE] ≠ 0 := by
  classical
  set L := x.drawDecls ++ y.drawDecls with hL
  set K := L.toFinset with hK
  have hKx : ∀ k ∈ x.drawDecls, k ∈ K := fun k hk => List.mem_toFinset.2 (List.mem_append_left _ hk)
  have hKy : ∀ k ∈ y.drawDecls, k ∈ K := fun k hk => List.mem_toFinset.2 (List.mem_append_right _ hk)
  have hnd : ∀ k ∈ K, k.2.nonDegenerate = true := by
    intro k hk
    rcases List.mem_append.1 (List.mem_toFinset.1 hk) with h | h
    exacts [isRatAff_nd x hx k h, isRatAff_nd y hy k h]
  have hmem : ∀ k ∈ K, MemLp (fun ω : Key → ℝ => ω k) 2 PE := by
    intro k hk
    obtain ⟨m, hm⟩ := Option.isSome_iff_exists.1 (List.all_eq_true.1 hl2 k (List.mem_toFinset.1 hk))
    exact memLp_coord_two (Dist.wellFormed_of_nonDegenerate (hnd k hk)) hm
  have hV : ∀ k ∈ K, 0 < variance (fun ω : Key → ℝ => ω k) PE :=
    fun k hk => variance_coord_pos (hnd k hk) (hmem k hk)
  have hX2 : MemLp (evalE x) 2 PE := by
    rw [funext (evalE_ratAff x hx K hKx)]
    exact (memLp_const _).add (memLp_finsetSum K fun k hk => (hmem k hk).const_mul _)
  have hY2 : MemLp (evalE y) 2 PE := by
    rw [funext (evalE_ratAff y hy K hKy)]
    exact (memLp_const _).add (memLp_finsetSum K fun k hk => (hmem k hk).const_mul _)
  refine ⟨hX2, hY2, ?_⟩
  rw [cov_ratAff x y hx hy K hKx hKy hmem]
  simp only [covSignWitness, Bool.or_eq_true, Bool.and_eq_true, List.all_map, List.any_map,
    List.all_eq_true, List.any_eq_true, Function.comp_apply, decide_eq_true_eq] at hs
  rcases hs with ⟨hall, k, hk, hpos⟩ | ⟨hall, k, hk, hneg⟩
  · refine ne_of_gt (Finset.sum_pos' (fun k' hk' => ?_) ⟨k, List.mem_toFinset.2 hk, ?_⟩)
    · have h0 : (0 : ℝ) ≤ ((x.affCoef k' : ℚ) : ℝ) * ((y.affCoef k' : ℚ) : ℝ) := by
        exact_mod_cast hall k' (List.mem_toFinset.1 hk')
      exact mul_nonneg h0 (hV k' hk').le
    · have h0 : (0 : ℝ) < ((x.affCoef k : ℚ) : ℝ) * ((y.affCoef k : ℚ) : ℝ) := by
        exact_mod_cast hpos
      exact mul_pos h0 (hV k (List.mem_toFinset.2 hk))
  · have hneg' : 0 < ∑ k ∈ K, -(((x.affCoef k : ℚ) : ℝ) * ((y.affCoef k : ℚ) : ℝ) *
        variance (fun ω : Key → ℝ => ω k) PE) := by
      refine Finset.sum_pos' (fun k' hk' => ?_) ⟨k, List.mem_toFinset.2 hk, ?_⟩
      · have h0 : ((x.affCoef k' : ℚ) : ℝ) * ((y.affCoef k' : ℚ) : ℝ) ≤ 0 := by
          exact_mod_cast hall k' (List.mem_toFinset.1 hk')
        exact neg_nonneg.2 (mul_nonpos_of_nonpos_of_nonneg h0 (hV k' hk').le)
      · have h0 : ((x.affCoef k : ℚ) : ℝ) * ((y.affCoef k : ℚ) : ℝ) < 0 := by
          exact_mod_cast hneg
        exact neg_pos.2 (mul_neg_of_neg_of_pos h0 (hV k (List.mem_toFinset.2 hk)))
    rw [Finset.sum_neg_distrib] at hneg'
    exact ne_of_lt (neg_pos.1 hneg')

/-- **Refutation by covariance.** If `a ∈ as` and `b ∈ bs` split as `a = h_a(C) + x`,
`b = h_b(C) + y` with `x, y` independent of `C`, then `A ⊥ B | C` makes `x ⊥ y`; a non-zero
covariance of `x` and `y` refutes it. -/
theorem not_condIndep_cov (as bs cs : List Expr) (a b : Expr) (ha : a ∈ as) (hb : b ∈ bs)
    (hw : covRefutePair cs a b = true) : ¬ ExprCondIndep as bs cs := by
  intro hci
  unfold covRefutePair at hw
  cases hsa : splitAdd cs a with
  | none => simp [hsa] at hw
  | some pa =>
  cases hsb : splitAdd cs b with
  | none => simp [hsa, hsb] at hw
  | some pb =>
  obtain ⟨ha', x⟩ := pa
  obtain ⟨hb', y⟩ := pb
  simp only [hsa, hsb, Bool.and_eq_true] at hw
  obtain ⟨⟨⟨hxa, hya⟩, hl2⟩, hsign⟩ := hw
  obtain ⟨hea, hra, hxi⟩ := splitAdd_spec cs a _ _ hsa
  obtain ⟨heb, hrb, hyi⟩ := splitAdd_spec cs b _ _ hsb
  obtain ⟨Ga, hGa, hGa'⟩ := exists_comp_of_resid hra
  obtain ⟨Gb, hGb, hGb'⟩ := exists_comp_of_resid hrb
  obtain ⟨hx2, hy2, hcov⟩ := cov_ne_zero_of_witness x y hxa hya hl2 hsign
  obtain ⟨i, hil, hia⟩ := List.getElem_of_mem ha
  obtain ⟨j, hjl, hjb⟩ := List.getElem_of_mem hb
  set μ := jointCAB as bs cs with hμ
  set X : (ℕ → ℝ) × (ℕ → ℝ) × (ℕ → ℝ) → ℝ := fun p => p.2.1 i with hX
  set Y : (ℕ → ℝ) × (ℕ → ℝ) × (ℕ → ℝ) → ℝ := fun p => p.2.2 j with hY
  have hXm : Measurable X := (measurable_pi_apply i).comp (measurable_fst.comp measurable_snd)
  have hYm : Measurable Y := (measurable_pi_apply j).comp (measurable_snd.comp measurable_snd)
  have hΦ : Measurable fun ω => (evalV cs ω, evalV as ω, evalV bs ω) :=
    (measurable_evalV cs).prodMk ((measurable_evalV as).prodMk (measurable_evalV bs))
  have hvA : ∀ ω, evalV as ω i = Ga (evalV cs ω) + evalE x ω := fun ω => by
    simp only [evalV, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hil, Option.getD_some,
      hia]
    rw [hea ω, hGa' ω]
  have hvB : ∀ ω, evalV bs ω j = Gb (evalV cs ω) + evalE y ω := fun ω => by
    simp only [evalV, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjl, Option.getD_some,
      hjb]
    rw [heb ω, hGb' ω]
  set νx := PE.map (evalE x) with hνx
  set νy := PE.map (evalE y) with hνy
  set μC := PE.map (evalV cs) with hμC
  haveI := shK_markov hGa νx
  haveI := shK_markov hGb νy
  have hfst : μ.map Prod.fst = μC := by
    rw [hμ, jointCAB, Measure.map_map measurable_fst hΦ]; rfl
  have hCX : μ.map (fun p => (p.1, X p)) = μ.map Prod.fst ⊗ₘ shK Ga νx := by
    rw [hfst, ← map_C_split hGa hxi, hμ, jointCAB,
      Measure.map_map (measurable_fst.prodMk hXm) hΦ]
    congr 1; funext ω; simp [hX, hvA]
  have hCY : μ.map (fun p => (p.1, Y p)) = μ.map Prod.fst ⊗ₘ shK Gb νy := by
    rw [hfst, ← map_C_split hGb hyi, hμ, jointCAB,
      Measure.map_map (measurable_fst.prodMk hYm) hΦ]
    congr 1; funext ω; simp [hY, hvB]
  have hcdX : condDistrib X Prod.fst μ =ᵐ[μ.map Prod.fst] shK Ga νx :=
    condDistrib_ae_eq_of_measure_eq_compProd measurable_fst.aemeasurable hXm.aemeasurable hCX
  have hcdY : condDistrib Y Prod.fst μ =ᵐ[μ.map Prod.fst] shK Gb νy :=
    condDistrib_ae_eq_of_measure_eq_compProd measurable_fst.aemeasurable hYm.aemeasurable hCY
  have h3 := (condIndepFun_iff_map_prod_eq_prod_condDistrib_prod_condDistrib (f := X) (g := Y)
    hXm hYm measurable_fst).1 (hci.comp (measurable_pi_apply i) (measurable_pi_apply j))
  have h4 : μ.map (fun p => (p.1, X p, Y p)) =
      (Kernel.id ×ₖ (shK Ga νx ×ₖ shK Gb νy)) ∘ₘ μC := by
    rw [h3, ← hfst]
    refine Measure.comp_congr ?_
    filter_upwards [hcdX, hcdY] with z h1 h2
    rw [Kernel.prod_apply, Kernel.prod_apply, Kernel.prod_apply, Kernel.prod_apply, h1, h2]
  -- removing the functions of `C` leaves `(x, y)`, whose law is then a product
  set F : (ℕ → ℝ) × ℝ × ℝ → ℝ × ℝ := fun q => (q.2.1 - Ga q.1, q.2.2 - Gb q.1) with hF
  have hFm : Measurable F :=
    (measurable_fst.comp measurable_snd).sub (hGa.comp measurable_fst) |>.prodMk
      ((measurable_snd.comp measurable_snd).sub (hGb.comp measurable_fst))
  have h5 : PE.map (fun ω => (evalE x ω, evalE y ω)) = νx.prod νy := by
    have hlhs : PE.map (fun ω => (evalE x ω, evalE y ω)) =
        (μ.map (fun p => (p.1, X p, Y p))).map F := by
      rw [Measure.map_map hFm (measurable_fst.prodMk (hXm.prodMk hYm)), hμ, jointCAB,
        Measure.map_map (hFm.comp (measurable_fst.prodMk (hXm.prodMk hYm))) hΦ]
      congr 1; funext ω; simp [hF, hX, hY, hvA, hvB]
    rw [hlhs, h4]
    refine Measure.ext_prod_iff.2 fun {s t} hs ht => ?_
    rw [Measure.map_apply hFm (hs.prod ht),
      Measure.bind_apply (hFm (hs.prod ht)) (Kernel.aemeasurable _)]
    have hconst : ∀ z, (Kernel.id ×ₖ (shK Ga νx ×ₖ shK Gb νy)) z (F ⁻¹' (s ×ˢ t)) =
        νx s * νy t := by
      intro z
      rw [Kernel.prod_apply, Kernel.id_apply, Measure.dirac_prod,
        Measure.map_apply measurable_prodMk_left (hFm (hs.prod ht)), Kernel.prod_apply]
      have hpre : Prod.mk z ⁻¹' (F ⁻¹' (s ×ˢ t)) = {u | u - Ga z ∈ s} ×ˢ {v | v - Gb z ∈ t} := by
        ext ⟨u, v⟩; simp [hF]
      rw [hpre, Measure.prod_prod,
        shK_apply hGa νx z (t := {u | u - Ga z ∈ s}) ((measurable_id.sub_const (Ga z)) hs),
        shK_apply hGb νy z (t := {v | v - Gb z ∈ t}) ((measurable_id.sub_const (Gb z)) ht)]
      congr 1 <;> congr 1 <;> ext w <;> simp
    simp only [hconst, lintegral_const, measure_univ, mul_one]
    rw [Measure.prod_prod]
  have hind : IndepFun (evalE x) (evalE y) PE :=
    (indepFun_iff_map_prod_eq_prod_map_map (measurable_evalE x).aemeasurable
      (measurable_evalE y).aemeasurable).2 h5
  exact hcov (hind.covariance_eq_zero hx2 hy2)
end DGPType.Model
