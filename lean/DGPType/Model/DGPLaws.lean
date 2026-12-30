import DGPType.Model.Basic

/-!
# DGPType.Model.DGPLaws

Every DGP-level law of `ProbSemantics` (row exchangeability, cluster independence and the
population OLS slope) holds for the concrete row semantics under `PD`
(`DGPType.Model.Basic`).
-/

open MeasureTheory ProbabilityTheory

namespace DGPType.Model

-- ---------------------------------------------------------------------------
-- Generic helpers
-- ---------------------------------------------------------------------------

private lemma measurable_rowVal (D : Design) (g j : ℕ) : Measurable (D.rowVal g j) :=
  ((measurable_evalE _).comp (measurable_env D g j)).prodMk
    ((measurable_evalE _).comp (measurable_env D g j))

/-- The blocks `ω ↦ (ω (g, p))_p` of the coordinates (clusters, or rows) are independent under `PD`. -/
lemma iIndepFun_blocks :
    iIndepFun (fun (g : ℕ) (ω : Ω) (p : ℕ × Key) => ω (g, p)) PD := by
  have hm : ∀ g : ℕ, Measurable (fun (ω : Ω) (p : ℕ × Key) => ω (g, p)) :=
    fun g => Measurable.of_eval fun p => measurable_pi_apply _
  rw [iIndepFun_iff_map_fun_eq_infinitePi_map hm]
  have h1 : PD.map (fun (ω : Ω) (g : ℕ) (p : ℕ × Key) => ω (g, p)) =
      Measure.infinitePi fun g : ℕ => Measure.infinitePi fun p : ℕ × Key => pLaw p.2.2 :=
    Measure.infinitePi_map_curry (fun (_ : ℕ) (p : ℕ × Key) => pLaw p.2.2)
  have h2 : ∀ g : ℕ, PD.map (fun (ω : Ω) (p : ℕ × Key) => ω (g, p)) =
      Measure.infinitePi fun p : ℕ × Key => pLaw p.2.2 := by
    intro g
    have : (fun (ω : Ω) (p : ℕ × Key) => ω (g, p)) =
        (fun f : ℕ → (ℕ × Key → ℝ) => f g) ∘ (fun (ω : Ω) (g : ℕ) (p : ℕ × Key) => ω (g, p)) :=
      rfl
    have hm2 : Measurable (fun (ω : Ω) (g : ℕ) (p : ℕ × Key) => ω (g, p)) :=
      Measurable.of_eval fun g => hm g
    rw [this, ← Measure.map_map (measurable_pi_apply g) hm2, h1, Measure.infinitePi_map_eval]
  rw [h1]
  exact congrArg _ (funext fun g => (h2 g).symm)

/-- Row observables as a function of the cluster block (all coordinates of cluster `g`). -/
private noncomputable def blockRow (D : Design) (j : ℕ) (b : ℕ × Key → ℝ) : ℝ × ℝ :=
  (evalE D.x (fun k => b (D.slot 0 j k).2), evalE D.y (fun k => b (D.slot 0 j k).2))

private lemma measurable_blockRow (D : Design) (j : ℕ) : Measurable (blockRow D j) := by
  have hm : Measurable (fun (b : ℕ × Key → ℝ) (k : Key) => b (D.slot 0 j k).2) :=
    Measurable.of_eval fun k => measurable_pi_apply _
  exact ((measurable_evalE _).comp hm).prodMk ((measurable_evalE _).comp hm)

private lemma slot_eq_of_nil (D : Design) (h : D.globalIds = []) (g j : ℕ) (k : Key) :
    D.slot g j k = (g, (D.slot 0 j k).2) := by
  by_cases hk : k.1 ∈ D.clusterIds <;> simp [Design.slot, h, hk]

private lemma rowVal_eq_blockRow (D : Design) (h : D.globalIds = []) (g j : ℕ) (ω : Ω) :
    D.rowVal g j ω = blockRow D j (fun p => ω (g, p)) := by
  have e : D.env g j ω = fun k => ω (g, (D.slot 0 j k).2) := by
    funext k
    simp only [Design.env, slot_eq_of_nil D h g j]
  simp only [Design.rowVal, blockRow, e]

private lemma clusterIndep_of_nil (D : Design) (h : D.globalIds = []) :
    iIndepFun (fun (g : Fin D.sizes.length) (ω : Ω) (j : Fin (D.sizes.get g)) =>
      D.rowVal g j ω) PD := by
  have hI := iIndepFun_blocks.precomp (g := fun i : Fin D.sizes.length => (i : ℕ))
    Fin.val_injective
  have := hI.comp
    (fun (g : Fin D.sizes.length) (b : ℕ × Key → ℝ) (j : Fin (D.sizes.get g)) =>
      blockRow D j b) (fun g => Measurable.of_eval fun j => measurable_blockRow D j)
  have e : (fun (g : Fin D.sizes.length) (ω : Ω) (j : Fin (D.sizes.get g)) => D.rowVal g j ω) =
      fun g => (fun (b : ℕ × Key → ℝ) (j : Fin (D.sizes.get g)) => blockRow D j b) ∘
        (fun (ω : Ω) (p : ℕ × Key) => ω ((g : ℕ), p)) := by
    funext g ω j
    exact rowVal_eq_blockRow D h g j ω
  rw [e]
  exact this

private lemma rowVal_reindex (D : Design) (h : D.globalIds = []) (f : ℕ → ℕ) (g j : ℕ) (ω : Ω) :
    D.rowVal g j (fun i => ω (f i.1, i.2)) = D.rowVal (f g) j ω := by
  simp only [rowVal_eq_blockRow D h]

private lemma exists_ext_inj {L : ℕ} (τ : Fin L → Fin L) (hτ : Function.Injective τ) :
    ∃ f : ℕ → ℕ, Function.Injective f ∧ ∀ g : Fin L, f g = τ g := by
  refine ⟨fun i => if h : i < L then (τ ⟨i, h⟩ : ℕ) else i, ?_, ?_⟩
  · intro a b hab
    simp only at hab
    by_cases ha : a < L <;> by_cases hb : b < L
    · simp only [ha, hb, ↓reduceDIte] at hab
      have := hτ (Fin.ext hab)
      simpa using this
    · simp only [ha, hb, ↓reduceDIte] at hab
      have := (τ ⟨a, ha⟩).2
      omega
    · simp only [ha, hb, ↓reduceDIte] at hab
      have := (τ ⟨b, hb⟩).2
      omega
    · simp only [ha, hb, ↓reduceDIte] at hab
      exact hab
  · intro g
    simp

/-- Designs whose clusters are singletons without global draws are row exchangeable. -/
private lemma exch_of_singletons (D : Design) (h : D.globalIds = [])
    (h1 : ∀ g : Fin D.sizes.length, D.sizes.get g = 1) (σ : Equiv.Perm D.Row) :
    PD.map (fun ω (r : D.Row) => D.rowVal (σ r).1 (σ r).2 ω) =
      PD.map (fun ω (r : D.Row) => D.rowVal r.1 r.2 ω) := by
  have hval : ∀ r : D.Row, (r.2 : ℕ) = 0 := by
    intro r
    have := r.2.2
    have h1' := h1 r.1
    omega
  have hinj : Function.Injective (fun r : D.Row => r.1) := by
    rintro ⟨g, j⟩ ⟨g', j'⟩ hg
    simp only at hg
    subst hg
    have h0 := hval ⟨g, j⟩
    have h0' := hval ⟨g, j'⟩
    simp only at h0 h0'
    have : j = j' := Fin.ext (by omega)
    subst this
    rfl
  let ι : Fin D.sizes.length → D.Row := fun g => ⟨g, ⟨0, by have := h1 g; omega⟩⟩
  have hι : Function.Injective ι := by
    intro g g' hg
    exact congrArg Sigma.fst hg
  let τ : Fin D.sizes.length → Fin D.sizes.length := fun g => (σ (ι g)).1
  have hτ : Function.Injective τ := hinj.comp (σ.injective.comp hι)
  obtain ⟨f, hfinj, hf⟩ := exists_ext_inj τ hτ
  have hr : ∀ r : D.Row, r = ι r.1 := fun r => hinj rfl
  have hσ1 : ∀ r : D.Row, ((σ r).1 : ℕ) = f (r.1 : ℕ) := by
    intro r
    rw [hf r.1]
    have : σ r = σ (ι r.1) := congrArg σ (hr r)
    exact congrArg (fun s : D.Row => (s.1 : ℕ)) this
  have hσ2 : ∀ r : D.Row, ((σ r).2 : ℕ) = (r.2 : ℕ) := by
    intro r
    rw [hval, hval]
  have hre : PD.map (fun (ω : Ω) (i : ℕ × ℕ × Key) => ω (f i.1, i.2)) = PD := by
    have hinj' : Function.Injective (fun i : ℕ × ℕ × Key => (f i.1, i.2)) := by
      rintro ⟨a, b⟩ ⟨a', b'⟩ hab
      simp only [Prod.mk.injEq] at hab
      rw [hfinj hab.1, hab.2]
    exact Measure.map_infinitePi_infinitePi_of_inj
      (P := fun i : ℕ × ℕ × Key => pLaw i.2.2.2) hinj'
  have hfun : (fun ω (r : D.Row) => D.rowVal (σ r).1 (σ r).2 ω) =
      (fun ω' (r : D.Row) => D.rowVal r.1 r.2 ω') ∘
        (fun (ω : Ω) (i : ℕ × ℕ × Key) => ω (f i.1, i.2)) := by
    funext ω r
    simp only [Function.comp, rowVal_reindex D h, hσ1 r, hσ2 r]
  have hm1 : Measurable (fun (ω : Ω) (i : ℕ × ℕ × Key) => ω (f i.1, i.2)) :=
    Measurable.of_eval fun i => measurable_pi_apply _
  have hm2 : Measurable (fun ω (r : D.Row) => D.rowVal r.1 r.2 ω) :=
    Measurable.of_eval fun r => measurable_rowVal D _ _
  rw [hfun, ← Measure.map_map hm2 hm1, hre]

-- ---------------------------------------------------------------------------
-- Row exchangeability
-- ---------------------------------------------------------------------------

theorem iid_exchangeable (n : ℕ) (e : Expr) (_ : n ≥ 1) (_ : e.wellFormed = true) :
    DgpRowExchangeable (.iid n e) := by
  refine ⟨⟨List.replicate n 1, [], [], e, .const 0⟩, rfl, fun σ => ?_⟩
  exact exch_of_singletons _ rfl (fun g => by simp) σ

theorem constBroadcast_exchangeable (G m : ℕ) (d : Dist) (_ : G ≥ 1) (_ : m ≥ 1)
    (_ : d.wellFormed = true) : DgpRowExchangeable (.constantBroadcast G m d) := by
  refine ⟨⟨List.replicate G m, ["coin"], [], .draw "coin" d, .const 0⟩, rfl, fun σ => ?_⟩
  have e : ∀ (g j : ℕ) (ω : Ω),
      (Design.mk (List.replicate G m) ["coin"] [] (.draw "coin" d) (.const 0)).rowVal g j ω =
        (ω (0, 0, ("coin", d)), ((0 : ℚ) : ℝ)) := by
    intro g j ω
    simp [Design.rowVal, Design.env, Design.slot, evalE]
  simp only [e]

-- ---------------------------------------------------------------------------
-- Cluster independence
-- ---------------------------------------------------------------------------

theorem iid_clusterIndep (n minG : ℕ) (e : Expr) (h : n ≥ minG) (_ : e.wellFormed = true) :
    DgpClusterIndep (.iid n e) minG :=
  ⟨_, rfl, by simpa using h, clusterIndep_of_nil _ rfl⟩

theorem clustered_clusterIndep (G m minG : ℕ) (xl : XLevel) (eC eR : Expr) (h : G ≥ minG)
    (_ : m ≥ 1) (_ : eC.wellFormed = true) (_ : eR.wellFormed = true) :
    DgpClusterIndep (.clustered G m xl eC eR) minG :=
  ⟨_, rfl, by simpa using h, clusterIndep_of_nil _ rfl⟩

theorem linearClustered_clusterIndep (G m minG : ℕ) (xl : XLevel) (b0 b1 : ℚ)
    (eX eU eE : Expr) (h : G ≥ minG) (_ : m ≥ 1) (_ : eX.wellFormed = true)
    (_ : eU.wellFormed = true) (_ : eE.wellFormed = true) :
    DgpClusterIndep (.linearClustered G m xl b0 b1 eX eU eE) minG :=
  ⟨_, rfl, by simpa using h, clusterIndep_of_nil _ rfl⟩

theorem clusterLinear_clusterIndep (sizes : List ℕ) (cids : List String) (b0 b1 : ℚ)
    (x u : Expr) (minG : ℕ) (h : sizes.length ≥ minG) (_ : x.wellFormed = true)
    (_ : u.wellFormed = true) : DgpClusterIndep (.clusterLinear sizes cids b0 b1 x u) minG :=
  ⟨_, rfl, h, clusterIndep_of_nil _ rfl⟩

theorem constBroadcast_not_clusterIndep (G m minG : ℕ) (d : Dist) (hG : G ≥ 2) (hm : m ≥ 1)
    (hd : d.nonDegenerate = true) : ¬ DgpClusterIndep (.constantBroadcast G m d) minG := by
  rintro ⟨D, hD, _, hI⟩
  obtain rfl := Option.some.inj hD
  have e : ∀ (g j : ℕ) (ω : Ω),
      (Design.mk (List.replicate G m) ["coin"] [] (.draw "coin" d) (.const 0)).rowVal g j ω =
        (ω (0, 0, ("coin", d)), ((0 : ℚ) : ℝ)) := by
    intro g j ω
    simp [Design.rowVal, Design.env, Design.slot, evalE]
  have h0 : 0 < (List.replicate G m : List ℕ).length := by simp; omega
  have h1 : 1 < (List.replicate G m : List ℕ).length := by simp; omega
  have hp0 : 0 < (List.replicate G m).get ⟨0, h0⟩ := by simp; omega
  have hp1 : 0 < (List.replicate G m).get ⟨1, h1⟩ := by simp; omega
  have hind := hI.indepFun (i := ⟨0, h0⟩) (j := ⟨1, h1⟩) (by simp [Fin.ext_iff])
  have h2 := hind.comp
    (φ := fun v : Fin ((List.replicate G m).get ⟨0, h0⟩) → ℝ × ℝ => (v ⟨0, hp0⟩).1)
    (ψ := fun v : Fin ((List.replicate G m).get ⟨1, h1⟩) → ℝ × ℝ => (v ⟨0, hp1⟩).1)
    ((measurable_pi_apply _).fst) ((measurable_pi_apply _).fst)
  have h3 : IndepFun (fun ω : Ω => ω (0, 0, ("coin", d))) (fun ω : Ω => ω (0, 0, ("coin", d)))
      PD := by
    refine h2.congr (Filter.Eventually.of_forall fun ω => ?_)
      (Filter.Eventually.of_forall fun ω => ?_) <;> simp [Function.comp, e]
  obtain ⟨c, hc⟩ := ae_eq_const_of_indepFun_self (measurable_pi_apply _) h3
  have hmap : PD.map (fun ω : Ω => ω (0, 0, ("coin", d))) = pLaw d :=
    Measure.infinitePi_map_eval (fun i : ℕ × ℕ × Key => pLaw i.2.2.2) (0, 0, ("coin", d))
  have hwf := Dist.wellFormed_of_nonDegenerate hd
  have hX0 : Measurable (fun ω : Ω => ω (0, 0, ("coin", d))) := measurable_pi_apply _
  have hs : MeasurableSet {x : ℝ | x = c} := measurableSet_singleton c
  have hae : ∀ᵐ x ∂(PD.map (fun ω : Ω => ω (0, 0, ("coin", d)))), x = c :=
    (ae_map_iff (p := fun x => x = c) hX0.aemeasurable hs).2 hc
  rw [hmap, pLaw_of_wellFormed hwf] at hae
  exact Dist.lawNonDegenerate d hd c hae

-- ---------------------------------------------------------------------------
-- Population OLS slope
-- ---------------------------------------------------------------------------

private lemma memLp_two_of_inLp {e : Expr} (h : ExprInLp e 2) : MemLp (evalE e) 2 PE := by
  have : ENNReal.ofReal (((2 : ℚ) : ℝ)) = 2 := by norm_num
  unfold ExprInLp at h
  rwa [this] at h

private lemma variance_ne_zero_of_nd {e : Expr} (h : MemLp (evalE e) 2 PE)
    (hnd : ExprNonDegenerate e) : variance (evalE e) PE ≠ 0 := by
  intro h0
  exact hnd _ (ae_eq_integral_of_variance_eq_zero h h0)

private lemma ols_core {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]
    {X U : α → ℝ} (hX : MemLp X 2 μ) (hU : MemLp U 2 μ) (b0 b1 : ℝ) :
    MemLp (fun ω => b0 + (b1 * X ω + U ω)) 2 μ ∧
      cov[X, fun ω => b0 + (b1 * X ω + U ω); μ] = b1 * variance X μ + cov[X, U; μ] := by
  have h1 : MemLp (fun ω => b1 * X ω) 2 μ := hX.const_mul b1
  have h2 : MemLp (fun ω => b1 * X ω + U ω) 2 μ := h1.add hU
  refine ⟨(memLp_const b0).add h2, ?_⟩
  rw [covariance_const_add_right (h2.integrable (by norm_num)) b0]
  have : (fun ω => b1 * X ω + U ω) = (fun ω => b1 * X ω) + U := rfl
  rw [this, covariance_add_right hX h1 hU, covariance_const_mul_right,
    covariance_self hX.aemeasurable]

private lemma olsSlopeIs_of_PE (D : Design) (v : ℝ) (hX : MemLp (evalE D.x) 2 PE)
    (hY : MemLp (evalE D.y) 2 PE) (hv : variance (evalE D.x) PE ≠ 0)
    (hc : cov[evalE D.x, evalE D.y; PE] = v * variance (evalE D.x) PE) (g j : ℕ) :
    OlsSlopeIs (fun ω => (D.rowVal g j ω).1) (fun ω => (D.rowVal g j ω).2) v := by
  have hm := (measurable_env D g j).aemeasurable (μ := PD)
  have hmap := map_env D g j
  have hXm : (fun ω => (D.rowVal g j ω).1) = evalE D.x ∘ D.env g j := rfl
  have hYm : (fun ω => (D.rowVal g j ω).2) = evalE D.y ∘ D.env g j := rfl
  rw [hXm, hYm]
  rw [← hmap] at hX hY hv hc
  have hXa := (measurable_evalE D.x).aestronglyMeasurable (μ := PD.map (D.env g j))
  have hYa := (measurable_evalE D.y).aestronglyMeasurable (μ := PD.map (D.env g j))
  refine ⟨(memLp_map_measure_iff hXa hm).1 hX, (memLp_map_measure_iff hYa hm).1 hY, ?_, ?_⟩
  · rwa [variance_map (measurable_evalE D.x).aemeasurable hm] at hv
  · rwa [covariance_map hXa hYa hm, variance_map (measurable_evalE D.x).aemeasurable hm] at hc

theorem olsSlope_linearClustered (G m : ℕ) (b0 b1 : ℚ) (eX eU eE : Expr) (_ : G ≥ 2)
    (_ : m ≥ 1) (hX : ExprInLp eX 2) (hXnd : ExprNonDegenerate eX)
    (hU : ExprInLp eU 2) (hUm : ExprHasMean eU 0) (hE : ExprInLp eE 2) (hEm : ExprHasMean eE 0)
    (hXU : ExprIndep eX eU) (hXE : ExprIndep eX eE) :
    DgpNamedTarget (.linearClustered G m .cluster b0 b1 eX eU eE) "ols_slope" b1 := by
  have hX2 := memLp_two_of_inLp hX
  have hU2 := memLp_two_of_inLp hU
  have hE2 := memLp_two_of_inLp hE
  have hvar := variance_ne_zero_of_nd hX2 hXnd
  have hc0 : cov[evalE eX, fun ω => evalE eU ω + evalE eE ω; PE] = 0 := by
    have : (fun ω => evalE eU ω + evalE eE ω) = evalE eU + evalE eE := rfl
    rw [this, covariance_add_right hX2 hU2 hE2, hXU.covariance_eq_zero hX2 hU2,
      hXE.covariance_eq_zero hX2 hE2, add_zero]
  obtain ⟨hYL, hcY⟩ := ols_core (μ := PE) (X := evalE eX)
    (U := fun ω => evalE eU ω + evalE eE ω) hX2 (hU2.add hE2) b0 b1
  have hy : evalE (.add (.const b0) (.add (.scale b1 eX) (.add eU eE))) =
      fun ω => (b0 : ℝ) + ((b1 : ℝ) * evalE eX ω + (evalE eU ω + evalE eE ω)) := by
    funext ω
    simp [evalE]
  refine Or.inl ⟨rfl, _, rfl, fun g j => ?_⟩
  refine olsSlopeIs_of_PE _ (b1 : ℝ) ?_ ?_ ?_ ?_ g j
  · exact hX2
  · show MemLp (evalE (.add (.const b0) (.add (.scale b1 eX) (.add eU eE)))) 2 PE
    rw [hy]; exact hYL
  · exact hvar
  · show cov[evalE eX, evalE (.add (.const b0) (.add (.scale b1 eX) (.add eU eE))); PE] = _
    rw [hy, hcY, hc0, add_zero]

theorem olsSlope_clusterLinear (sizes : List ℕ) (cids : List String) (b0 b1 : ℚ) (x u : Expr)
    (hx : ExprInLp x 2) (hnd : ExprNonDegenerate x) (hu : ExprUncorr x u) :
    DgpNamedTarget (.clusterLinear sizes cids b0 b1 x u) "ols_slope" b1 := by
  have hX2 := memLp_two_of_inLp hx
  have hvar := variance_ne_zero_of_nd hX2 hnd
  obtain ⟨hYL, hcY⟩ := ols_core (μ := PE) (X := evalE x) (U := evalE u) hX2 hu.2.1 b0 b1
  have hy : evalE (.add (.const b0) (.add (.scale b1 x) u)) =
      fun ω => (b0 : ℝ) + ((b1 : ℝ) * evalE x ω + evalE u ω) := by
    funext ω
    simp [evalE]
  refine Or.inl ⟨rfl, _, rfl, fun g j => ?_⟩
  refine olsSlopeIs_of_PE _ (b1 : ℝ) ?_ ?_ ?_ ?_ g j
  · exact hX2
  · show MemLp (evalE (.add (.const b0) (.add (.scale b1 x) u))) 2 PE
    rw [hy]; exact hYL
  · exact hvar
  · show cov[evalE x, evalE (.add (.const b0) (.add (.scale b1 x) u)); PE] = _
    rw [hy, hcY, hu.2.2, add_zero]

/-- With an error whose covariance with `x` has a known sign, the slope of `y = b0 + b1 x + u` is
`b1 + Cov(x, u) / Var(x)`, strictly above (`up = true`) or below `b1`. -/
private lemma not_olsSlope_of_covSign {q : DGP} {D : Design} (hD : q.design = some D) (up : Bool)
    (b0 b1 v : ℚ) (u : Expr) (hy : D.y = .add (.const b0) (.add (.scale b1 D.x) u))
    (hnd : ExprNonDegenerate D.x) (hu : ExprCovSign up D.x u)
    (hv : if up then v ≤ b1 else b1 ≤ v) : ¬ DgpNamedTarget q "ols_slope" v := by
  obtain ⟨hX2, hU2, hs⟩ := hu
  have hvar := variance_ne_zero_of_nd hX2 hnd
  have hpos : 0 < variance (evalE D.x) PE := lt_of_le_of_ne (variance_nonneg _ _) hvar.symm
  obtain ⟨hYL, hcY⟩ := ols_core (μ := PE) (X := evalE D.x) (U := evalE u) hX2 hU2 b0 b1
  have hy' : evalE D.y = fun ω => (b0 : ℝ) + ((b1 : ℝ) * evalE D.x ω + evalE u ω) := by
    rw [hy]; funext ω; simp [evalE]
  rw [← hy'] at hYL hcY
  intro h
  simp only [DgpNamedTarget, String.reduceEq, false_and, true_and, or_false] at h
  obtain ⟨D', hD', h⟩ := h
  obtain rfl := Option.some.inj (hD.symm.trans hD')
  obtain ⟨_, _, hvar', hc'⟩ := h 0 0
  obtain ⟨_, _, _, hc⟩ := olsSlopeIs_of_PE D
    ((b1 : ℝ) + cov[evalE D.x, evalE u; PE] / variance (evalE D.x) PE) hX2 hYL hvar
    (by rw [hcY, add_mul, div_mul_cancel₀ _ hvar]) 0 0
  have hveq := mul_right_cancel₀ hvar' (hc'.symm.trans hc)
  cases up
  · simp only [Bool.false_eq_true, ite_false] at hs hv
    have h1 : (b1 : ℝ) ≤ v := by exact_mod_cast hv
    linarith [div_neg_of_neg_of_pos hs hpos]
  · simp only [ite_true] at hs hv
    have h1 : (v : ℝ) ≤ b1 := by exact_mod_cast hv
    linarith [div_pos hs hpos]

theorem not_olsSlope_clusterLinear (sizes : List ℕ) (cids : List String) (b0 b1 : ℚ) (x u : Expr)
    (up : Bool) (v : ℚ) (hnd : ExprNonDegenerate x) (hu : ExprCovSign up x u)
    (hv : if up then v ≤ b1 else b1 ≤ v) :
    ¬ DgpNamedTarget (.clusterLinear sizes cids b0 b1 x u) "ols_slope" v :=
  not_olsSlope_of_covSign rfl up b0 b1 v u rfl hnd hu hv

theorem not_olsSlope_linearClustered (G m : ℕ) (b0 b1 : ℚ) (eX eU eE : Expr) (up : Bool) (v : ℚ)
    (hnd : ExprNonDegenerate eX) (hu : ExprCovSign up eX (.add eU eE))
    (hv : if up then v ≤ b1 else b1 ≤ v) :
    ¬ DgpNamedTarget (.linearClustered G m .cluster b0 b1 eX eU eE) "ols_slope" v :=
  not_olsSlope_of_covSign rfl up b0 b1 v (.add eU eE) rfl hnd hu hv

-- ---------------------------------------------------------------------------
-- Potential-outcomes (i.i.d. observational study) & ATE laws
-- ---------------------------------------------------------------------------

theorem potentialOutcomes_exchangeable (n : ℕ) (eX eProp eY0 eY1 : Expr) (_ : n ≥ 1)
    (_ : eX.wellFormed = true) (_ : eProp.wellFormed = true)
    (_ : eY0.wellFormed = true) (_ : eY1.wellFormed = true) :
    DgpRowExchangeable (.potentialOutcomes n eX eProp eY0 eY1) := by
  refine ⟨⟨List.replicate n 1, [], [], eX, .add eY1 (.scale (-1) eY0)⟩, rfl, fun σ => ?_⟩
  exact exch_of_singletons _ rfl (fun g => by simp) σ

theorem potentialOutcomes_clusterIndep (n minG : ℕ) (eX eProp eY0 eY1 : Expr) (hn : n ≥ minG)
    (_ : eX.wellFormed = true) (_ : eProp.wellFormed = true)
    (_ : eY0.wellFormed = true) (_ : eY1.wellFormed = true) :
    DgpClusterIndep (.potentialOutcomes n eX eProp eY0 eY1) minG :=
  ⟨_, rfl, by simpa using hn, clusterIndep_of_nil _ rfl⟩

theorem ate_potentialOutcomes (n : ℕ) (eX eProp eY0 eY1 : Expr) (lo hi val : ℚ)
    (_ : n ≥ 1) (hlo : 0 < lo) (hhi : hi < 1)
    (hsupp : ExprSupport eProp ⟨.fin lo, .fin hi⟩)
    (hmean : ExprHasMean (.add eY1 (.scale (-1) eY0)) val) :
    DgpNamedTarget (.potentialOutcomes n eX eProp eY0 eY1) "ate" val := by
  refine Or.inr (Or.inl ⟨rfl, n, eX, eProp, eY0, eY1, rfl, ?_, hmean⟩)
  have hloR : (0 : ℝ) < lo := by exact_mod_cast hlo
  have hhiR : (hi : ℝ) < 1 := by exact_mod_cast hhi
  refine ⟨min (lo : ℝ) (1 - (hi : ℝ)), lt_min hloR (sub_pos.2 hhiR), ?_⟩
  filter_upwards [hsupp] with ω hω
  simp only [Interval.Contains, ExtRat.LeR, ExtRat.GeR] at hω
  constructor
  · exact le_trans (min_le_left _ _) hω.1
  · have : min (lo : ℝ) (1 - (hi : ℝ)) ≤ 1 - (hi : ℝ) := min_le_right _ _
    linarith [hω.2]

theorem not_ate_potentialOutcomes_of_fullSupport (n : ℕ) (eX e eY0 eY1 : Expr) (val : ℚ)
    (h : ExprFullSupport e) :
    ¬ DgpNamedTarget (.potentialOutcomes n eX (.logistic e) eY0 eY1) "ate" val := by
  intro hnt
  rcases hnt with ⟨hname, _⟩ | ⟨_, _, _, _, _, _, heq, ⟨η, hη, hov⟩, _⟩ |
      ⟨hname, _⟩ | ⟨hname, _⟩ | ⟨hname, _⟩ | ⟨hname, _⟩ | ⟨hname, _⟩ -- t1cat: 7th disjunct
  · simp at hname
  · cases heq
    obtain ⟨t, ht⟩ := (Real.tendsto_sigmoid_atBot.eventually (gt_mem_nhds hη)).exists
    have hnull : PE {ω | evalE e ω < -(-t)} = 0 := by
      rw [measure_eq_zero_iff_ae_notMem]
      filter_upwards [hov] with ω hω hlt
      simp only [neg_neg] at hlt
      simp only [evalE] at hω
      exact absurd hω.1 (not_le.2 (lt_trans (Real.sigmoid_lt hlt) ht))
    exact (h (-t)).1.ne' hnull
  · simp at hname
  · simp at hname
  · simp at hname
  · simp at hname
  · simp at hname

-- ---------------------------------------------------------------------------
-- Family (b) TwoSample, Family (c) GLM, Family (d) BanditOPE laws
-- ---------------------------------------------------------------------------

theorem twoSample_exchangeable (n1 n2 : ℕ) (e : Expr) (_ : n1 ≥ 1) (_ : n2 ≥ 1)
    (_ : e.wellFormed = true) :
    DgpRowExchangeable (.twoSample n1 n2 e e) := by
  refine ⟨⟨List.replicate (n1 + n2) 1, [], [], e, e⟩, by simp [DGP.design], fun σ => ?_⟩
  exact exch_of_singletons _ rfl (fun g => by simp) σ

theorem twoSample_clusterIndep (n1 n2 minG : ℕ) (e : Expr) (_ : n1 ≥ 1) (_ : n2 ≥ 1)
    (hn : n1 + n2 ≥ minG) (_ : e.wellFormed = true) :
    DgpClusterIndep (.twoSample n1 n2 e e) minG :=
  ⟨⟨List.replicate (n1 + n2) 1, [], [], e, e⟩, by simp [DGP.design], by simpa using hn,
    clusterIndep_of_nil _ rfl⟩

theorem meanDiff_twoSample (n1 n2 : ℕ) (e1 e2 : Expr) (val : ℚ)
    (_ : n1 ≥ 1) (_ : n2 ≥ 1) (h1 : ExprInLp e1 1) (h2 : ExprInLp e2 1)
    (hmean : ExprHasMean (.add e1 (.scale (-1) e2)) val) :
    DgpNamedTarget (.twoSample n1 n2 e1 e2) "mean_diff" val := by
  refine Or.inr (Or.inr (Or.inl ⟨rfl, n1, n2, e1, e2, rfl, h1, h2, ?_⟩))
  have hi1 : Integrable (evalE e1) PE := memLp_one_iff_integrable.mp (by simpa [ExprInLp] using h1)
  have hi2 : Integrable (evalE e2) PE := memLp_one_iff_integrable.mp (by simpa [ExprInLp] using h2)
  have hsub : ∫ ω, evalE (.add e1 (.scale (-1) e2)) ω ∂PE =
      (∫ ω, evalE e1 ω ∂PE) - (∫ ω, evalE e2 ω ∂PE) := by
    have hfn : (fun ω => evalE (.add e1 (.scale (-1) e2)) ω) = fun ω => evalE e1 ω - evalE e2 ω := by
      funext ω; simp only [evalE, Rat.cast_neg, Rat.cast_one]; ring
    rw [hfn, integral_sub hi1 hi2]
  rw [← hsub]
  exact hmean.2

theorem glm_exchangeable (n : ℕ) (eX eEta : Expr) (b1 : ℚ) (_ : n ≥ 1)
    (_ : eX.wellFormed = true) (_ : eEta.wellFormed = true) :
    DgpRowExchangeable (.glm n eX eEta b1) := by
  refine ⟨⟨List.replicate n 1, [], [], eX, eEta⟩, rfl, fun σ => ?_⟩
  exact exch_of_singletons _ rfl (fun g => by simp) σ

theorem glm_clusterIndep (n minG : ℕ) (eX eEta : Expr) (b1 : ℚ) (hn : n ≥ minG)
    (_ : eX.wellFormed = true) (_ : eEta.wellFormed = true) :
    DgpClusterIndep (.glm n eX eEta b1) minG :=
  ⟨_, rfl, by simpa using hn, clusterIndep_of_nil _ rfl⟩

theorem glmSlope_glm (n : ℕ) (eX eEta : Expr) (b1 : ℚ) (_ : n ≥ 1) (hb : ExprBounded eEta) :
    DgpNamedTarget (.glm n eX eEta b1) "glm_slope" b1 :=
  Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, n, eX, eEta, b1, rfl, rfl, hb⟩)))

theorem not_glmSlope_glm_of_unbounded (n : ℕ) (eX eEta : Expr) (b1 v : ℚ)
    (hb : ¬ ExprBounded eEta) : ¬ DgpNamedTarget (.glm n eX eEta b1) "glm_slope" v := by
  intro hnt
  rcases hnt with ⟨hname, _⟩ | ⟨hname, _⟩ | ⟨hname, _⟩ | ⟨_, _, _, _, _, heq, _, hbd⟩ |
      ⟨hname, _⟩ | ⟨hname, _⟩ | ⟨hname, _⟩ -- t1cat: 7th disjunct
  · simp at hname
  · simp at hname
  · simp at hname
  · cases heq; exact hb hbd
  · simp at hname
  · simp at hname
  · simp at hname

theorem banditOPE_exchangeable (n : ℕ) (eProp eReward : Expr) (_ : n ≥ 1)
    (_ : eProp.wellFormed = true) (_ : eReward.wellFormed = true) :
    DgpRowExchangeable (.banditOPE n eProp eReward) := by
  refine ⟨⟨List.replicate n 1, [], [], eProp, eReward⟩, rfl, fun σ => ?_⟩
  exact exch_of_singletons _ rfl (fun g => by simp) σ

theorem banditOPE_clusterIndep (n minG : ℕ) (eProp eReward : Expr) (hn : n ≥ minG)
    (_ : eProp.wellFormed = true) (_ : eReward.wellFormed = true) :
    DgpClusterIndep (.banditOPE n eProp eReward) minG :=
  ⟨_, rfl, by simpa using hn, clusterIndep_of_nil _ rfl⟩

theorem policyValue_banditOPE (n : ℕ) (eProp eReward : Expr) (lo hi val : ℚ)
    (_ : n ≥ 1) (hlo : 0 < lo) (hhi : hi < 1)
    (hsupp : ExprSupport eProp ⟨.fin lo, .fin hi⟩)
    (hmean : ExprHasMean eReward val) :
    DgpNamedTarget (.banditOPE n eProp eReward) "policy_value" val := by
  refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, n, eProp, eReward, rfl, ?_, hmean⟩))))
  have hloR : (0 : ℝ) < lo := by exact_mod_cast hlo
  have hhiR : (hi : ℝ) < 1 := by exact_mod_cast hhi
  refine ⟨min (lo : ℝ) (1 - (hi : ℝ)), lt_min hloR (sub_pos.2 hhiR), ?_⟩
  filter_upwards [hsupp] with ω hω
  simp only [Interval.Contains, ExtRat.LeR, ExtRat.GeR] at hω
  constructor
  · exact le_trans (min_le_left _ _) hω.1
  · have : min (lo : ℝ) (1 - (hi : ℝ)) ≤ 1 - (hi : ℝ) := min_le_right _ _
    linarith [hω.2]

theorem not_policyValue_banditOPE_of_fullSupport (n : ℕ) (e eReward : Expr) (val : ℚ)
    (h : ExprFullSupport e) :
    ¬ DgpNamedTarget (.banditOPE n (.logistic e) eReward) "policy_value" val := by
  intro hnt
  rcases hnt with ⟨hname, _⟩ | ⟨hname, _⟩ | ⟨hname, _⟩ | ⟨hname, _⟩ |
      ⟨_, _, _, _, heq, ⟨η, hη, hov⟩, _⟩ | ⟨hname, _⟩ | ⟨_, _, _, _, _, _, heq, _⟩ -- t1cat: 7th
  · simp at hname
  · simp at hname
  · simp at hname
  · simp at hname
  · cases heq
    obtain ⟨t, ht⟩ := (Real.tendsto_sigmoid_atBot.eventually (gt_mem_nhds hη)).exists
    have hnull : PE {ω | evalE e ω < -(-t)} = 0 := by
      rw [measure_eq_zero_iff_ae_notMem]
      filter_upwards [hov] with ω hω hlt
      simp only [neg_neg] at hlt
      simp only [evalE] at hω
      exact absurd hω.1 (not_le.2 (lt_trans (Real.sigmoid_lt hlt) ht))
    exact (h (-t)).1.ne' hnull
  · simp at hname
  · cases heq

theorem mean_iid (n : ℕ) (e : Expr) (v : ℚ) (_ : n ≥ 1) (hm : ExprHasMean e v) :
    DgpNamedTarget (.iid n e) "mean" v :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, n, e, rfl, hm⟩)))))  -- t1cat: 7th disjunct

theorem survivalCox_exchangeable (n : ℕ) (xs : List Expr) (b0 : ℚ) (b : List ℚ) (eC : Expr)
    (_ : n ≥ 1) (_ : xs.isEmpty = false) (_ : b.length = xs.length)
    (_ : xs.all Expr.wellFormed = true) (_ : eC.wellFormed = true) :
    DgpRowExchangeable (.survivalCox n xs b0 b eC) := by
  refine ⟨⟨List.replicate n 1, [], [], linPredExpr b0 b xs, eC⟩, rfl, fun σ => ?_⟩
  exact exch_of_singletons _ rfl (fun g => by simp) σ

theorem survivalCox_clusterIndep (n minG : ℕ) (xs : List Expr) (b0 : ℚ) (b : List ℚ) (eC : Expr)
    (hn : n ≥ minG) (_ : xs.isEmpty = false) (_ : b.length = xs.length)
    (_ : xs.all Expr.wellFormed = true) (_ : eC.wellFormed = true) :
    DgpClusterIndep (.survivalCox n xs b0 b eC) minG :=
  ⟨⟨List.replicate n 1, [], [], linPredExpr b0 b xs, eC⟩, rfl, by simpa using hn,
    clusterIndep_of_nil _ rfl⟩

/-- Every named estimand has at most one value. -/
theorem namedTarget_unique (q : DGP) (name : String) (v w : ℚ) (hv : DgpNamedTarget q name v)
    (hw : DgpNamedTarget q name w) : v = w := by
  have cast {a b : ℚ} {t : ℝ} (ha : t = a) (hb : t = b) : a = b := by exact_mod_cast ha.symm.trans hb
  rcases hv with ⟨rfl, D, hD, h⟩ | ⟨rfl, _, _, _, _, _, rfl, _, h⟩ | ⟨rfl, _, _, _, _, rfl, _, _, h⟩ |
      ⟨rfl, _, _, _, _, rfl, h, _⟩ | ⟨rfl, _, _, _, rfl, _, h⟩ | ⟨rfl, _, _, rfl, h⟩ |
      ⟨rfl, _, _, _, _, _, rfl, _, h⟩ <;>
    simp only [DgpNamedTarget, String.reduceEq, false_and, true_and, or_false, false_or] at hw
  · obtain ⟨D', hD', h'⟩ := hw
    obtain rfl := Option.some.inj (hD.symm.trans hD')
    obtain ⟨_, _, hvar, hc⟩ := h 0 0
    obtain ⟨_, _, _, hc'⟩ := h' 0 0
    exact_mod_cast mul_right_cancel₀ hvar (hc.symm.trans hc')
  · obtain ⟨_, _, _, _, _, hq, _, h'⟩ := hw
    cases hq; exact cast h.2 h'.2
  · obtain ⟨_, _, _, _, hq, _, _, h'⟩ := hw
    cases hq; exact cast h h'
  · obtain ⟨_, _, _, _, hq, h', _⟩ := hw
    cases hq; exact h.trans h'.symm
  · rcases hw with ⟨_, _, _, hq, _, h'⟩ | ⟨_, _, _, _, _, hq, _⟩
    · cases hq; exact cast h.2 h'.2
    · cases hq
  · obtain ⟨_, _, hq, h'⟩ := hw
    cases hq; exact cast h.2 h'.2
  · rcases hw with ⟨_, _, _, hq, _⟩ | ⟨_, _, _, _, _, hq, _, h'⟩
    · cases hq
    · cases hq; exact cast h h'

theorem multinomialLogit_exchangeable (n : ℕ) (xs etas : List Expr)
    (_ : n ≥ 1) (_ : etas.isEmpty = false)
    (_ : xs.all Expr.wellFormed = true) (_ : etas.all Expr.wellFormed = true) :
    DgpRowExchangeable (.multinomialLogit n xs etas) := by
  refine ⟨⟨List.replicate n 1, [], [], etas.headD (.const 0), .const 0⟩, rfl, fun σ => ?_⟩
  exact exch_of_singletons _ rfl (fun g => by simp) σ

theorem multinomialLogit_clusterIndep (n minG : ℕ) (xs etas : List Expr)
    (hn : n ≥ minG) (_ : etas.isEmpty = false)
    (_ : xs.all Expr.wellFormed = true) (_ : etas.all Expr.wellFormed = true) :
    DgpClusterIndep (.multinomialLogit n xs etas) minG :=
  ⟨⟨List.replicate n 1, [], [], etas.headD (.const 0), .const 0⟩, rfl, by simpa using hn,
    clusterIndep_of_nil _ rfl⟩

end DGPType.Model
