import DGPType.Model.PValueLaws

/-!
# DGPType.Model.PrdsLaws

**PRDS** (positive regression dependence on a subset) of the one-sided Gaussian p-values of a
`gaussianPValues` DGP with `ρ ≥ 0`, in the strong Benjamini–Yekutieli form.

`DgpPrds` : for every null `i` (`i < m`, `μ_i = 0`) and every measurable *increasing* set
`D ⊆ ℝ^m` there is a nondecreasing `g : ℝ → [0, 1]` that is a version of
`t ↦ P(p ∈ D | p_i = t)`, i.e. for every measurable `B`,
`P(p ∈ D, p_i ∈ B) = ∫_{B ∩ [0,1]} g(t) dt` (`p_i` is `U[0,1]` by `nullsUniform`).
The weak form `t ↦ P(p ∈ D | p_i ≤ t)` nondecreasing, used for BH FDR control, follows by
averaging `g` over `[0, t]`; it is not stated here.

Proof (no FKG): in the one-factor form `z_j = μ_j + √ρ f_{b(j)} + √(1-ρ) e_j`, put
`U = z_i`, `V = √(1-ρ) f_b - √ρ e_i`. `(U, V)` is an orthogonal image of the independent normals
`(f_b, e_i)`, hence jointly Gaussian and uncorrelated, hence independent; and `(U, V)` is
independent of all remaining draws `R`. Every `z_j` is a nondecreasing function of `U` given
`(V, R)`, so `u ↦ P(p(u, V, R) ∈ D)` is nonincreasing in `u = z_i`, i.e. nondecreasing in
`t = p_i = 1 - Φ(u)`; Fubini over `(U, V, R)` gives the version identity.
-/

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal

namespace DGPType.Model

-- ---------------------------------------------------------------------------
-- Generic core: independence of `(U, V, R)` and monotone dependence on `U`
-- ---------------------------------------------------------------------------

/-- `1 - Φ(Z)` of a standard normal `Z` is uniform on `[0, 1]` (law version). -/
lemma map_one_sub_Phi_gaussian :
    (gaussianReal 0 1).map (fun u : ℝ => 1 - Phi u) =
      (volume : Measure ℝ).restrict (Icc (0 : ℝ) 1) := by
  have hneg : (gaussianReal 0 1).map (fun x : ℝ => -x) = gaussianReal 0 1 := by
    simpa using gaussianReal_map_neg (μ := (0 : ℝ)) (v := 1)
  have h1 : (fun u : ℝ => 1 - Phi u) = Phi ∘ (fun u => -u) := by
    funext u; simp only [Function.comp, Phi_neg]
  rw [h1, ← Measure.map_map measurable_Phi measurable_neg, hneg, Phi_map_gaussian]

/-- The monotone version of the conditional probability, built from a nonincreasing `hr`. -/
lemma exists_monotone_version (hr : ℝ → ℝ) (hanti : Antitone hr) (h01 : ∀ u, 0 ≤ hr u ∧ hr u ≤ 1) :
    ∃ g : ℝ → ℝ, Monotone g ∧ (∀ t, 0 ≤ g t ∧ g t ≤ 1) ∧ ∀ u, g (1 - Phi u) = hr u := by
  refine ⟨fun t => sSup (hr '' {u | 1 - Phi u ≤ t}), ?_, ?_, ?_⟩
  · intro s t hst
    by_cases hne : (hr '' {u | 1 - Phi u ≤ s}).Nonempty
    · refine csSup_le_csSup ⟨1, ?_⟩ hne (image_mono fun u hu => le_trans hu hst)
      rintro _ ⟨u, -, rfl⟩; exact (h01 u).2
    · rw [not_nonempty_iff_eq_empty] at hne
      simp only [hne, Real.sSup_empty]
      exact Real.sSup_nonneg (by rintro _ ⟨u, -, rfl⟩; exact (h01 u).1)
  · intro t
    refine ⟨Real.sSup_nonneg (by rintro _ ⟨u, -, rfl⟩; exact (h01 u).1), ?_⟩
    by_cases hne : (hr '' {u | 1 - Phi u ≤ t}).Nonempty
    · exact csSup_le hne (by rintro _ ⟨u, -, rfl⟩; exact (h01 u).2)
    · rw [not_nonempty_iff_eq_empty] at hne
      show sSup (hr '' {u | 1 - Phi u ≤ t}) ≤ 1
      rw [hne, Real.sSup_empty]; norm_num
  · intro u
    have : {u' | 1 - Phi u' ≤ 1 - Phi u} = Ici u := by
      ext u'
      simp only [mem_setOf_eq, mem_Ici]
      constructor
      · intro h; exact Phi_strictMono.le_iff_le.1 (by linarith)
      · intro h; linarith [Phi_strictMono.monotone h]
    simp only [this]
    refine IsGreatest.csSup_eq ⟨⟨u, mem_Ici.2 le_rfl, rfl⟩, ?_⟩
    rintro _ ⟨u', hu', rfl⟩
    exact hanti hu'

/-- **Core of the PRDS proof.** If `(U, V) ⟂ R`, `U ⟂ V`, `U ~ N(0, 1)` and `G` is
nonincreasing in `u` and jointly measurable, then for every measurable increasing `D` the
function `t ↦ P(G(U, V, R) ∈ D | 1 - Φ(U) = t)` has a nondecreasing version in `[0, 1]`. -/
theorem prds_core {Ω β : Type*} [MeasurableSpace Ω] [MeasurableSpace β]
    (P : Measure Ω) [IsProbabilityMeasure P] {m : ℕ}
    (U V : Ω → ℝ) (R : Ω → β) (hU : Measurable U) (hV : Measurable V) (hR : Measurable R)
    (hUVR : IndepFun (fun ω => (U ω, V ω)) R P) (hUV : IndepFun U V P)
    (hlaw : P.map U = gaussianReal 0 1)
    (G : ℝ → ℝ → β → (Fin m → ℝ))
    (hG : Measurable (fun x : (ℝ × ℝ) × β => G x.1.1 x.1.2 x.2))
    (hanti : ∀ u u' v r, u ≤ u' → G u' v r ≤ G u v r)
    (D : Set (Fin m → ℝ)) (hD : MeasurableSet D) (hDinc : ∀ x y, x ∈ D → x ≤ y → y ∈ D) :
    ∃ g : ℝ → ℝ, Monotone g ∧ (∀ t, 0 ≤ g t ∧ g t ≤ 1) ∧
      ∀ B : Set ℝ, MeasurableSet B →
        P {ω | G (U ω) (V ω) (R ω) ∈ D ∧ 1 - Phi (U ω) ∈ B} =
          ∫⁻ t in B ∩ Icc (0 : ℝ) 1, ENNReal.ofReal (g t) := by
  set νU := P.map U with hνU
  set νV := P.map V with hνV
  set νR := P.map R with hνR
  have : IsProbabilityMeasure νV := by rw [hνV]; infer_instance
  have : IsProbabilityMeasure νR := by rw [hνR]; infer_instance
  have : IsProbabilityMeasure νU := by rw [hνU]; infer_instance
  have hUVm : Measurable (fun ω => (U ω, V ω)) := hU.prodMk hV
  have hmapUV : P.map (fun ω => (U ω, V ω)) = νU.prod νV :=
    (indepFun_iff_map_prod_eq_prod_map_map hU.aemeasurable hV.aemeasurable).1 hUV
  have hmapAll : P.map (fun ω => ((U ω, V ω), R ω)) = (νU.prod νV).prod νR := by
    rw [← hmapUV]
    exact (indepFun_iff_map_prod_eq_prod_map_map hUVm.aemeasurable hR.aemeasurable).1 hUVR
  -- fibre probability and the conditional probability `h`
  let S : Set ((ℝ × ℝ) × β) := {x | G x.1.1 x.1.2 x.2 ∈ D}
  have hS : MeasurableSet S := hG hD
  let w : ℝ × ℝ → ℝ≥0∞ := fun x => νR (Prod.mk x ⁻¹' S)
  have hw : Measurable w := measurable_measure_prodMk_left hS
  let h : ℝ → ℝ≥0∞ := fun u => ∫⁻ v, w (u, v) ∂νV
  have hw1 : ∀ x, w x ≤ 1 := fun x => prob_le_one
  have hh1 : ∀ u, h u ≤ 1 := by
    intro u
    calc h u ≤ ∫⁻ v, 1 ∂νV := lintegral_mono fun v => hw1 _
      _ = 1 := by simp
  have hwanti : ∀ v u u', u ≤ u' → w (u', v) ≤ w (u, v) := by
    intro v u u' huu
    refine measure_mono fun r hr => ?_
    exact hDinc _ _ hr (hanti u u' v r huu)
  have hhanti : Antitone h := fun u u' huu =>
    lintegral_mono fun v => hwanti v u u' huu
  have hhm : Measurable h := hhanti.measurable
  obtain ⟨g, hgmono, hg01, hgh⟩ := exists_monotone_version (fun u => (h u).toReal)
    (fun u u' huu => ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.one_ne_top (hh1 u))
      (hhanti huu))
    (fun u => ⟨ENNReal.toReal_nonneg, by
      simpa using ENNReal.toReal_mono ENNReal.one_ne_top (hh1 u)⟩)
  refine ⟨g, hgmono, hg01, fun B hB => ?_⟩
  have hgm : Measurable g := hgmono.measurable
  -- the event as a preimage
  let A : Set ((ℝ × ℝ) × β) := {x | G x.1.1 x.1.2 x.2 ∈ D ∧ 1 - Phi x.1.1 ∈ B}
  have hA : MeasurableSet A := by
    show MeasurableSet (S ∩ {x : (ℝ × ℝ) × β | 1 - Phi x.1.1 ∈ B})
    refine hS.inter ?_
    exact (measurable_const.sub (measurable_Phi.comp (measurable_fst.comp measurable_fst))) hB
  have hev : {ω | G (U ω) (V ω) (R ω) ∈ D ∧ 1 - Phi (U ω) ∈ B} =
      (fun ω => ((U ω, V ω), R ω)) ⁻¹' A := rfl
  have hallm : Measurable (fun ω => ((U ω, V ω), R ω)) := hUVm.prodMk hR
  rw [hev, ← Measure.map_apply hallm hA, hmapAll, Measure.prod_apply hA]
  -- inner fibre
  have hfib : ∀ (u v : ℝ), νR (Prod.mk (u, v) ⁻¹' A) =
      B.indicator (fun _ => (1 : ℝ≥0∞)) (1 - Phi u) * w (u, v) := by
    intro u v
    by_cases hu : 1 - Phi u ∈ B
    · have : Prod.mk (u, v) ⁻¹' A = Prod.mk (u, v) ⁻¹' S := by
        ext r; simp [A, S, hu]
      simp [this, hu, w]
    · have : Prod.mk (u, v) ⁻¹' A = ∅ := by
        ext r; simp [A, hu]
      simp [this, hu]
  have hwu : ∀ u, Measurable (fun v => w (u, v)) := fun u => hw.comp measurable_prodMk_left
  rw [lintegral_prod _ (measurable_measure_prodMk_left hA).aemeasurable]
  simp_rw [hfib]
  have h2 : ∀ u : ℝ, ∫⁻ v, B.indicator (fun _ => (1 : ℝ≥0∞)) (1 - Phi u) * w (u, v) ∂νV =
      B.indicator (fun _ => (1 : ℝ≥0∞)) (1 - Phi u) * h u :=
    fun u => lintegral_const_mul _ (hwu u)
  simp_rw [h2]
  have h3 : ∀ u : ℝ, B.indicator (fun _ => (1 : ℝ≥0∞)) (1 - Phi u) * h u =
      B.indicator (fun t => ENNReal.ofReal (g t)) (1 - Phi u) := by
    intro u
    by_cases hu : 1 - Phi u ∈ B
    · simp only [Set.indicator_of_mem hu, one_mul]
      rw [hgh, ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top (hh1 u))]
    · simp [hu]
  simp_rw [h3]
  have hFm : Measurable (B.indicator (fun t => ENNReal.ofReal (g t))) :=
    (hgm.ennreal_ofReal).indicator hB
  have hmeas : Measurable (fun u : ℝ => 1 - Phi u) := measurable_const.sub measurable_Phi
  have e := lintegral_map (μ := gaussianReal 0 1) hFm hmeas
  rw [hlaw]
  rw [← e, map_one_sub_Phi_gaussian, lintegral_indicator hB, Measure.restrict_restrict hB]

-- ---------------------------------------------------------------------------
-- The Gaussian p-value DGP with `ρ ≥ 0`
-- ---------------------------------------------------------------------------

/-- Key of the shared factor of the block of hypothesis `j`. -/
def pvFKey (bs : List ℕ) (j : ℕ) : Key := (pvFId (pvBlock bs j).1, pvN01)

/-- Key of the idiosyncratic draw of hypothesis `j`. -/
def pvEKey (j : ℕ) : Key := (pvEId j, pvN01)

lemma pvEKey_injective : Function.Injective pvEKey :=
  fun _ _ h => pvEId_injective (congrArg Prod.fst h)

lemma pvFKey_ne_pvEKey (bs : List ℕ) (j k : ℕ) : pvFKey bs j ≠ pvEKey k :=
  fun h => pvFId_ne_pvEId _ _ (congrArg Prod.fst h)

lemma evalE_pvZ_nonneg (mu : List ℚ) (bs : List ℕ) (rho : ℚ) (hρ : 0 ≤ rho) (j : ℕ)
    (ω : Key → ℝ) :
    evalE (pvZ mu bs rho j) ω = ((mu.getD j 0 : ℚ) : ℝ) + Real.sqrt (rho : ℝ) * ω (pvFKey bs j) +
      Real.sqrt ((1 - rho : ℚ) : ℝ) * ω (pvEKey j) := by
  rcases hB : pvBlock bs j with ⟨idx, start, b⟩
  simp only [pvZ, hB, if_pos hρ, evalE, pvFKey, pvEKey, add_assoc]

lemma evalE_pvP (mu : List ℚ) (bs : List ℕ) (rho : ℚ) (j : ℕ) (ω : Key → ℝ) :
    evalE (pvP mu bs rho j) ω = 1 - Phi (evalE (pvZ mu bs rho j) ω) := by
  simp only [pvP, evalE, Phi]
  push_cast
  ring

/-- **PRDS** of the null one-sided p-values of a Gaussian p-value DGP (Benjamini–Yekutieli's
    strong form): for every null `i` (`i < m`, `μ_i = 0`) and every measurable increasing set
    `D ⊆ ℝ^m` of p-value vectors there is a nondecreasing `g : ℝ → [0, 1]` that is a version of
    the conditional probability `t ↦ P(p ∈ D | p_i = t)`:
    `P(p ∈ D, p_i ∈ B) = ∫_{B ∩ [0,1]} g(t) dt` for every measurable `B`. (`p_i` is `U[0,1]`.)
    `False` for every other DGP. -/
def DgpPrds : DGP → Prop
  | .gaussianPValues m mu bs rho =>
    ∀ i : ℕ, i < m → mu[i]? = some 0 → ∀ D : Set (Fin m → ℝ), MeasurableSet D →
      (∀ x y, x ∈ D → x ≤ y → y ∈ D) →
      ∃ g : ℝ → ℝ, Monotone g ∧ (∀ t, 0 ≤ g t ∧ g t ≤ 1) ∧ ∀ B : Set ℝ, MeasurableSet B →
        PE {ω | (fun j : Fin m => evalE (pvP mu bs rho j) ω) ∈ D ∧
            evalE (pvP mu bs rho i) ω ∈ B} =
          ∫⁻ t in B ∩ Icc (0 : ℝ) 1, ENNReal.ofReal (g t)
  | _ => False

open scoped Classical in
/-- Score `z_j` as a function of `u = z_i`, `v` (the part of the block factor uncorrelated with
    `z_i`) and the remaining draws `r`, for `a = √ρ`, `c = √(1-ρ)`. -/
noncomputable def pvZG (mu : List ℚ) (bs : List ℕ) (a c : ℝ) (i : ℕ) (u v : ℝ) (r : Key → ℝ)
    (j : ℕ) : ℝ :=
  if j = i then u else
    ((mu.getD j 0 : ℚ) : ℝ) +
      (if pvFKey bs j = pvFKey bs i then a * (a * u + c * v) else a * r (pvFKey bs j)) +
      c * r (pvEKey j)

/-- The p-value vector as a function of `(u, v, r)`. -/
noncomputable def pvG (mu : List ℚ) (bs : List ℕ) (m : ℕ) (a c : ℝ) (i : ℕ) (u v : ℝ)
    (r : Key → ℝ) : Fin m → ℝ :=
  fun j => 1 - Phi (pvZG mu bs a c i u v r j.val)

lemma pvZG_mono (mu : List ℚ) (bs : List ℕ) (a c : ℝ) (ha : 0 ≤ a) (i : ℕ) (u u' v : ℝ)
    (r : Key → ℝ) (j : ℕ) (hu : u ≤ u') :
    pvZG mu bs a c i u v r j ≤ pvZG mu bs a c i u' v r j := by
  have h1 : a * (a * u + c * v) ≤ a * (a * u' + c * v) :=
    mul_le_mul_of_nonneg_left (by nlinarith [mul_le_mul_of_nonneg_left hu ha]) ha
  unfold pvZG
  split_ifs <;> linarith

lemma pvG_anti (mu : List ℚ) (bs : List ℕ) (m : ℕ) (a c : ℝ) (ha : 0 ≤ a) (i : ℕ)
    (u u' v : ℝ) (r : Key → ℝ) (hu : u ≤ u') :
    pvG mu bs m a c i u' v r ≤ pvG mu bs m a c i u v r := by
  intro j
  have := Phi_strictMono.monotone (pvZG_mono mu bs a c ha i u u' v r j.val hu)
  show 1 - Phi (pvZG mu bs a c i u' v r j.val) ≤ 1 - Phi (pvZG mu bs a c i u v r j.val)
  linarith

lemma measurable_pvG (mu : List ℚ) (bs : List ℕ) (m : ℕ) (a c : ℝ) (i : ℕ) :
    Measurable (fun x : (ℝ × ℝ) × (Key → ℝ) => pvG mu bs m a c i x.1.1 x.1.2 x.2) := by
  refine measurable_pi_iff.2 fun j => ?_
  refine measurable_const.sub (measurable_Phi.comp ?_)
  unfold pvZG
  by_cases hji : j.val = i
  · simp only [if_pos hji]
    exact measurable_fst.comp measurable_fst
  · simp only [if_neg hji]
    by_cases hf : pvFKey bs j.val = pvFKey bs i
    · simp only [if_pos hf]
      fun_prop
    · simp only [if_neg hf]
      fun_prop

theorem prds_gaussianPValues (m : ℕ) (mu : List ℚ) (bs : List ℕ) (rho : ℚ)
    (hv : pvValid m mu bs rho = true) (hρ : 0 ≤ rho) :
    DgpPrds (.gaussianPValues m mu bs rho) := by
  intro i hi hmu D hD hDinc
  classical
  have hv' := hv
  simp only [pvValid, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq,
    List.all_eq_true] at hv'
  obtain ⟨⟨⟨⟨_, _⟩, _⟩, hrho1⟩, _⟩ := hv'
  have hmu0 : mu.getD i 0 = 0 := by simp [List.getD_eq_getElem?_getD, hmu]
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = Real.sqrt (rho : ℝ) := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = Real.sqrt ((1 - rho : ℚ) : ℝ) := ⟨_, rfl⟩
  have ha0 : 0 ≤ a := by rw [ha]; exact Real.sqrt_nonneg _
  have hac : a ^ 2 + c ^ 2 = 1 := by
    rw [ha, hc, sqrt_sq_rat hρ, sqrt_sq_rat (by linarith : (0 : ℚ) ≤ 1 - rho)]
    push_cast; ring
  have hzform : ∀ (j : ℕ) (ω : Key → ℝ), evalE (pvZ mu bs rho j) ω =
      ((mu.getD j 0 : ℚ) : ℝ) + a * ω (pvFKey bs j) + c * ω (pvEKey j) := by
    intro j ω; rw [evalE_pvZ_nonneg mu bs rho hρ, ha, hc]
  -- the finite set of keys read by the p-values, and the split of the coordinates
  obtain ⟨Kset, hKset⟩ : ∃ K : Finset Key, K = (Finset.range m).image (pvFKey bs) ∪
      (Finset.range m).image pvEKey := ⟨_, rfl⟩
  obtain ⟨T, hT⟩ : ∃ T : Finset Key, T = Kset \ {pvFKey bs i, pvEKey i} := ⟨_, rfl⟩
  obtain ⟨U, hU⟩ : ∃ U : (Key → ℝ) → ℝ,
      U = fun ω => a * ω (pvFKey bs i) + c * ω (pvEKey i) := ⟨_, rfl⟩
  obtain ⟨V, hV⟩ : ∃ V : (Key → ℝ) → ℝ,
      V = fun ω => c * ω (pvFKey bs i) - a * ω (pvEKey i) := ⟨_, rfl⟩
  obtain ⟨R, hR⟩ : ∃ R : (Key → ℝ) → (Key → ℝ),
      R = fun ω k => if k ∈ T then ω k else 0 := ⟨_, rfl⟩
  have hUm : Measurable U := by rw [hU]; fun_prop
  have hVm : Measurable V := by rw [hV]; fun_prop
  have hRm : Measurable R := by
    rw [hR]
    refine measurable_pi_iff.2 fun k => ?_
    by_cases hk : k ∈ T
    · simp only [hk, if_true]; exact measurable_pi_apply k
    · simp only [hk, if_false]; exact measurable_const
  have hmemT : ∀ k, k ∈ Kset → k ≠ pvFKey bs i → k ≠ pvEKey i → k ∈ T := by
    intro k hk h1 h2
    rw [hT, Finset.mem_sdiff]
    exact ⟨hk, by simp [h1, h2]⟩
  have hRk : ∀ ω k, k ∈ T → R ω k = ω k := by
    intro ω k hk; rw [hR]; simp [hk]
  have hz : ∀ (ω : Key → ℝ) (j : ℕ), j < m →
      evalE (pvZ mu bs rho j) ω = pvZG mu bs a c i (U ω) (V ω) (R ω) j := by
    intro ω j hj
    rw [hzform]
    unfold pvZG
    by_cases hji : j = i
    · subst hji
      rw [if_pos rfl, hmu0, hU]
      simp
    · rw [if_neg hji]
      have hej : pvEKey j ∈ T := by
        refine hmemT _ ?_ (fun h => pvFKey_ne_pvEKey bs i j h.symm)
          (fun h => hji (pvEKey_injective h))
        rw [hKset]
        exact Finset.mem_union_right _ (Finset.mem_image.2 ⟨j, Finset.mem_range.2 hj, rfl⟩)
      rw [hRk ω _ hej]
      by_cases hf : pvFKey bs j = pvFKey bs i
      · rw [if_pos hf, hf, hU, hV]
        simp only
        linear_combination (-(a * ω (pvFKey bs i))) * hac
      · rw [if_neg hf]
        have hfj : pvFKey bs j ∈ T := by
          refine hmemT _ ?_ hf (pvFKey_ne_pvEKey bs j i)
          rw [hKset]
          exact Finset.mem_union_left _ (Finset.mem_image.2 ⟨j, Finset.mem_range.2 hj, rfl⟩)
        rw [hRk ω _ hfj]
  have hvec : ∀ ω : Key → ℝ, (fun j : Fin m => evalE (pvP mu bs rho j) ω) =
      pvG mu bs m a c i (U ω) (V ω) (R ω) := by
    intro ω; funext j
    rw [evalE_pvP, hz ω j j.2]; rfl
  have hzi : ∀ ω : Key → ℝ, evalE (pvZ mu bs rho i) ω = U ω := by
    intro ω; rw [hz ω i hi]; simp [pvZG]
  have hpi : ∀ ω : Key → ℝ, evalE (pvP mu bs rho i) ω = 1 - Phi (U ω) := by
    intro ω; rw [evalE_pvP, hzi]
  -- independence of `(U, V)` and `R`
  have hUVR : IndepFun (fun ω => (U ω, V ω)) R PE := by
    refine indepFun_of_disjoint (S := {pvFKey bs i, pvEKey i}) (T := T) ?_ (hUm.prodMk hVm) hRm
      ?_ ?_
    · rw [hT]; exact Finset.disjoint_sdiff
    · intro ω ω' h
      have h1 := h (pvFKey bs i) (by simp)
      have h2 := h (pvEKey i) (by simp)
      simp only [hU, hV, h1, h2]
    · intro ω ω' h
      rw [hR]
      funext k
      by_cases hk : k ∈ T
      · simp [hk, h k hk]
      · simp [hk]
  -- `U ⟂ V`: jointly Gaussian and uncorrelated
  have hne : pvFKey bs i ≠ pvEKey i := pvFKey_ne_pvEKey bs i i
  have hfm : Measurable (fun ω : Key → ℝ => ω (pvFKey bs i)) := measurable_pi_apply _
  have hem : Measurable (fun ω : Key → ℝ => ω (pvEKey i)) := measurable_pi_apply _
  have hfl : PE.map (fun ω : Key → ℝ => ω (pvFKey bs i)) = gaussianReal 0 1 := by
    rw [map_eval_PE]; exact pLaw_pvN01
  have hel : PE.map (fun ω : Key → ℝ => ω (pvEKey i)) = gaussianReal 0 1 := by
    rw [map_eval_PE]; exact pLaw_pvN01
  have hGf : HasGaussianLaw (fun ω : Key → ℝ => ω (pvFKey bs i)) PE := by
    have : IsGaussian (PE.map (fun ω : Key → ℝ => ω (pvFKey bs i))) := by
      rw [hfl]; infer_instance
    exact IsGaussian.hasGaussianLaw hfm.aemeasurable
  have hGe : HasGaussianLaw (fun ω : Key → ℝ => ω (pvEKey i)) PE := by
    have : IsGaussian (PE.map (fun ω : Key → ℝ => ω (pvEKey i))) := by
      rw [hel]; infer_instance
    exact IsGaussian.hasGaussianLaw hem.aemeasurable
  have hfe : IndepFun (fun ω : Key → ℝ => ω (pvFKey bs i)) (fun ω : Key → ℝ => ω (pvEKey i))
      PE := by
    refine indepFun_of_disjoint (S := {pvFKey bs i}) (T := {pvEKey i}) ?_ hfm hem ?_ ?_
    · simpa using hne
    · intro ω ω' h; exact h _ (by simp)
    · intro ω ω' h; exact h _ (by simp)
  have hpair := hfe.hasGaussianLaw hGf hGe
  have hUVg : HasGaussianLaw (fun ω => (U ω, V ω)) PE := by
    let L : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
      (a • ContinuousLinearMap.fst ℝ ℝ ℝ + c • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
        (c • ContinuousLinearMap.fst ℝ ℝ ℝ - a • ContinuousLinearMap.snd ℝ ℝ ℝ)
    have e : (fun ω => (U ω, V ω)) =
        fun ω => L (ω (pvFKey bs i), ω (pvEKey i)) := by
      funext ω
      simp [L, hU, hV]
    rw [e]
    exact hpair.map_fun L
  have hf2 : MemLp (fun ω : Key → ℝ => ω (pvFKey bs i)) 2 PE := hGf.memLp_two
  have he2 : MemLp (fun ω : Key → ℝ => ω (pvEKey i)) 2 PE := hGe.memLp_two
  have hvar : Var[fun ω : Key → ℝ => ω (pvFKey bs i); PE] = Var[fun ω : Key → ℝ => ω (pvEKey i); PE] :=
    (IdentDistrib.mk hfm.aemeasurable hem.aemeasurable (by rw [hfl, hel])).variance_eq
  have hcov : cov[U, V; PE] = 0 := by
    have hUe : U = (fun ω : Key → ℝ => a * ω (pvFKey bs i)) +
        (fun ω : Key → ℝ => c * ω (pvEKey i)) := by rw [hU]; rfl
    have hVe : V = (fun ω : Key → ℝ => c * ω (pvFKey bs i)) -
        (fun ω : Key → ℝ => a * ω (pvEKey i)) := by rw [hV]; rfl
    have hf1 := hf2.const_mul
    rw [hUe, hVe, covariance_add_left (hf2.const_mul a) (he2.const_mul c)
        ((hf2.const_mul c).sub (he2.const_mul a)),
      covariance_sub_right (hf2.const_mul a) (hf2.const_mul c) (he2.const_mul a),
      covariance_sub_right (he2.const_mul c) (hf2.const_mul c) (he2.const_mul a)]
    simp only [covariance_const_mul_left, covariance_const_mul_right]
    rw [hfe.covariance_eq_zero hf2 he2, hfe.symm.covariance_eq_zero he2 hf2,
      covariance_self hfm.aemeasurable, covariance_self hem.aemeasurable, hvar]
    ring
  have hUV : IndepFun U V PE := hUVg.indepFun_of_covariance_eq_zero hcov
  have hlaw : PE.map U = gaussianReal 0 1 := by
    have e : evalE (pvZ mu bs rho i) = U := funext hzi
    rw [← e]; exact pvZ_law m mu bs rho hv i hi hmu
  obtain ⟨g, hgm, hg01, hg⟩ := prds_core PE U V R hUm hVm hRm hUVR hUV hlaw
    (pvG mu bs m a c i) (measurable_pvG mu bs m a c i)
    (fun u u' v r huu => pvG_anti mu bs m a c ha0 i u u' v r huu) D hD hDinc
  refine ⟨g, hgm, hg01, fun B hB => ?_⟩
  rw [← hg B hB]
  congr 1
  ext ω
  simp only [Set.mem_setOf_eq, hvec ω, hpi ω]


-- ---------------------------------------------------------------------------
-- Refutation for `ρ < 0`: a second hypothesis in the block of a null
-- ---------------------------------------------------------------------------

/-- Linear combinations of the independent standard normals `ω (pvEKey l)`, `l ∈ J`, with
    coefficients summing to zero in product are independent. -/
lemma indepFun_lincomb (J : Finset ℕ) (a w : ℕ → ℝ) (h : ∑ l ∈ J, a l * w l = 0) :
    IndepFun (fun ω : Key → ℝ => ∑ l ∈ J, a l * ω (pvEKey l))
      (fun ω : Key → ℝ => ∑ l ∈ J, w l * ω (pvEKey l)) PE := by
  classical
  have hI : iIndepFun (fun (k : Key) (ω : Key → ℝ) => ω k) PE :=
    iIndepFun_infinitePi (P := fun k : Key => pLaw k.2) (X := fun _ x => x)
      (fun _ => measurable_id)
  let X : J → (Key → ℝ) → ℝ := fun l ω => ω (pvEKey l.1)
  have hX : iIndepFun X PE :=
    hI.precomp (g := fun l : J => pvEKey l.1) (fun l l' hll => Subtype.ext (pvEKey_injective hll))
  have hlaw : ∀ k : Key, PE.map (fun ω : Key → ℝ => ω k) = pLaw k.2 := fun k => map_eval_PE k
  have hG : ∀ l : J, HasGaussianLaw (X l) PE := by
    intro l
    have : IsGaussian (PE.map (X l)) := by
      show IsGaussian (PE.map (fun ω : Key → ℝ => ω (pvEKey l.1)))
      rw [hlaw]; exact (by rw [show (pvEKey l.1).2 = pvN01 from rfl, pLaw_pvN01]; infer_instance)
    exact IsGaussian.hasGaussianLaw (measurable_pi_apply _).aemeasurable
  have hvec := hX.hasGaussianLaw hG
  let L : (J → ℝ) →L[ℝ] ℝ × ℝ :=
    (∑ l : J, a l.1 • ContinuousLinearMap.proj l).prod (∑ l : J, w l.1 • ContinuousLinearMap.proj l)
  have hpair : HasGaussianLaw (fun ω : Key → ℝ =>
      (∑ l ∈ J, a l * ω (pvEKey l), ∑ l ∈ J, w l * ω (pvEKey l))) PE := by
    have e : (fun ω : Key → ℝ => (∑ l ∈ J, a l * ω (pvEKey l), ∑ l ∈ J, w l * ω (pvEKey l))) =
        fun ω => L (fun l : J => X l ω) := by
      funext ω
      simp only [L, X, ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_sum',
        Finset.sum_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.proj_apply,
        smul_eq_mul]
      rw [Finset.sum_coe_sort J (fun l => a l * ω (pvEKey l)),
        Finset.sum_coe_sort J (fun l => w l * ω (pvEKey l))]
    rw [e]
    exact hvec.map_fun L
  refine hpair.indepFun_of_covariance_eq_zero ?_
  have hmem : ∀ l : ℕ, MemLp (fun ω : Key → ℝ => ω (pvEKey l)) 2 PE := by
    intro l
    have : IsGaussian (PE.map (fun ω : Key → ℝ => ω (pvEKey l))) := by
      rw [hlaw]; exact (by rw [show (pvEKey l).2 = pvN01 from rfl, pLaw_pvN01]; infer_instance)
    exact (IsGaussian.hasGaussianLaw (measurable_pi_apply _).aemeasurable).memLp_two
  have hvar1 : ∀ l : ℕ, Var[fun ω : Key → ℝ => ω (pvEKey l); PE] = 1 := by
    intro l
    have h1 : PE.map (fun ω : Key → ℝ => ω (pvEKey l)) = gaussianReal 0 1 := by
      rw [hlaw]; exact pLaw_pvN01
    have := variance_map (μ := PE) (X := id) (Y := fun ω : Key → ℝ => ω (pvEKey l))
      (by rw [h1]; exact aemeasurable_id) (measurable_pi_apply _).aemeasurable
    rw [h1, variance_id_gaussianReal] at this
    simpa [Function.comp_def] using this.symm
  have hcov1 : ∀ l l' : ℕ, cov[fun ω : Key → ℝ => ω (pvEKey l),
      fun ω : Key → ℝ => ω (pvEKey l'); PE] = if l = l' then 1 else 0 := by
    intro l l'
    by_cases hll : l = l'
    · subst hll
      rw [if_pos rfl, covariance_self (measurable_pi_apply _).aemeasurable, hvar1]
    · rw [if_neg hll]
      refine IndepFun.covariance_eq_zero ?_ (hmem l) (hmem l')
      refine indepFun_of_disjoint (S := {pvEKey l}) (T := {pvEKey l'}) ?_
        (measurable_pi_apply _) (measurable_pi_apply _) ?_ ?_
      · simpa using fun h => hll (pvEKey_injective h)
      · intro ω ω' h; exact h _ (by simp)
      · intro ω ω' h; exact h _ (by simp)
  have hcs := covariance_fun_sum_fun_sum' (μ := PE) (s := J) (t := J)
    (X := fun l (ω : Key → ℝ) => a l * ω (pvEKey l)) (Y := fun l (ω : Key → ℝ) => w l * ω (pvEKey l))
    (fun l _ => (hmem l).const_mul (a l)) (fun l _ => (hmem l).const_mul (w l))
  rw [hcs]
  have : ∀ l l' : ℕ, cov[fun ω : Key → ℝ => a l * ω (pvEKey l),
      fun ω : Key → ℝ => w l' * ω (pvEKey l'); PE] = a l * w l' * (if l = l' then 1 else 0) := by
    intro l l'
    rw [covariance_const_mul_left, covariance_const_mul_right, hcov1]; ring
  simp only [this]
  simp [Finset.sum_ite_eq, h]

/-- `(√(1+(b-1)ρ) - √(1-ρ)) / b`: weight of the block sum in the exchangeable eigen form. -/
noncomputable def pvC0 (rho : ℚ) (b : ℕ) : ℝ :=
  (Real.sqrt ((1 + ((b : ℚ) - 1) * rho : ℚ) : ℝ) - Real.sqrt ((1 - rho : ℚ) : ℝ)) / b

lemma evalE_pvZ_neg (mu : List ℚ) (bs : List ℕ) (rho : ℚ) (hρ : ¬ 0 ≤ rho)
    (k idx start b : ℕ) (hB : pvBlock bs k = (idx, start, b)) (ω : Key → ℝ) :
    evalE (pvZ mu bs rho k) ω = ((mu.getD k 0 : ℚ) : ℝ) +
      Real.sqrt ((1 - rho : ℚ) : ℝ) * ω (pvEKey k) +
      pvC0 rho b * ∑ l ∈ (List.range' start b).toFinset, ω (pvEKey l) := by
  have hnd : (List.range' start b).Nodup := List.nodup_range'
  simp only [pvZ, hB, if_neg hρ, evalE, evalE_pvBlockSum, pvEKey, pvC0]
  rw [← List.sum_toFinset _ hnd, ← Finset.mul_sum]
  push_cast
  ring

lemma pvC0_facts (rho : ℚ) (b : ℕ) (hb : 1 ≤ b) (hA : 0 ≤ 1 + ((b : ℚ) - 1) * rho)
    (hB : 0 ≤ 1 - rho) :
    (b : ℝ) * pvC0 rho b ^ 2 + 2 * pvC0 rho b * Real.sqrt ((1 - rho : ℚ) : ℝ) = (rho : ℝ) ∧
    (b : ℝ) * pvC0 rho b ^ 2 + 2 * pvC0 rho b * Real.sqrt ((1 - rho : ℚ) : ℝ) +
      Real.sqrt ((1 - rho : ℚ) : ℝ) ^ 2 = 1 := by
  have hb0 : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hs2 : Real.sqrt ((1 - rho : ℚ) : ℝ) ^ 2 = 1 - (rho : ℝ) := by
    rw [sqrt_sq_rat hB]; push_cast; ring
  have ht2 : Real.sqrt ((1 + ((b : ℚ) - 1) * rho : ℚ) : ℝ) ^ 2 = 1 + ((b : ℝ) - 1) * (rho : ℝ) := by
    rw [sqrt_sq_rat hA]; push_cast; ring
  set s := Real.sqrt ((1 - rho : ℚ) : ℝ) with hs
  set t := Real.sqrt ((1 + ((b : ℚ) - 1) * rho : ℚ) : ℝ) with ht
  have hc0 : (b : ℝ) * pvC0 rho b = t - s := by
    unfold pvC0; rw [← hs, ← ht]; field_simp
  have h1 : (b : ℝ) * pvC0 rho b ^ 2 + 2 * pvC0 rho b * s = (rho : ℝ) := by
    apply mul_left_cancel₀ hb0
    linear_combination ((b : ℝ) * pvC0 rho b + (t - s) + 2 * s) * hc0 + ht2 - hs2
  refine ⟨h1, ?_⟩
  linarith

/-- Coefficient of `e_l` in `z_p` (eigen form, zero mean): `c0 + [l = p] s`. -/
def pvCoef (c0 s : ℝ) (p l : ℕ) : ℝ := c0 + if l = p then s else 0

lemma sum_coef_prod (J : Finset ℕ) (c0 s : ℝ) (p q : ℕ) (hp : p ∈ J) (hq : q ∈ J) :
    ∑ l ∈ J, pvCoef c0 s p l * pvCoef c0 s q l =
      J.card * c0 ^ 2 + 2 * c0 * s + (if p = q then s ^ 2 else 0) := by
  simp only [pvCoef]
  have h1 : ∀ l, (c0 + if l = p then s else 0) * (c0 + if l = q then s else 0) =
      c0 ^ 2 + (c0 * s) * (if l = p then 1 else 0) + (c0 * s) * (if l = q then 1 else 0) +
        s ^ 2 * (if l = p then (if l = q then 1 else 0) else 0) := by
    intro l; split_ifs <;> ring
  have h2 : ∑ l ∈ J, (if l = p then (if l = q then (1 : ℝ) else 0) else 0) =
      if p = q then 1 else 0 := by
    by_cases hpq : p = q
    · subst hpq; simp [hp]
    · rw [if_neg hpq]
      refine Finset.sum_eq_zero fun l _ => ?_
      by_cases hl : l = p
      · subst hl; simp [hpq]
      · simp [hl]
  simp only [h1, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, h2]
  simp only [Finset.sum_ite_eq', hp, hq, if_true]
  split_ifs <;> ring

lemma sum_coef_apply (J : Finset ℕ) (c0 s : ℝ) (p : ℕ) (hp : p ∈ J) (x : ℕ → ℝ) :
    ∑ l ∈ J, pvCoef c0 s p l * x l = c0 * ∑ l ∈ J, x l + s * x p := by
  simp only [pvCoef]
  have h1 : ∀ l, (c0 + if l = p then s else 0) * x l =
      c0 * x l + s * (if l = p then x l else 0) := by
    intro l; split_ifs <;> ring
  simp only [h1, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_eq', hp, if_true]

/-- **Contradiction core.** If `z_j = μ_0 + ρ U + W` with `U ~ N(0,1)` independent of a
non-degenerate centred normal `W` and `ρ < 0`, then `P(p_j ≥ 1/2, p_i ∈ ·)` has no nondecreasing
density: `P(p_j ≥ 1/2 | p_i ≤ 1/2) > P(p_j ≥ 1/2 | p_i > 1/2)`. -/
theorem prds_neg_contra {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (U W : Ω → ℝ) (hU : Measurable U) (hW : Measurable W) (hind : IndepFun U W P)
    (hlaw : P.map U = gaussianReal 0 1) (v : NNReal) (hv : v ≠ 0)
    (hWlaw : P.map W = gaussianReal 0 v) (μ0 ρ : ℝ) (hρ : ρ < 0) (g : ℝ → ℝ) (hg : Monotone g)
    (hvers : ∀ B : Set ℝ, MeasurableSet B →
      P {ω | μ0 + ρ * U ω + W ω ≤ 0 ∧ 1 - Phi (U ω) ∈ B} =
        ∫⁻ t in B ∩ Icc (0 : ℝ) 1, ENNReal.ofReal (g t)) : False := by
  set ψ : ℝ → ℝ≥0∞ := fun u => gaussianReal 0 v (Iic (-μ0 - ρ * u)) with hψ
  have hmapUW : P.map (fun ω => (U ω, W ω)) = (gaussianReal 0 1).prod (gaussianReal 0 v) := by
    rw [← hlaw, ← hWlaw]
    exact (indepFun_iff_map_prod_eq_prod_map_map hU.aemeasurable hW.aemeasurable).1 hind
  -- the formula
  have hform : ∀ B : Set ℝ, MeasurableSet B →
      P {ω | μ0 + ρ * U ω + W ω ≤ 0 ∧ 1 - Phi (U ω) ∈ B} =
        ∫⁻ u, {u : ℝ | 1 - Phi u ∈ B}.indicator ψ u ∂(gaussianReal 0 1) := by
    intro B hB
    let A : Set (ℝ × ℝ) := {x | μ0 + ρ * x.1 + x.2 ≤ 0 ∧ 1 - Phi x.1 ∈ B}
    have hA : MeasurableSet A := by
      show MeasurableSet ({x : ℝ × ℝ | μ0 + ρ * x.1 + x.2 ≤ 0} ∩ {x : ℝ × ℝ | 1 - Phi x.1 ∈ B})
      refine MeasurableSet.inter ?_ ?_
      · exact measurableSet_le (by fun_prop) measurable_const
      · exact (measurable_const.sub (measurable_Phi.comp measurable_fst)) hB
    have hev : {ω | μ0 + ρ * U ω + W ω ≤ 0 ∧ 1 - Phi (U ω) ∈ B} =
        (fun ω => (U ω, W ω)) ⁻¹' A := rfl
    rw [hev, ← Measure.map_apply (hU.prodMk hW) hA, hmapUW, Measure.prod_apply hA]
    refine lintegral_congr fun u => ?_
    by_cases hu : 1 - Phi u ∈ B
    · have : Prod.mk u ⁻¹' A = Iic (-μ0 - ρ * u) := by
        ext y; simp only [A, mem_preimage, mem_setOf_eq, hu, and_true, mem_Iic]
        constructor <;> intro h <;> linarith
      simp [this, hu, hψ]
    · have : Prod.mk u ⁻¹' A = ∅ := by
        ext y; simp [A, hu]
      simp [this, hu]
  -- `ψ` is strictly increasing
  have hψmono : StrictMono ψ := by
    intro u u' huu
    have hlt : -μ0 - ρ * u < -μ0 - ρ * u' := by nlinarith
    have hpos : gaussianReal 0 v (Ioc (-μ0 - ρ * u) (-μ0 - ρ * u')) ≠ 0 := by
      intro h0
      have := gaussianReal_absolutelyContinuous' 0 hv h0
      rw [Real.volume_Ioc] at this
      simp at this
      linarith
    have hsplit : gaussianReal 0 v (Iic (-μ0 - ρ * u')) =
        gaussianReal 0 v (Iic (-μ0 - ρ * u)) + gaussianReal 0 v (Ioc (-μ0 - ρ * u) (-μ0 - ρ * u')) := by
      rw [← measure_union (Set.Iic_disjoint_Ioc le_rfl) measurableSet_Ioc,
        Iic_union_Ioc_eq_Iic hlt.le]
    show gaussianReal 0 v (Iic (-μ0 - ρ * u)) < gaussianReal 0 v (Iic (-μ0 - ρ * u'))
    rw [hsplit]
    exact ENNReal.lt_add_right (measure_ne_top _ _) hpos
  have hψm : Measurable ψ := hψmono.monotone.measurable
  have hψ1 : ∀ u, ψ u ≤ 1 := fun u => prob_le_one
  have hPhi0 : Phi 0 = 1 / 2 := by
    have := Phi_neg 0
    simp only [neg_zero] at this
    linarith
  have hS1 : {u : ℝ | 1 - Phi u ∈ Iic (1 / 2 : ℝ)} = Ici 0 := by
    ext u
    simp only [mem_setOf_eq, mem_Iic, mem_Ici]
    rw [← Phi_strictMono.le_iff_le (a := 0) (b := u), hPhi0]
    constructor <;> intro h <;> linarith
  have hS2 : {u : ℝ | 1 - Phi u ∈ Ioi (1 / 2 : ℝ)} = Iio 0 := by
    ext u
    simp only [mem_setOf_eq, mem_Ioi, mem_Iio]
    rw [← Phi_strictMono.lt_iff_lt (a := u) (b := 0), hPhi0]
    constructor <;> intro h <;> linarith
  have hneg : (gaussianReal 0 1).map (fun x : ℝ => -x) = gaussianReal 0 1 := by
    simpa using gaussianReal_map_neg (μ := (0 : ℝ)) (v := 1)
  -- the two sides of the version identity
  have hL1 : ∫⁻ u in Ici (0 : ℝ), ψ u ∂(gaussianReal 0 1) =
      ∫⁻ t in Iic (1 / 2 : ℝ) ∩ Icc (0 : ℝ) 1, ENNReal.ofReal (g t) := by
    rw [← hvers (Iic (1 / 2)) measurableSet_Iic, hform _ measurableSet_Iic, hS1,
      lintegral_indicator measurableSet_Ici]
  have hL2 : ∫⁻ u in Iio (0 : ℝ), ψ u ∂(gaussianReal 0 1) =
      ∫⁻ t in Ioi (1 / 2 : ℝ) ∩ Icc (0 : ℝ) 1, ENNReal.ofReal (g t) := by
    rw [← hvers (Ioi (1 / 2)) measurableSet_Ioi, hform _ measurableSet_Ioi, hS2,
      lintegral_indicator measurableSet_Iio]
  -- Gaussian side: `L2 < L1`
  have hlt : ∫⁻ u in Iio (0 : ℝ), ψ u ∂(gaussianReal 0 1) <
      ∫⁻ u in Ici (0 : ℝ), ψ u ∂(gaussianReal 0 1) := by
    have hFm : Measurable ((Iio (0 : ℝ)).indicator ψ) := hψm.indicator measurableSet_Iio
    have hflip : ∫⁻ u in Iio (0 : ℝ), ψ u ∂(gaussianReal 0 1) =
        ∫⁻ u in Ioi (0 : ℝ), ψ (-u) ∂(gaussianReal 0 1) := by
      rw [← lintegral_indicator measurableSet_Iio, ← lintegral_indicator measurableSet_Ioi]
      calc ∫⁻ u, (Iio (0 : ℝ)).indicator ψ u ∂(gaussianReal 0 1)
          = ∫⁻ u, (Iio (0 : ℝ)).indicator ψ u ∂((gaussianReal 0 1).map (fun x : ℝ => -x)) := by
            rw [hneg]
        _ = ∫⁻ u, (Iio (0 : ℝ)).indicator ψ (-u) ∂(gaussianReal 0 1) :=
            lintegral_map hFm measurable_neg
        _ = _ := by
            refine lintegral_congr fun u => ?_
            by_cases hu : 0 < u
            · simp [Set.indicator_of_mem, hu, show -u < 0 by linarith]
            · simp [hu, show ¬ (-u < 0) by linarith]
    have hne : (gaussianReal 0 1).restrict (Ioi (0 : ℝ)) ≠ 0 := by
      intro h0
      have := volume_ac_gauss01 (Measure.restrict_eq_zero.1 h0)
      simp at this
    have hfin : ∫⁻ u in Ioi (0 : ℝ), ψ (-u) ∂(gaussianReal 0 1) ≠ ⊤ := by
      refine ne_top_of_le_ne_top ENNReal.one_ne_top ?_
      calc ∫⁻ u in Ioi (0 : ℝ), ψ (-u) ∂(gaussianReal 0 1)
          ≤ ∫⁻ _ in Ioi (0 : ℝ), 1 ∂(gaussianReal 0 1) := lintegral_mono fun u => hψ1 _
        _ = (gaussianReal 0 1) (Ioi (0 : ℝ)) := by simp
        _ ≤ 1 := prob_le_one
    rw [hflip]
    calc ∫⁻ u in Ioi (0 : ℝ), ψ (-u) ∂(gaussianReal 0 1)
        < ∫⁻ u in Ioi (0 : ℝ), ψ u ∂(gaussianReal 0 1) := by
          refine lintegral_strict_mono hne hψm.aemeasurable hfin ?_
          refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun u hu => ?_)
          exact hψmono (by simp only [mem_Ioi] at hu; linarith)
      _ ≤ ∫⁻ u in Ici (0 : ℝ), ψ u ∂(gaussianReal 0 1) :=
          lintegral_mono_set Ioi_subset_Ici_self
  -- monotone `g` side: `R1 ≤ R2`
  have hR : ∫⁻ t in Iic (1 / 2 : ℝ) ∩ Icc (0 : ℝ) 1, ENNReal.ofReal (g t) ≤
      ∫⁻ t in Ioi (1 / 2 : ℝ) ∩ Icc (0 : ℝ) 1, ENNReal.ofReal (g t) := by
    have e1 : Iic (1 / 2 : ℝ) ∩ Icc (0 : ℝ) 1 = Icc 0 (1 / 2) := by
      ext x; simp only [mem_inter_iff, mem_Iic, mem_Icc]
      constructor
      · rintro ⟨h, h', _⟩; exact ⟨h', h⟩
      · rintro ⟨h, h'⟩; exact ⟨h', h, by linarith⟩
    have e2 : Ioi (1 / 2 : ℝ) ∩ Icc (0 : ℝ) 1 = Ioc (1 / 2) 1 := by
      ext x; simp only [mem_inter_iff, mem_Ioi, mem_Icc, mem_Ioc]
      constructor
      · rintro ⟨h, _, h'⟩; exact ⟨h, h'⟩
      · rintro ⟨h, h'⟩; exact ⟨h, by linarith, h'⟩
    have hlo : ∫⁻ t in Icc (0 : ℝ) (1 / 2), ENNReal.ofReal (g t) ≤
        ENNReal.ofReal (g (1 / 2)) * ENNReal.ofReal (1 / 2) := by
      calc ∫⁻ t in Icc (0 : ℝ) (1 / 2), ENNReal.ofReal (g t)
          ≤ ∫⁻ _ in Icc (0 : ℝ) (1 / 2), ENNReal.ofReal (g (1 / 2)) :=
            setLIntegral_mono' measurableSet_Icc fun t ht =>
              ENNReal.ofReal_le_ofReal (hg ht.2)
        _ = _ := by rw [setLIntegral_const, Real.volume_Icc]; norm_num
    have hhi : ENNReal.ofReal (g (1 / 2)) * ENNReal.ofReal (1 / 2) ≤
        ∫⁻ t in Ioc (1 / 2 : ℝ) 1, ENNReal.ofReal (g t) := by
      calc ENNReal.ofReal (g (1 / 2)) * ENNReal.ofReal (1 / 2)
          = ∫⁻ _ in Ioc (1 / 2 : ℝ) 1, ENNReal.ofReal (g (1 / 2)) := by
            rw [setLIntegral_const, Real.volume_Ioc]; norm_num
        _ ≤ _ := setLIntegral_mono' measurableSet_Ioc fun t ht =>
              ENNReal.ofReal_le_ofReal (hg ht.1.le)
    rw [e1, e2]
    exact hlo.trans hhi
  rw [hL1, hL2] at hlt
  exact absurd hlt (not_lt.2 hR)

/-- **PRDS fails for `ρ < 0`.** If `i` is a null and `j ≠ i` lies in the same block, the
    increasing set `{p_j ≥ 1/2}` has no nondecreasing conditional probability given `p_i`. -/
theorem not_prds_gaussianPValues (m : ℕ) (mu : List ℚ) (bs : List ℕ) (rho : ℚ)
    (hv : pvValid m mu bs rho = true) (hneg : rho < 0) (i j : ℕ) (hi : i < m) (hj : j < m)
    (hij : i ≠ j) (hmu : mu[i]? = some 0) (hblk : pvBlock bs i = pvBlock bs j) :
    ¬ DgpPrds (.gaussianPValues m mu bs rho) := by
  intro hP
  classical
  have hv' := hv
  simp only [pvValid, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq,
    List.all_eq_true] at hv'
  obtain ⟨⟨⟨⟨_, hbs⟩, hsum⟩, _⟩, hpsd⟩ := hv'
  have hpos : ∀ s ∈ bs, 1 ≤ s := fun s hs => by simpa using hbs s hs
  have hρ : ¬ 0 ≤ rho := not_le.2 hneg
  have hmu0 : mu.getD i 0 = 0 := by simp [List.getD_eq_getElem?_getD, hmu]
  obtain ⟨idx, start, b, hB⟩ : ∃ idx start b, pvBlock bs i = (idx, start, b) := ⟨_, _, _, rfl⟩
  have hBj : pvBlock bs j = (idx, start, b) := hblk.symm.trans hB
  have hs1 := pvBlockAux_spec bs i 0 0 hpos (Nat.zero_le _) (by simpa [hsum] using hi)
  have hs2 := pvBlockAux_spec bs j 0 0 hpos (Nat.zero_le _) (by simpa [hsum] using hj)
  rw [show pvBlockAux bs i 0 0 = (idx, start, b) from hB] at hs1
  rw [show pvBlockAux bs j 0 0 = (idx, start, b) from hBj] at hs2
  simp only at hs1 hs2
  obtain ⟨hst1, hib1, hb1, hbmem⟩ := hs1
  obtain ⟨hst2, hib2, _, _⟩ := hs2
  obtain ⟨hρ1, hA⟩ : -1 < rho ∧ 0 ≤ 1 + ((b : ℚ) - 1) * rho := by
    rcases hpsd with h | h
    · exact absurd h hρ
    · exact ⟨h.1, h.2 b hbmem⟩
  have hB1 : (0 : ℚ) ≤ 1 - rho := by linarith
  obtain ⟨J, hJ⟩ : ∃ J : Finset ℕ, J = (List.range' start b).toFinset := ⟨_, rfl⟩
  have hiJ : i ∈ J := by simp only [hJ, List.mem_toFinset, List.mem_range'_1]; omega
  have hjJ : j ∈ J := by simp only [hJ, List.mem_toFinset, List.mem_range'_1]; omega
  have hcard : (J.card : ℝ) = b := by
    rw [hJ, List.toFinset_card_of_nodup List.nodup_range']; simp
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = Real.sqrt ((1 - rho : ℚ) : ℝ) := ⟨_, rfl⟩
  obtain ⟨c0, hc0⟩ : ∃ c0 : ℝ, c0 = pvC0 rho b := ⟨_, rfl⟩
  obtain ⟨hf1, hf2⟩ := pvC0_facts rho b hb1 hA hB1
  rw [← hs, ← hc0] at hf1 hf2
  have hzform : ∀ (k : ℕ) (ω : Key → ℝ), k ∈ J → pvBlock bs k = (idx, start, b) →
      evalE (pvZ mu bs rho k) ω = ((mu.getD k 0 : ℚ) : ℝ) +
        ∑ l ∈ J, pvCoef c0 s k l * ω (pvEKey l) := by
    intro k ω hkJ hk
    rw [evalE_pvZ_neg mu bs rho hρ k idx start b hk ω, ← hs, ← hc0, ← hJ,
      sum_coef_apply J c0 s k hkJ]
    ring
  -- coefficient identities
  have Sii : ∑ l ∈ J, pvCoef c0 s i l * pvCoef c0 s i l = 1 := by
    rw [sum_coef_prod J c0 s i i hiJ hiJ, hcard]; simp only [if_true]; linarith
  have Sjj : ∑ l ∈ J, pvCoef c0 s j l * pvCoef c0 s j l = 1 := by
    rw [sum_coef_prod J c0 s j j hjJ hjJ, hcard]; simp only [if_true]; linarith
  have Sij : ∑ l ∈ J, pvCoef c0 s i l * pvCoef c0 s j l = rho := by
    rw [sum_coef_prod J c0 s i j hiJ hjJ, hcard, if_neg hij]; linarith
  have Sji : ∑ l ∈ J, pvCoef c0 s j l * pvCoef c0 s i l = rho := by
    simp only [mul_comm (pvCoef c0 s j _)]; exact Sij
  obtain ⟨w, hw⟩ : ∃ w : ℕ → ℝ, w = fun l => pvCoef c0 s j l - rho * pvCoef c0 s i l := ⟨_, rfl⟩
  have hcoef0 : ∑ l ∈ J, pvCoef c0 s i l * w l = 0 := by
    have : ∀ l, pvCoef c0 s i l * w l =
        pvCoef c0 s i l * pvCoef c0 s j l - rho * (pvCoef c0 s i l * pvCoef c0 s i l) := by
      intro l; rw [hw]; ring
    simp only [this, Finset.sum_sub_distrib, ← Finset.mul_sum, Sii, Sij]; ring
  have hwsq : ∑ l ∈ J, w l ^ 2 = 1 - (rho : ℝ) ^ 2 := by
    have : ∀ l, w l ^ 2 = pvCoef c0 s j l * pvCoef c0 s j l -
        (2 * rho) * (pvCoef c0 s j l * pvCoef c0 s i l) +
        (rho : ℝ) ^ 2 * (pvCoef c0 s i l * pvCoef c0 s i l) := by
      intro l; rw [hw]; ring
    simp only [this, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, Sii, Sjj, Sji]
    ring
  have hrho2 : (rho : ℝ) ^ 2 < 1 := by
    have h1 : (-1 : ℝ) < rho := by exact_mod_cast hρ1
    have h2 : (rho : ℝ) < 0 := by exact_mod_cast hneg
    nlinarith
  -- the random variables
  obtain ⟨U, hU⟩ : ∃ U : (Key → ℝ) → ℝ,
      U = fun ω => ∑ l ∈ J, pvCoef c0 s i l * ω (pvEKey l) := ⟨_, rfl⟩
  obtain ⟨W, hW⟩ : ∃ W : (Key → ℝ) → ℝ,
      W = fun ω => ∑ l ∈ J, w l * ω (pvEKey l) := ⟨_, rfl⟩
  have hUm : Measurable U := by
    rw [hU]; exact Finset.measurable_sum _ (fun l _ => measurable_const.mul (measurable_pi_apply _))
  have hWm : Measurable W := by
    rw [hW]; exact Finset.measurable_sum _ (fun l _ => measurable_const.mul (measurable_pi_apply _))
  have hzi : ∀ ω : Key → ℝ, evalE (pvZ mu bs rho i) ω = U ω := by
    intro ω; rw [hzform i ω hiJ hB, hmu0, hU]; simp
  have hzj : ∀ ω : Key → ℝ, evalE (pvZ mu bs rho j) ω =
      ((mu.getD j 0 : ℚ) : ℝ) + rho * U ω + W ω := by
    intro ω
    rw [hzform j ω hjJ hBj, hU, hW, hw]
    have : ∀ l, pvCoef c0 s j l * ω (pvEKey l) =
        (rho : ℝ) * (pvCoef c0 s i l * ω (pvEKey l)) +
          (pvCoef c0 s j l - rho * pvCoef c0 s i l) * ω (pvEKey l) := by
      intro l; ring
    simp only [this, Finset.sum_add_distrib, ← Finset.mul_sum]
    ring
  have hind : IndepFun U W PE := by
    rw [hU, hW]; exact indepFun_lincomb J (pvCoef c0 s i) w hcoef0
  have hlawU : PE.map U = gaussianReal 0 1 := by
    have e : evalE (pvZ mu bs rho i) = U := funext hzi
    rw [← e]; exact pvZ_law m mu bs rho hv i hi hmu
  obtain ⟨vv, hvv, hmapW⟩ := law_sum (fun l : ℕ => pvEKey l) pvEKey_injective
    (fun _ => pLaw_pvN01) w J
  have hvv0 : vv ≠ 0 := by
    intro h0
    have h1 : (vv : ℝ) = 0 := by rw [h0]; simp
    linarith [hvv, hwsq, hrho2]
  have hlawW : PE.map W = gaussianReal 0 vv := by rw [hW]; exact hmapW
  -- the increasing set `{p_j ≥ 1/2}`
  let D : Set (Fin m → ℝ) := {x | 1 / 2 ≤ x ⟨j, hj⟩}
  have hD : MeasurableSet D := measurableSet_le measurable_const (measurable_pi_apply _)
  have hDinc : ∀ x y : Fin m → ℝ, x ∈ D → x ≤ y → y ∈ D := fun x y hx hxy =>
    le_trans hx (hxy _)
  obtain ⟨g, hgm, -, hvers⟩ := hP i hi hmu D hD hDinc
  refine prds_neg_contra PE U W hUm hWm hind hlawU vv hvv0 hlawW ((mu.getD j 0 : ℚ) : ℝ)
    (rho : ℝ) (by exact_mod_cast hneg) g hgm (fun B hB => ?_)
  rw [← hvers B hB]
  congr 1
  ext ω
  have hpj : evalE (pvP mu bs rho j) ω = 1 - Phi (((mu.getD j 0 : ℚ) : ℝ) + rho * U ω + W ω) := by
    rw [evalE_pvP, hzj]
  have hpi : evalE (pvP mu bs rho i) ω = 1 - Phi (U ω) := by rw [evalE_pvP, hzi]
  have hPhi0 : Phi 0 = 1 / 2 := by
    have := Phi_neg 0
    simp only [neg_zero] at this
    linarith
  simp only [mem_setOf_eq, D, hpj, hpi]
  rw [and_congr_left_iff]
  intro _
  rw [show (1 : ℝ) / 2 ≤ 1 - Phi (((mu.getD j 0 : ℚ) : ℝ) + rho * U ω + W ω) ↔
      Phi (((mu.getD j 0 : ℚ) : ℝ) + rho * U ω + W ω) ≤ Phi 0 by rw [hPhi0]; constructor <;> intro h <;> linarith]
  exact Phi_strictMono.le_iff_le.symm

end DGPType.Model
