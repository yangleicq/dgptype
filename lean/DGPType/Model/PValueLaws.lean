import DGPType.Model.Basic

/-!
# DGPType.Model.PValueLaws

Uniform null p-values of the Gaussian p-value DGP (`DGP.gaussianPValues`).

* `Phi` is the CDF used by `evalE (.ncdf _)`; it is continuous and strictly increasing
  (`gaussianReal 0 1` has a positive density), and the **probability integral transform**
  `Phi_map_gaussian : (gaussianReal 0 1).map Phi = volume.restrict (Icc 0 1)` is proved from
  the intermediate value theorem (Mathlib has no PIT).
* `law_sum`: a finite linear combination `Σ a_j ω(κ j)` of independent `N(0, 1)` coordinates is
  `N(0, Σ a_j²)` (induction with `gaussianReal_add_gaussianReal_of_indepFun`).
* `pvZ_law`: the generated score `z_i` of a valid `gaussianPValues` DGP with `μ_i = 0` is
  `N(0, 1)`, in the one-factor form (`ρ ≥ 0`) and in the exchangeable eigen form (`ρ < 0`,
  using `1 + (b - 1) ρ ≥ 0`).
* `DgpNullsUniform` and `nullsUniform_gaussianPValues`: every null `p_i = 1 - Φ(z_i)` is `U[0, 1]`.
-/

open MeasureTheory ProbabilityTheory Set Filter Topology

namespace DGPType.Model

-- ---------------------------------------------------------------------------
-- The standard normal CDF and the probability integral transform
-- ---------------------------------------------------------------------------

/-- The CDF interpreted by `evalE (.ncdf _)`. -/
noncomputable def Phi (x : ℝ) : ℝ := (gaussianReal 0 1 (Iic x)).toReal

lemma Phi_eq_cdf (x : ℝ) : Phi x = cdf (gaussianReal 0 1) x := by
  rw [cdf_eq_real, measureReal_def]; rfl

instance instNullSingletonGauss01 : NullSingletonClass (gaussianReal 0 1) :=
  nullSingletonClass_gaussianReal one_ne_zero

lemma Phi_nonneg (x : ℝ) : 0 ≤ Phi x := by rw [Phi_eq_cdf]; exact cdf_nonneg _ x

lemma Phi_le_one (x : ℝ) : Phi x ≤ 1 := by rw [Phi_eq_cdf]; exact cdf_le_one _ x

lemma volume_ac_gauss01 : (volume : Measure ℝ) ≪ gaussianReal 0 1 :=
  gaussianReal_absolutelyContinuous' 0 one_ne_zero

lemma Phi_strictMono : StrictMono Phi := by
  intro x y hxy
  have hpos : gaussianReal 0 1 (Ioc x y) ≠ 0 := by
    intro h0
    have := volume_ac_gauss01 h0
    rw [Real.volume_Ioc] at this
    simp at this
    linarith
  have hsplit : gaussianReal 0 1 (Iic y) =
      gaussianReal 0 1 (Iic x) + gaussianReal 0 1 (Ioc x y) := by
    rw [← measure_union (Set.Iic_disjoint_Ioc le_rfl) measurableSet_Ioc,
      Iic_union_Ioc_eq_Iic hxy.le]
  unfold Phi
  rw [hsplit, ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
  have : 0 < (gaussianReal 0 1 (Ioc x y)).toReal :=
    ENNReal.toReal_pos hpos (measure_ne_top _ _)
  linarith

lemma Phi_pos (x : ℝ) : 0 < Phi x :=
  lt_of_le_of_lt (Phi_nonneg (x - 1)) (Phi_strictMono (by linarith))

lemma continuous_Phi : Continuous Phi := by
  have : Phi = cdf (gaussianReal 0 1) := funext Phi_eq_cdf
  rw [this, continuous_iff_continuousAt]
  intro x
  rw [(monotone_cdf _).continuousAt_iff_leftLim_eq_rightLim]
  have hr : Function.rightLim (cdf (gaussianReal 0 1)) x = cdf (gaussianReal 0 1) x :=
    (cdf (gaussianReal 0 1)).rightLim_eq x
  have hl : Function.leftLim (cdf (gaussianReal 0 1)) x = cdf (gaussianReal 0 1) x := by
    have h0 : (cdf (gaussianReal 0 1)).measure {x} = 0 := by
      rw [measure_cdf]; exact measure_singleton x
    rw [StieltjesFunction.measure_singleton, ENNReal.ofReal_eq_zero] at h0
    exact le_antisymm ((monotone_cdf _).leftLim_le le_rfl) (by linarith)
  rw [hl, hr]

lemma measurable_Phi : Measurable Phi := continuous_Phi.measurable

/-- `Φ(-x) = 1 - Φ(x)`. -/
lemma Phi_neg (x : ℝ) : Phi (-x) = 1 - Phi x := by
  have hneg : (gaussianReal 0 1).map (fun x : ℝ => -x) = gaussianReal 0 1 := by
    simpa using gaussianReal_map_neg (μ := (0 : ℝ)) (v := 1)
  have h1 : gaussianReal 0 1 (Iic (-x)) = gaussianReal 0 1 (Ici x) := by
    conv_rhs => rw [← hneg]
    rw [Measure.map_apply measurable_neg measurableSet_Ici]
    congr 1; ext y; simp [le_neg]
  have h2 : gaussianReal 0 1 (Ici x) = 1 - gaussianReal 0 1 (Iic x) := by
    have : Ici x = (Iio x)ᶜ := (compl_Iio).symm
    rw [this, prob_compl_eq_one_sub measurableSet_Iio]
    congr 1
    exact measure_congr Iio_ae_eq_Iic
  unfold Phi
  rw [h1, h2, ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top]
  simp

/-- **Probability integral transform** for the standard normal: `Φ(Z) ~ U[0, 1]`. -/
theorem Phi_map_gaussian :
    (gaussianReal 0 1).map Phi = (volume : Measure ℝ).restrict (Icc (0 : ℝ) 1) := by
  haveI : IsFiniteMeasure ((gaussianReal 0 1).map Phi) := inferInstance
  refine Measure.ext_of_Iic _ _ (fun t => ?_)
  rw [Measure.map_apply measurable_Phi measurableSet_Iic,
    Measure.restrict_apply measurableSet_Iic]
  rcases lt_or_ge t 0 with ht0 | ht0
  · have h1 : Phi ⁻¹' Iic t = ∅ := by
      ext x; simp only [mem_preimage, mem_Iic, mem_empty_iff_false, iff_false, not_le]
      linarith [Phi_nonneg x]
    have h2 : Iic t ∩ Icc (0 : ℝ) 1 = ∅ := by
      ext x; simp only [mem_inter_iff, mem_Iic, mem_Icc, mem_empty_iff_false, iff_false]
      rintro ⟨h, h', _⟩; linarith
    rw [h1, h2]; simp
  · rcases lt_or_ge t 1 with ht1 | ht1
    · rcases eq_or_lt_of_le ht0 with h0 | h0
      · subst h0
        have h1 : Phi ⁻¹' Iic 0 = ∅ := by
          ext x; simp only [mem_preimage, mem_Iic, mem_empty_iff_false, iff_false, not_le]
          exact Phi_pos x
        have h2 : Iic (0 : ℝ) ∩ Icc (0 : ℝ) 1 = {0} := by
          ext x; simp only [mem_inter_iff, mem_Iic, mem_Icc, mem_singleton_iff]
          constructor
          · rintro ⟨h, h', _⟩; linarith
          · rintro rfl; norm_num
        rw [h1, h2]; simp
      · -- 0 < t < 1: intermediate value theorem
        obtain ⟨a, ha⟩ : ∃ a, Phi a < t := by
          have := ((tendsto_cdf_atBot (gaussianReal 0 1)).eventually (gt_mem_nhds h0))
          obtain ⟨a, ha⟩ := this.exists
          exact ⟨a, by rw [Phi_eq_cdf]; exact ha⟩
        obtain ⟨b, hb⟩ : ∃ b, t < Phi b := by
          have := ((tendsto_cdf_atTop (gaussianReal 0 1)).eventually (lt_mem_nhds ht1))
          obtain ⟨b, hb⟩ := this.exists
          exact ⟨b, by rw [Phi_eq_cdf]; exact hb⟩
        have hab : a ≤ b := by
          by_contra hba
          push_neg at hba
          linarith [Phi_strictMono.monotone hba.le]
        obtain ⟨x0, -, hx0⟩ := intermediate_value_Icc hab continuous_Phi.continuousOn
          ⟨ha.le, hb.le⟩
        have h1 : Phi ⁻¹' Iic t = Iic x0 := by
          ext x
          simp only [mem_preimage, mem_Iic]
          rw [← hx0]
          exact Phi_strictMono.le_iff_le
        have h2 : Iic t ∩ Icc (0 : ℝ) 1 = Icc 0 t := by
          ext x; simp only [mem_inter_iff, mem_Iic, mem_Icc]
          constructor
          · rintro ⟨h, h', _⟩; exact ⟨h', h⟩
          · rintro ⟨h, h'⟩; exact ⟨h', h, by linarith⟩
        rw [h1, h2, Real.volume_Icc, ← hx0, sub_zero, Phi_eq_cdf, ofReal_cdf]
    · have h1 : Phi ⁻¹' Iic t = univ := by
        ext x; simp only [mem_preimage, mem_Iic, mem_univ, iff_true]
        linarith [Phi_le_one x]
      have h2 : Iic t ∩ Icc (0 : ℝ) 1 = Icc 0 1 := by
        ext x; simp only [mem_inter_iff, mem_Iic, mem_Icc]
        constructor
        · rintro ⟨_, h⟩; exact h
        · rintro h; exact ⟨by linarith [h.2], h⟩
      rw [h1, h2, Real.volume_Icc]; simp

/-- `1 - Φ(Z)` of a standard normal `Z` is uniform on `[0, 1]`. -/
theorem pvalue_uniform (Z : (Key → ℝ) → ℝ) (hZ : Measurable Z)
    (h : PE.map Z = gaussianReal 0 1) :
    PE.map (fun ω => 1 - Phi (Z ω)) = (volume : Measure ℝ).restrict (Icc (0 : ℝ) 1) := by
  have hneg : (gaussianReal 0 1).map (fun x : ℝ => -x) = gaussianReal 0 1 := by
    simpa using gaussianReal_map_neg (μ := (0 : ℝ)) (v := 1)
  have h1 : (fun ω => 1 - Phi (Z ω)) = Phi ∘ (fun ω => -Z ω) := by
    funext ω; simp only [Function.comp, Phi_neg]
  have hmn : Measurable (fun ω => -Z ω) := hZ.neg
  have h2 : PE.map (fun ω => -Z ω) = gaussianReal 0 1 := by
    have : (fun ω => -Z ω) = (fun x : ℝ => -x) ∘ Z := rfl
    rw [this, ← Measure.map_map measurable_neg hZ, h, hneg]
  rw [h1, ← Measure.map_map measurable_Phi hmn, h2, Phi_map_gaussian]

-- ---------------------------------------------------------------------------
-- Finite linear combinations of independent standard normal coordinates
-- ---------------------------------------------------------------------------

lemma pLaw_pvN01 : pLaw pvN01 = gaussianReal 0 1 := by
  have hwf : pvN01.wellFormed = true := by simp [pvN01, Dist.wellFormed]
  rw [pLaw_of_wellFormed hwf]
  have : ratVar 1 = 1 := by
    apply NNReal.eq
    show (((1 : ℚ) : ℝ) ^ 2) = ((1 : NNReal) : ℝ)
    simp
  simp [pvN01, Dist.law, this]

lemma law_sum {ι : Type*} [DecidableEq ι] (κ : ι → Key) (hκ : Function.Injective κ)
    (hN : ∀ j, pLaw (κ j).2 = gaussianReal 0 1) (a : ι → ℝ) (J : Finset ι) :
    ∃ v : NNReal, (v : ℝ) = ∑ j ∈ J, a j ^ 2 ∧
      PE.map (fun ω => ∑ j ∈ J, a j * ω (κ j)) = gaussianReal 0 v := by
  induction J using Finset.induction_on with
  | empty =>
    refine ⟨0, by simp, ?_⟩
    simp [Measure.map_const, gaussianReal_zero_var]
  | insert j J hj ih =>
    obtain ⟨v, hv, hmap⟩ := ih
    have hXm : Measurable (fun ω : Key → ℝ => a j * ω (κ j)) :=
      measurable_const.mul (measurable_pi_apply _)
    have hYm : Measurable (fun ω : Key → ℝ => ∑ i ∈ J, a i * ω (κ i)) :=
      Finset.measurable_sum _ (fun i _ => measurable_const.mul (measurable_pi_apply _))
    have hind : IndepFun (fun ω : Key → ℝ => a j * ω (κ j))
        (fun ω : Key → ℝ => ∑ i ∈ J, a i * ω (κ i)) PE := by
      refine indepFun_of_disjoint (S := {κ j}) (T := J.image κ) ?_ hXm hYm ?_ ?_
      · rw [Finset.disjoint_singleton_left, Finset.mem_image]
        rintro ⟨i, hi, hij⟩
        exact hj (hκ hij ▸ hi)
      · intro ω ω' hω
        simp only [hω (κ j) (Finset.mem_singleton_self _)]
      · intro ω ω' hω
        refine Finset.sum_congr rfl (fun i hi => ?_)
        rw [hω (κ i) (Finset.mem_image_of_mem _ hi)]
    have hX : PE.map (fun ω : Key → ℝ => a j * ω (κ j)) =
        gaussianReal (a j * 0) (NNReal.mk (a j ^ 2) (sq_nonneg _) * 1) := by
      have : (fun ω : Key → ℝ => a j * ω (κ j)) = (fun x : ℝ => a j * x) ∘ (fun ω => ω (κ j)) :=
        rfl
      rw [this, ← Measure.map_map
        (show Measurable (fun x : ℝ => a j * x) from measurable_const.mul measurable_id)
        (measurable_pi_apply (κ j)), map_eval_PE, hN, gaussianReal_map_const_mul]
    have hsum := gaussianReal_add_gaussianReal_of_indepFun hind
      ⟨hXm.aemeasurable, hX⟩ ⟨hYm.aemeasurable, hmap⟩
    refine ⟨NNReal.mk (a j ^ 2) (sq_nonneg _) * 1 + v, ?_, ?_⟩
    · rw [Finset.sum_insert hj]
      push_cast
      simp [hv]
    · have heq : (fun ω : Key → ℝ => ∑ i ∈ insert j J, a i * ω (κ i)) =
          (fun ω : Key → ℝ => a j * ω (κ j)) + (fun ω : Key → ℝ => ∑ i ∈ J, a i * ω (κ i)) := by
        funext ω; simp only [Finset.sum_insert hj, Pi.add_apply]
      rw [heq, hsum]
      simp

-- ---------------------------------------------------------------------------
-- Strings: the reserved draw IDs
-- ---------------------------------------------------------------------------

lemma digitChar_inj {a b : ℕ} (ha : a < 10) (hb : b < 10) (h : a.digitChar = b.digitChar) :
    a = b := by
  interval_cases a <;> interval_cases b <;> first | rfl | (exfalso; revert h; decide)

lemma toDigits_inj : ∀ n m : ℕ, Nat.toDigits 10 n = Nat.toDigits 10 m → n = m := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro m h
    rw [Nat.toDigits_eq_if (b := 10) (n := n) (by norm_num),
      Nat.toDigits_eq_if (b := 10) (n := m) (by norm_num)] at h
    by_cases hn : n < 10 <;> by_cases hm : m < 10
    · rw [if_pos hn, if_pos hm] at h
      exact digitChar_inj hn hm (List.singleton_inj.1 h)
    · rw [if_pos hn, if_neg hm] at h
      have := congrArg List.length h
      have hne : (Nat.toDigits 10 (m / 10)).length ≠ 0 := by
        simpa using (Nat.toDigits_ne_nil (n := m / 10) (b := 10))
      simp only [List.length_singleton, List.length_append] at this
      omega
    · rw [if_neg hn, if_pos hm] at h
      have := congrArg List.length h
      have hne : (Nat.toDigits 10 (n / 10)).length ≠ 0 := by
        simpa using (Nat.toDigits_ne_nil (n := n / 10) (b := 10))
      simp only [List.length_singleton, List.length_append] at this
      omega
    · rw [if_neg hn, if_neg hm] at h
      obtain ⟨h1, h2⟩ := List.append_inj' h rfl
      have hdiv := ih (n / 10) (by omega) (m / 10) h1
      have hmod : n % 10 = m % 10 :=
        digitChar_inj (Nat.mod_lt _ (by norm_num)) (Nat.mod_lt _ (by norm_num))
          (List.singleton_inj.1 h2)
      have := Nat.div_add_mod n 10
      have := Nat.div_add_mod m 10
      omega

lemma toString_nat_inj {n m : ℕ} (h : toString n = toString m) : n = m := by
  apply toDigits_inj
  have := congrArg String.toList h
  simpa [Nat.toString_eq_repr] using this

lemma pvEId_injective : Function.Injective pvEId := by
  intro i j h
  unfold pvEId at h
  have h1 := congrArg String.toList h
  rw [String.toList_append, String.toList_append, List.append_cancel_left_eq] at h1
  exact toString_nat_inj (String.toList_inj.1 h1)

lemma pvFId_ne_pvEId (b i : ℕ) : pvFId b ≠ pvEId i := by
  intro h
  unfold pvFId pvEId at h
  have := congrArg String.toList h
  simp [String.toList_append] at this

-- ---------------------------------------------------------------------------
-- Block structure
-- ---------------------------------------------------------------------------

lemma pvBlockAux_spec : ∀ (bs : List ℕ) (i idx start : ℕ), (∀ s ∈ bs, 1 ≤ s) → start ≤ i →
    i < start + bs.sum →
    (pvBlockAux bs i idx start).2.1 ≤ i ∧
      i < (pvBlockAux bs i idx start).2.1 + (pvBlockAux bs i idx start).2.2 ∧
      1 ≤ (pvBlockAux bs i idx start).2.2 ∧ (pvBlockAux bs i idx start).2.2 ∈ bs := by
  intro bs
  induction bs with
  | nil => intro i idx start _ h1 h2; simp at h2; omega
  | cons s rest ih =>
    intro i idx start hpos h1 h2
    unfold pvBlockAux
    split_ifs with hlt
    · exact ⟨h1, hlt, hpos s (by simp), by simp⟩
    · have := ih i (idx + 1) (start + s) (fun x hx => hpos x (by simp [hx])) (by omega)
        (by simp only [List.sum_cons] at h2; omega)
      refine ⟨this.1, this.2.1, this.2.2.1, ?_⟩
      exact List.mem_cons_of_mem _ this.2.2.2

-- ---------------------------------------------------------------------------
-- The generated scores are standard normal under a null mean
-- ---------------------------------------------------------------------------

lemma evalE_pvBlockSum (A B : ℚ) (js : List ℕ) (ω : Key → ℝ) :
    evalE (pvBlockSum A B js) ω =
      (js.map (fun j => (Real.sqrt (A : ℝ) - Real.sqrt (B : ℝ)) * ω (pvEId j, pvN01))).sum := by
  induction js with
  | nil => simp [pvBlockSum, evalE]
  | cons j js ih =>
    simp only [pvBlockSum, evalE, List.map_cons, List.sum_cons, ih]
    push_cast; ring

lemma sqrt_sq_rat {q : ℚ} (h : 0 ≤ q) : Real.sqrt (q : ℝ) ^ 2 = (q : ℝ) :=
  Real.sq_sqrt (by exact_mod_cast h)

theorem pvZ_law (m : ℕ) (mu : List ℚ) (bs : List ℕ) (rho : ℚ)
    (hv : pvValid m mu bs rho = true) (i : ℕ) (hi : i < m) (hmu : mu[i]? = some 0) :
    PE.map (evalE (pvZ mu bs rho i)) = gaussianReal 0 1 := by
  simp only [pvValid, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq,
    List.all_eq_true] at hv
  obtain ⟨⟨⟨⟨_, hbs⟩, hsum⟩, hrho1⟩, hpsd⟩ := hv
  have hpos : ∀ s ∈ bs, 1 ≤ s := fun s hs => by simpa using hbs s hs
  have hmu0 : mu.getD i 0 = 0 := by simp [List.getD_eq_getElem?_getD, hmu]
  have hspec := pvBlockAux_spec bs i 0 0 hpos (Nat.zero_le _) (by simpa [hsum] using hi)
  have hblk : pvBlock bs i = ((pvBlock bs i).1, (pvBlock bs i).2.1, (pvBlock bs i).2.2) := rfl
  unfold pvBlock at hspec hblk
  generalize hB : pvBlockAux bs i 0 0 = B at hspec hblk
  obtain ⟨idx, start, b⟩ := B
  simp only at hspec
  obtain ⟨hst, hib, hb1, hbmem⟩ := hspec
  have hN : ∀ j : ℕ, pLaw ((fun j => (pvEId j, pvN01)) j).2 = gaussianReal 0 1 :=
    fun _ => pLaw_pvN01
  unfold pvZ pvBlock
  rw [hB]
  simp only
  by_cases hρ : 0 ≤ rho
  · rw [if_pos hρ]
    -- one-factor form
    let κ : Bool → Key := fun t => if t then (pvFId idx, pvN01) else (pvEId i, pvN01)
    have hκ : Function.Injective κ := by
      intro s t hst
      cases s <;> cases t <;> simp [κ] at hst ⊢
      · exact pvFId_ne_pvEId _ _ hst.symm
      · exact pvFId_ne_pvEId _ _ hst
    let a : Bool → ℝ := fun t => if t then Real.sqrt (rho : ℝ) else Real.sqrt ((1 - rho : ℚ) : ℝ)
    obtain ⟨v, hvv, hmap⟩ := law_sum κ hκ (fun t => by cases t <;> simp [κ, pLaw_pvN01]) a Finset.univ
    have hv1 : v = 1 := by
      apply NNReal.eq
      rw [hvv, Fintype.sum_bool]
      simp only [a, if_true, Bool.false_eq_true, if_false]
      rw [sqrt_sq_rat hρ, sqrt_sq_rat (by linarith : (0 : ℚ) ≤ 1 - rho)]
      push_cast; ring
    rw [hv1] at hmap
    rw [← hmap]
    congr 1
    funext ω
    rw [Fintype.sum_bool]
    simp only [evalE, hmu0, a, κ, if_true, Bool.false_eq_true, if_false]
    simp
  · rw [if_neg hρ]
    push_neg at hρ
    have hA : (0 : ℚ) ≤ 1 + ((b : ℚ) - 1) * rho := by
      rcases hpsd with h | h
      · exact absurd h (not_le.2 hρ)
      · exact h.2 b hbmem
    have hB : (0 : ℚ) ≤ 1 - rho := by linarith
    have hb0 : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    have hs2 : Real.sqrt (((1 - rho : ℚ)) : ℝ) ^ 2 = 1 - (rho : ℝ) := by
      rw [sqrt_sq_rat hB]; push_cast; ring
    have ht2 : Real.sqrt (((1 + ((b : ℚ) - 1) * rho : ℚ)) : ℝ) ^ 2
        = 1 + ((b : ℝ) - 1) * (rho : ℝ) := by
      rw [sqrt_sq_rat hA]; push_cast; ring
    set s : ℝ := Real.sqrt (((1 - rho : ℚ)) : ℝ) with hs
    set t : ℝ := Real.sqrt (((1 + ((b : ℚ) - 1) * rho : ℚ)) : ℝ) with ht
    set c0 : ℝ := (t - s) / (b : ℝ) with hc0def
    have hc0 : c0 * (b : ℝ) = t - s := div_mul_cancel₀ _ hb0
    set J : Finset ℕ := (List.range' start b).toFinset with hJ
    have hiJ : i ∈ J := by
      simp only [hJ, List.mem_toFinset, List.mem_range'_1]; omega
    have hnd : (List.range' start b).Nodup := List.nodup_range'
    have hcardJ : J.card = b := by
      rw [hJ, List.toFinset_card_of_nodup hnd]; simp
    let a : ℕ → ℝ := fun j => c0 + if j = i then s else 0
    have hκ : Function.Injective (fun j : ℕ => ((pvEId j, pvN01) : Key)) := by
      intro j k h; exact pvEId_injective (congrArg Prod.fst h)
    obtain ⟨v, hvv, hmap⟩ := law_sum (fun j : ℕ => ((pvEId j, pvN01) : Key)) hκ hN a J
    have ha2 : ∀ j, a j ^ 2 = c0 ^ 2 + (if j = i then 2 * c0 * s + s ^ 2 else 0) := by
      intro j
      by_cases h : j = i <;> simp [a, h] <;> ring
    have hsumsq : ∑ j ∈ J, a j ^ 2 = (b : ℝ) * c0 ^ 2 + (2 * c0 * s + s ^ 2) := by
      simp only [ha2, Finset.sum_add_distrib, Finset.sum_const, hcardJ, nsmul_eq_mul,
        Finset.sum_ite_eq', hiJ, if_true]
    have hv1 : v = 1 := by
      apply NNReal.eq
      rw [hvv, hsumsq]
      apply mul_left_cancel₀ hb0
      have : (b : ℝ) * ((b : ℝ) * c0 ^ 2 + (2 * c0 * s + s ^ 2))
          = (c0 * b) ^ 2 + 2 * (c0 * b) * s + b * s ^ 2 := by ring
      rw [this, hc0]
      simp only [NNReal.coe_one]
      linear_combination ht2 + ((b : ℝ) - 1) * hs2
    rw [hv1] at hmap
    rw [← hmap]
    congr 1
    funext ω
    have hlist : (List.map (fun j => (t - s) * ω (pvEId j, pvN01)) (List.range' start b)).sum
        = ∑ j ∈ J, (t - s) * ω (pvEId j, pvN01) :=
      (List.sum_toFinset (fun j => (t - s) * ω (pvEId j, pvN01)) hnd).symm
    have hR : ∑ j ∈ J, a j * ω (pvEId j, pvN01)
        = c0 * ∑ j ∈ J, ω (pvEId j, pvN01) + s * ω (pvEId i, pvN01) := by
      simp only [a, add_mul, Finset.sum_add_distrib, ← Finset.mul_sum, ite_mul, zero_mul,
        Finset.sum_ite_eq', hiJ, if_true]
    have hL : ∑ j ∈ J, (t - s) * ω (pvEId j, pvN01) = (t - s) * ∑ j ∈ J, ω (pvEId j, pvN01) := by
      rw [Finset.mul_sum]
    simp only [evalE, hmu0, evalE_pvBlockSum, Rat.cast_zero, zero_add]
    rw [← hs, ← ht, hlist, hL, hR]
    push_cast
    rw [hc0def]
    ring

/-- Every null (`μ_i = 0`, `i < m`) p-value `p_i = 1 - Φ(z_i)` of a Gaussian p-value DGP is
    `U[0, 1]` under the expression-level product measure. Only `gaussianPValues` DGPs qualify. -/
def DgpNullsUniform (q : DGP) : Prop :=
  ∃ m mu bs rho, q = .gaussianPValues m mu bs rho ∧ ∀ i : ℕ, i < m → mu[i]? = some 0 →
    PE.map (evalE (pvP mu bs rho i)) = (volume : Measure ℝ).restrict (Icc (0 : ℝ) 1)

theorem nullsUniform_gaussianPValues (m : ℕ) (mu : List ℚ) (bs : List ℕ) (rho : ℚ)
    (hv : pvValid m mu bs rho = true) : DgpNullsUniform (.gaussianPValues m mu bs rho) := by
  refine ⟨m, mu, bs, rho, rfl, fun i hi hmu => ?_⟩
  have hz := pvZ_law m mu bs rho hv i hi hmu
  have hu := pvalue_uniform (evalE (pvZ mu bs rho i)) (measurable_evalE _) hz
  have e : evalE (pvP mu bs rho i) = fun ω => 1 - Phi (evalE (pvZ mu bs rho i) ω) := by
    funext ω
    simp only [pvP, evalE, Phi]
    push_cast
    ring
  rw [e]
  exact hu

end DGPType.Model
