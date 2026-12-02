import DGPType.Model.Basic

/-!
# Tabular bandit (`DGP.bandit`): overlap and IPW policy value

Concrete-model proofs for the `t1cat` slice.  The context coordinate `("bandit.ctx", categorical q)`
and the per-context action coordinates `("bandit.act<c>", categorical mu_c)` are independent
coordinates of `PE`; the IPW reward of one round is a function of the context and of the action
coordinate of the realised context.  We compute

`∫ ipw ∂PE = ∑_{c < C} q_c ∑_{a < K} mu_{c a} · (pi_{c a} / mu_{c a} · m_{c a})`

and read off the policy value when `mu_{c a} > 0` on the supported contexts.
-/

open MeasureTheory ProbabilityTheory

namespace DGPType.Model

/-- Unpacking `Bandit.wf`. -/
lemma bandit_wf_spec {n : ℕ} {q : List ℚ} {mu pi m : List (List ℚ)}
    (h : Bandit.wf n q mu pi m = true) :
    catWellFormed q = true ∧ mu.length = q.length ∧
      ∀ c < q.length, catWellFormed (mu.getD c []) = true ∧
        (mu.getD c []).length = Bandit.numActions mu := by
  simp only [Bandit.wf, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨_, hq⟩, hmu⟩, _⟩, _⟩, hmuall⟩, _⟩, _⟩ := h
  refine ⟨hq, hmu, fun c hc => ?_⟩
  have hmem : mu.getD c [] ∈ mu := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
    exact List.getElem_mem _
  have := hmuall _ hmem
  exact ⟨this.2, this.1⟩

lemma overlapGe_iff {q : List ℚ} {mu : List (List ℚ)} {eta : ℚ} :
    Bandit.overlapGe q mu eta = true ↔ ∀ c < q.length, 0 < q.getD c 0 →
      ∀ a < (mu.getD c []).length, eta ≤ Bandit.entry mu c a := by
  simp only [Bandit.overlapGe, List.all_eq_true, List.mem_range, Bool.or_eq_true,
    Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq]
  constructor
  · intro h c hc hq a ha
    rcases h c hc with h1 | h1
    · exact absurd hq h1
    · exact h1 a ha
  · intro h c hc
    by_cases hq : 0 < q.getD c 0
    · exact Or.inr fun a ha => h c hc hq a ha
    · exact Or.inl hq

lemma posOnSupport_iff {q : List ℚ} {mu : List (List ℚ)} :
    Bandit.posOnSupport q mu = true ↔ ∀ c < q.length, 0 < q.getD c 0 →
      ∀ a < (mu.getD c []).length, 0 < Bandit.entry mu c a := by
  simp only [Bandit.posOnSupport, List.all_eq_true, List.mem_range, Bool.or_eq_true,
    Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq]
  constructor
  · intro h c hc hq a ha
    rcases h c hc with h1 | h1
    · exact absurd hq h1
    · exact h1 a ha
  · intro h c hc
    by_cases hq : 0 < q.getD c 0
    · exact Or.inr fun a ha => h c hc hq a ha
    · exact Or.inl hq

lemma zeroProp_iff {q : List ℚ} {mu pi : List (List ℚ)} :
    Bandit.zeroProp q mu pi = true ↔ ∃ c < q.length, 0 < q.getD c 0 ∧
      ∃ a < (mu.getD c []).length, Bandit.entry mu c a = 0 ∧ 0 < Bandit.entry pi c a := by
  simp only [Bandit.zeroProp, List.any_eq_true, List.mem_range, Bool.and_eq_true,
    decide_eq_true_eq]

lemma banditOverlap_iff {q : List ℚ} {mu : List (List ℚ)} {eta : ℚ} :
    BanditOverlap q mu (eta : ℝ) ↔ 0 < eta ∧ ∀ c < q.length, 0 < q.getD c 0 →
      ∀ a < (mu.getD c []).length, eta ≤ Bandit.entry mu c a := by
  unfold BanditOverlap
  constructor
  · rintro ⟨h0, h⟩
    exact ⟨by exact_mod_cast h0, fun c hc hq a ha => by
      exact_mod_cast h c hc (by exact_mod_cast hq) a ha⟩
  · rintro ⟨h0, h⟩
    exact ⟨by exact_mod_cast h0, fun c hc hq a ha => by
      exact_mod_cast h c hc (by exact_mod_cast hq) a ha⟩

/-- The ctx coordinate and any action coordinate are different coordinates of `PE`. -/
lemma banditCtxKey_ne_actKey (q : List ℚ) (mu : List (List ℚ)) (c : ℕ) :
    banditCtxKey q ≠ banditActKey mu c := by
  intro h
  have h1 := congrArg Prod.fst h
  simp only [banditCtxKey, banditActKey, Bandit.actId] at h1
  have := congrArg (fun t : String => t.toList.drop 7 |>.take 1) h1
  simp [String.toList_append] at this

lemma pLaw_categorical {qs : List ℚ} (h : catWellFormed qs = true) :
    pLaw (.categorical qs) = catLaw qs := by
  rw [pLaw_of_wellFormed (d := .categorical qs) h]; rfl

lemma integral_PE_eval (k : Key) (φ : ℝ → ℝ) (hφ : Measurable φ) :
    ∫ ω, φ (ω k) ∂PE = ∫ x, φ x ∂(pLaw k.2) := by
  rw [← map_eval_PE k]
  exact (integral_map (measurable_pi_apply k).aemeasurable hφ.aestronglyMeasurable).symm

lemma integrable_PE_eval (k : Key) (φ : ℝ → ℝ) (hφ : Measurable φ)
    (h : Integrable φ (pLaw k.2)) : Integrable (fun ω => φ (ω k)) PE := by
  have := (integrable_map_measure (f := fun ω : Key → ℝ => ω k) (μ := PE) (g := φ)
    hφ.aestronglyMeasurable (measurable_pi_apply k).aemeasurable).1
  exact this (by rwa [map_eval_PE])

lemma ae_PE_eval (k : Key) {p : ℝ → Prop} (h : ∀ᵐ x ∂(pLaw k.2), p x) :
    ∀ᵐ ω ∂PE, p (ω k) :=
  ae_of_ae_map (measurable_pi_apply k).aemeasurable (by rwa [map_eval_PE])

lemma indep_ctx_act (q : List ℚ) (mu : List (List ℚ)) (c : ℕ) :
    IndepFun (fun ω : Key → ℝ => ω (banditCtxKey q)) (fun ω => ω (banditActKey mu c)) PE := by
  refine indepFun_of_disjoint (S := {banditCtxKey q}) (T := {banditActKey mu c})
    (Finset.disjoint_singleton.2 (banditCtxKey_ne_actKey q mu c))
    (measurable_pi_apply _) (measurable_pi_apply _) ?_ ?_
  · intro ω ω' h; exact h _ (Finset.mem_singleton_self _)
  · intro ω ω' h; exact h _ (Finset.mem_singleton_self _)

/-- The indicator of a floor value. -/
noncomputable def floorInd (c : ℕ) (x : ℝ) : ℝ := if ⌊x⌋₊ = c then 1 else 0

lemma measurable_floorInd (c : ℕ) : Measurable (floorInd c) :=
  (measurable_from_nat (f := fun a : ℕ => if a = c then (1 : ℝ) else 0)).comp Nat.measurable_floor

noncomputable def floorWeight (mu pi m : List (List ℚ)) (c : ℕ) (x : ℝ) : ℝ :=
  banditWeight mu pi m c ⌊x⌋₊

lemma measurable_floorWeight (mu pi m : List (List ℚ)) (c : ℕ) :
    Measurable (floorWeight mu pi m c) :=
  (measurable_from_nat (f := fun a : ℕ => banditWeight mu pi m c a)).comp Nat.measurable_floor

/-- Closed form of the IPW expectation. -/
theorem banditIpw_integral {n : ℕ} {q : List ℚ} {mu pi m : List (List ℚ)}
    (h : Bandit.wf n q mu pi m = true) :
    ∫ ω, banditIpw q mu pi m ω ∂PE =
      ∑ c ∈ Finset.range q.length, ((q.getD c 0 : ℚ) : ℝ) *
        ∑ a ∈ Finset.range (Bandit.numActions mu),
          ((Bandit.entry mu c a : ℚ) : ℝ) * banditWeight mu pi m c a := by
  obtain ⟨hq, _, hrow⟩ := bandit_wf_spec h
  obtain ⟨_, hqnn, _⟩ := catWellFormed_spec hq
  set F : ℕ → (Key → ℝ) → ℝ := fun c ω =>
    floorInd c (ω (banditCtxKey q)) * floorWeight mu pi m c (ω (banditActKey mu c)) with hF
  -- (A) almost sure decomposition
  have hctx_ae : ∀ᵐ ω ∂PE, ⌊ω (banditCtxKey q)⌋₊ < q.length := by
    refine ae_PE_eval (banditCtxKey q) (p := fun x => ⌊x⌋₊ < q.length) ?_
    show ∀ᵐ x ∂(pLaw (.categorical q)), ⌊x⌋₊ < q.length
    rw [pLaw_categorical hq]
    refine catLaw_ae {x | ⌊x⌋₊ < q.length} fun i hi _ => ?_
    simpa using hi
  have hdecomp : ∀ᵐ ω ∂PE, banditIpw q mu pi m ω = ∑ c ∈ Finset.range q.length, F c ω := by
    filter_upwards [hctx_ae] with ω hω
    rw [Finset.sum_eq_single ⌊ω (banditCtxKey q)⌋₊]
    · simp [hF, floorInd, floorWeight, banditIpw]
    · intro c _ hc
      simp [hF, floorInd, Ne.symm hc]
    · intro hn
      exact absurd (Finset.mem_range.2 hω) hn
  -- (B) coordinate laws
  have hK : ∀ c < q.length, pLaw (banditActKey mu c).2 = catLaw (mu.getD c []) := fun c hc =>
    pLaw_categorical (hrow c hc).1
  have hctxlaw : pLaw (banditCtxKey q).2 = catLaw q := pLaw_categorical hq
  have hInt : ∀ c ∈ Finset.range q.length, Integrable (F c) PE := by
    intro c hc
    have hc' := Finset.mem_range.1 hc
    have hind := (indep_ctx_act q mu c).comp (measurable_floorInd c) (measurable_floorWeight mu pi m c)
    refine hind.integrable_mul ?_ ?_
    · refine integrable_PE_eval _ _ (measurable_floorInd c) ?_
      rw [hctxlaw]; exact integrable_catLaw _ _
    · refine integrable_PE_eval _ _ (measurable_floorWeight mu pi m c) ?_
      rw [hK c hc']; exact integrable_catLaw _ _
  have hterm : ∀ c ∈ Finset.range q.length, ∫ ω, F c ω ∂PE =
      ((q.getD c 0 : ℚ) : ℝ) * ∑ a ∈ Finset.range (Bandit.numActions mu),
        ((Bandit.entry mu c a : ℚ) : ℝ) * banditWeight mu pi m c a := by
    intro c hc
    have hc' := Finset.mem_range.1 hc
    obtain ⟨hrwf, hrlen⟩ := hrow c hc'
    obtain ⟨_, hrnn, _⟩ := catWellFormed_spec hrwf
    have hind := (indep_ctx_act q mu c).comp (measurable_floorInd c) (measurable_floorWeight mu pi m c)
    have hm1 : AEStronglyMeasurable (floorInd c ∘ fun ω : Key → ℝ => ω (banditCtxKey q)) PE :=
      ((measurable_floorInd c).comp (measurable_pi_apply _)).aestronglyMeasurable
    have hm2 : AEStronglyMeasurable
        (floorWeight mu pi m c ∘ fun ω : Key → ℝ => ω (banditActKey mu c)) PE :=
      ((measurable_floorWeight mu pi m c).comp (measurable_pi_apply _)).aestronglyMeasurable
    have := hind.integral_fun_mul_eq_mul_integral hm1 hm2
    simp only [hF]
    refine this.trans ?_
    have e1 : ∫ ω, (floorInd c ∘ fun ω : Key → ℝ => ω (banditCtxKey q)) ω ∂PE
        = ((q.getD c 0 : ℚ) : ℝ) := by
      show ∫ ω, floorInd c (ω (banditCtxKey q)) ∂PE = _
      rw [integral_PE_eval _ _ (measurable_floorInd c), hctxlaw, integral_catLaw hqnn,
        Finset.sum_eq_single c]
      · simp [floorInd]
      · intro i _ hi; simp [floorInd, hi]
      · intro hn; exact absurd (Finset.mem_range.2 hc') hn
    have e2 : ∫ ω, (floorWeight mu pi m c ∘ fun ω : Key → ℝ => ω (banditActKey mu c)) ω ∂PE
        = ∑ a ∈ Finset.range (Bandit.numActions mu),
          ((Bandit.entry mu c a : ℚ) : ℝ) * banditWeight mu pi m c a := by
      show ∫ ω, floorWeight mu pi m c (ω (banditActKey mu c)) ∂PE = _
      rw [integral_PE_eval _ _ (measurable_floorWeight mu pi m c), hK c hc',
        integral_catLaw hrnn, hrlen]
      refine Finset.sum_congr rfl fun a _ => ?_
      simp [floorWeight, Bandit.entry]
    rw [e1, e2]
  rw [integral_congr_ae hdecomp, integral_finsetSum _ hInt]
  exact Finset.sum_congr rfl hterm

/-- With positive propensities on the supported contexts, the closed form is the exact value. -/
theorem banditIpw_integral_value {n : ℕ} {q : List ℚ} {mu pi m : List (List ℚ)}
    (h : Bandit.wf n q mu pi m = true) (hp : Bandit.posOnSupport q mu = true) :
    ∫ ω, banditIpw q mu pi m ω ∂PE = ((Bandit.value q mu pi m : ℚ) : ℝ) := by
  rw [banditIpw_integral h]
  obtain ⟨hq, _, hrow⟩ := bandit_wf_spec h
  obtain ⟨_, hqnn, _⟩ := catWellFormed_spec hq
  have hpos := posOnSupport_iff.1 hp
  rw [Bandit.value, ratSumTo_cast]
  refine Finset.sum_congr rfl fun c hc => ?_
  have hc' := Finset.mem_range.1 hc
  rw [Rat.cast_mul, ratSumTo_cast]
  by_cases hq0 : 0 < q.getD c 0
  · congr 1
    refine Finset.sum_congr rfl fun a ha => ?_
    have ha' := Finset.mem_range.1 ha
    have hmu : 0 < Bandit.entry mu c a := hpos c hc' hq0 a (by rw [(hrow c hc').2]; exact ha')
    have hmu' : ((Bandit.entry mu c a : ℚ) : ℝ) ≠ 0 := by exact_mod_cast hmu.ne'
    simp only [banditWeight, Rat.cast_mul]
    field_simp
  · have : q.getD c 0 = 0 := le_antisymm (not_lt.1 hq0) (hqnn c hc')
    rw [this]; simp

lemma exists_banditOverlap {n : ℕ} {q : List ℚ} {mu pi m : List (List ℚ)}
    (h : Bandit.wf n q mu pi m = true) (hp : Bandit.posOnSupport q mu = true) :
    ∃ η : ℝ, BanditOverlap q mu η := by
  obtain ⟨_, _, hrow⟩ := bandit_wf_spec h
  have hpos := posOnSupport_iff.1 hp
  let S : Finset (ℕ × ℕ) := ((Finset.range q.length) ×ˢ
    (Finset.range (Bandit.numActions mu))).filter (fun p => 0 < q.getD p.1 0)
  let f : ℕ × ℕ → ℚ := fun p => Bandit.entry mu p.1 p.2
  have hSpos : ∀ p ∈ S, 0 < f p := by
    intro p hp'
    simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp'
    exact hpos p.1 hp'.1.1 hp'.2 p.2 (by rw [(hrow p.1 hp'.1.1).2]; exact hp'.1.2)
  obtain ⟨η, hη0, hη⟩ : ∃ η : ℚ, 0 < η ∧ ∀ p ∈ S, η ≤ f p := by
    rcases S.eq_empty_or_nonempty with hS | hS
    · exact ⟨1, one_pos, by simp [hS]⟩
    · obtain ⟨p0, hp0, hmin⟩ := Finset.exists_min_image S f hS
      exact ⟨f p0, hSpos p0 hp0, hmin⟩
  refine ⟨(η : ℝ), banditOverlap_iff.2 ⟨hη0, fun c hc hq a ha => ?_⟩⟩
  refine hη (c, a) ?_
  simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  exact ⟨⟨hc, by rw [← (hrow c hc).2]; exact ha⟩, hq⟩

/-- A named policy-value target of a bandit forces overlap and the IPW expectation. -/
lemma target_bandit_imp {n : ℕ} {q : List ℚ} {mu pi m : List (List ℚ)} {v : ℚ}
    (hT : DgpNamedTarget (.bandit n q mu pi m) "policy_value" v) :
    (∃ η : ℝ, BanditOverlap q mu η) ∧ ∫ ω, banditIpw q mu pi m ω ∂PE = (v : ℝ) := by
  rcases hT with (⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, _, _, _, hq, _⟩ | ⟨h, _⟩ |
    ⟨_, n', q', mu', pi', m', hq, hov, hint⟩)
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · cases hq
  · exact absurd h (by decide)
  · injection hq with h1 h2 h3 h4 h5
    subst h2 h3 h4 h5
    exact ⟨hov, hint⟩

theorem overlap_bandit_model (n : ℕ) (q : List ℚ) (mu pi m : List (List ℚ)) (eta : ℚ)
    (_ : Bandit.wf n q mu pi m = true) (h0 : 0 < eta) (hg : Bandit.overlapGe q mu eta = true) :
    DgpOverlap (.bandit n q mu pi m) eta :=
  banditOverlap_iff.2 ⟨h0, overlapGe_iff.1 hg⟩

theorem not_overlap_bandit_model (n : ℕ) (q : List ℚ) (mu pi m : List (List ℚ)) (eta : ℚ)
    (_ : Bandit.wf n q mu pi m = true)
    (hn : ¬ (0 < eta ∧ Bandit.overlapGe q mu eta = true)) :
    ¬ DgpOverlap (.bandit n q mu pi m) eta := fun hov =>
  hn ⟨(banditOverlap_iff.1 hov).1, overlapGe_iff.2 (banditOverlap_iff.1 hov).2⟩

theorem policyValue_bandit_model (n : ℕ) (q : List ℚ) (mu pi m : List (List ℚ)) (v : ℚ)
    (h : Bandit.wf n q mu pi m = true) (hp : Bandit.posOnSupport q mu = true)
    (hv : v = Bandit.value q mu pi m) :
    DgpNamedTarget (.bandit n q mu pi m) "policy_value" v :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
    ⟨rfl, n, q, mu, pi, m, rfl, exists_banditOverlap h hp,
      by rw [banditIpw_integral_value h hp, hv]⟩)))))

theorem not_policyValue_bandit_zeroProp_model (n : ℕ) (q : List ℚ) (mu pi m : List (List ℚ))
    (v : ℚ) (_ : Bandit.wf n q mu pi m = true) (hz : Bandit.zeroProp q mu pi = true) :
    ¬ DgpNamedTarget (.bandit n q mu pi m) "policy_value" v := by
  intro hT
  obtain ⟨⟨η, h0, hov⟩, _⟩ := target_bandit_imp hT
  obtain ⟨c, hc, hq, a, ha, hmu0, _⟩ := zeroProp_iff.1 hz
  have := hov c hc (by exact_mod_cast hq) a ha
  rw [hmu0] at this
  simp at this
  linarith

theorem not_policyValue_bandit_value_model (n : ℕ) (q : List ℚ) (mu pi m : List (List ℚ))
    (v : ℚ) (h : Bandit.wf n q mu pi m = true) (hp : Bandit.posOnSupport q mu = true)
    (hne : v ≠ Bandit.value q mu pi m) :
    ¬ DgpNamedTarget (.bandit n q mu pi m) "policy_value" v := by
  intro hT
  obtain ⟨_, hint⟩ := target_bandit_imp hT
  rw [banditIpw_integral_value h hp] at hint
  exact hne (by exact_mod_cast hint.symm)


end DGPType.Model
