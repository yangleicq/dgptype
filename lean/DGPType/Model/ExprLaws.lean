import DGPType.Model.Basic

/-!
# DGPType.Model.ExprLaws

Every expression-level law of `ProbSemantics` holds for the concrete denotation `evalE`
under `PE` (`DGPType.Model.Basic`).
-/

open MeasureTheory ProbabilityTheory

namespace DGPType.Model

-- ---------------------------------------------------------------------------
-- Pointwise helper lemmas on intervals
-- ---------------------------------------------------------------------------

private lemma add_mem {i1 i2 : Interval} {x y : ℝ} (h1 : i1.Contains x) (h2 : i2.Contains y) :
    (Interval.add i1 i2).Contains (x + y) := by
  obtain ⟨l1, u1⟩ := i1
  obtain ⟨l2, u2⟩ := i2
  rcases l1 with _ | a | _ <;> rcases u1 with _ | b | _ <;> rcases l2 with _ | c | _ <;>
    rcases u2 with _ | d | _ <;>
    simp only [Interval.add, Interval.Contains, ExtRat.addLo, ExtRat.addHi, ExtRat.LeR,
      ExtRat.GeR, and_true, true_and, and_false, false_and] at h1 h2 ⊢ <;>
    (try obtain ⟨h1a, h1b⟩ := h1) <;> (try obtain ⟨h2a, h2b⟩ := h2) <;>
    (try apply And.intro) <;> push_cast <;> linarith

private lemma scale_mem {c : ℚ} {i : Interval} {x : ℝ} (h : i.Contains x) :
    (Interval.scale c i).Contains ((c : ℝ) * x) := by
  obtain ⟨l, u⟩ := i
  rcases lt_trichotomy c 0 with hc | hc | hc
  · have hc' : (c : ℝ) < 0 := by exact_mod_cast hc
    have hc0 : ¬ c = 0 := hc.ne
    have hc1 : ¬ c > 0 := not_lt.2 hc.le
    rcases l with _ | a | _ <;> rcases u with _ | b | _ <;>
      simp only [Interval.scale, Interval.Contains, ExtRat.LeR, ExtRat.GeR,
        Interval.allReals, hc0, hc1, beq_iff_eq, ite_false, and_true, true_and, and_false,
        false_and] at h ⊢ <;>
      (try obtain ⟨h1a, h1b⟩ := h) <;> (try apply And.intro) <;> push_cast <;> nlinarith
  · subst hc; simp [Interval.scale, Interval.Contains, ExtRat.LeR, ExtRat.GeR]
  · have hc' : (0 : ℝ) < c := by exact_mod_cast hc
    have hc0 : ¬ c = 0 := hc.ne'
    rcases l with _ | a | _ <;> rcases u with _ | b | _ <;>
      simp only [Interval.scale, Interval.Contains, ExtRat.LeR, ExtRat.GeR,
        Interval.allReals, hc0, beq_iff_eq, ite_false, and_true, true_and, and_false,
        false_and, gt_iff_lt, hc, ite_true] at h ⊢ <;>
      (try obtain ⟨h1a, h1b⟩ := h) <;> (try apply And.intro) <;> push_cast <;> nlinarith

private lemma ratMin4_le (a b c d : ℚ) :
    ratMin4 a b c d ≤ a ∧ ratMin4 a b c d ≤ b ∧ ratMin4 a b c d ≤ c ∧ ratMin4 a b c d ≤ d := by
  simp only [ratMin4]
  split_ifs <;> refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

private lemma le_ratMax4 (a b c d : ℚ) :
    a ≤ ratMax4 a b c d ∧ b ≤ ratMax4 a b c d ∧ c ≤ ratMax4 a b c d ∧ d ≤ ratMax4 a b c d := by
  simp only [ratMax4]
  split_ifs <;> refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

private lemma mul_lb {a y c d L : ℝ} (hc : c ≤ y) (hd : y ≤ d) (h1 : L ≤ a * c)
    (h2 : L ≤ a * d) : L ≤ a * y := by
  rcases le_total 0 a with ha | ha <;> nlinarith

private lemma mul_ub {a y c d U : ℝ} (hc : c ≤ y) (hd : y ≤ d) (h1 : a * c ≤ U)
    (h2 : a * d ≤ U) : a * y ≤ U := by
  rcases le_total 0 a with ha | ha <;> nlinarith

private lemma bil_lb {a b c d x y L : ℝ} (hax : a ≤ x) (hxb : x ≤ b) (hcy : c ≤ y)
    (hyd : y ≤ d) (h1 : L ≤ a * c) (h2 : L ≤ a * d) (h3 : L ≤ b * c) (h4 : L ≤ b * d) :
    L ≤ x * y := by
  have hay := mul_lb hcy hyd h1 h2
  have hby := mul_lb hcy hyd h3 h4
  have := mul_lb (a := y) (y := x) (L := L) hax hxb (by linarith [mul_comm a y])
    (by linarith [mul_comm b y])
  linarith [mul_comm x y]

private lemma bil_ub {a b c d x y U : ℝ} (hax : a ≤ x) (hxb : x ≤ b) (hcy : c ≤ y)
    (hyd : y ≤ d) (h1 : a * c ≤ U) (h2 : a * d ≤ U) (h3 : b * c ≤ U) (h4 : b * d ≤ U) :
    x * y ≤ U := by
  have hay := mul_ub hcy hyd h1 h2
  have hby := mul_ub hcy hyd h3 h4
  have := mul_ub (a := y) (y := x) (U := U) hax hxb (by linarith [mul_comm a y])
    (by linarith [mul_comm b y])
  linarith [mul_comm x y]

private lemma mul_mem {i1 i2 : Interval} {x y : ℝ} (h1 : i1.Contains x) (h2 : i2.Contains y) :
    (Interval.mul i1 i2).Contains (x * y) := by
  obtain ⟨l1, u1⟩ := i1
  obtain ⟨l2, u2⟩ := i2
  rcases l1 with _ | a | _ <;> rcases u1 with _ | b | _ <;> rcases l2 with _ | c | _ <;>
    rcases u2 with _ | d | _ <;>
    try (simp_all [Interval.mul, Interval.allReals, Interval.Contains, ExtRat.LeR, ExtRat.GeR]; done)
  all_goals
    simp only [Interval.Contains, ExtRat.LeR, ExtRat.GeR, Interval.mul] at h1 h2 ⊢
    obtain ⟨hax, hxb⟩ := h1
    obtain ⟨hcy, hyd⟩ := h2
    obtain ⟨m1, m2, m3, m4⟩ := ratMin4_le (a * c) (a * d) (b * c) (b * d)
    obtain ⟨M1, M2, M3, M4⟩ := le_ratMax4 (a * c) (a * d) (b * c) (b * d)
    have m1' : ((ratMin4 (a * c) (a * d) (b * c) (b * d) : ℚ) : ℝ) ≤ (a : ℝ) * c := by
      exact_mod_cast m1
    have m2' : ((ratMin4 (a * c) (a * d) (b * c) (b * d) : ℚ) : ℝ) ≤ (a : ℝ) * d := by
      exact_mod_cast m2
    have m3' : ((ratMin4 (a * c) (a * d) (b * c) (b * d) : ℚ) : ℝ) ≤ (b : ℝ) * c := by
      exact_mod_cast m3
    have m4' : ((ratMin4 (a * c) (a * d) (b * c) (b * d) : ℚ) : ℝ) ≤ (b : ℝ) * d := by
      exact_mod_cast m4
    have M1' : (a : ℝ) * c ≤ ((ratMax4 (a * c) (a * d) (b * c) (b * d) : ℚ) : ℝ) := by
      exact_mod_cast M1
    have M2' : (a : ℝ) * d ≤ ((ratMax4 (a * c) (a * d) (b * c) (b * d) : ℚ) : ℝ) := by
      exact_mod_cast M2
    have M3' : (b : ℝ) * c ≤ ((ratMax4 (a * c) (a * d) (b * c) (b * d) : ℚ) : ℝ) := by
      exact_mod_cast M3
    have M4' : (b : ℝ) * d ≤ ((ratMax4 (a * c) (a * d) (b * c) (b * d) : ℚ) : ℝ) := by
      exact_mod_cast M4
    exact ⟨bil_lb hax hxb hcy hyd m1' m2' m3' m4', bil_ub hax hxb hcy hyd M1' M2' M3' M4'⟩

private lemma nat_le_ceil_mul (n d : ℕ) (hd : 0 < d) : n ≤ (n + d - 1) / d * d := by
  have h1 := Nat.div_add_mod (n + d - 1) d
  have h2 := Nat.mod_lt (n + d - 1) hd
  rw [mul_comm ((n + d - 1) / d) d]
  generalize d * ((n + d - 1) / d) = m at h1 ⊢
  omega

private lemma abs_le_ceilAbs (r : ℚ) : |(r : ℝ)| ≤ (ceilAbs r : ℝ) := by
  have key : |r| ≤ (ceilAbs r : ℚ) := by
    have habs : (if r < 0 then -r else r) = |r| := by
      split_ifs with h
      · rw [abs_of_neg h]
      · rw [abs_of_nonneg (not_lt.1 h)]
    simp only [ceilAbs, habs]
    have hd : 0 < |r|.den := Rat.den_pos _
    have hnum : ((|r|.num.natAbs : ℕ) : ℚ) = |r|.num := by
      have : 0 ≤ |r|.num := Rat.num_nonneg.2 (abs_nonneg r)
      calc ((|r|.num.natAbs : ℕ) : ℚ) = (((|r|.num.natAbs : ℕ) : ℤ) : ℚ) :=
            (Int.cast_natCast _).symm
        _ = _ := by rw [Int.natAbs_of_nonneg this]
    have hmul : |r| * (|r|.den : ℚ) = |r|.num := Rat.mul_den_eq_num _
    have hnat : |r|.num.natAbs ≤ (|r|.num.natAbs + |r|.den - 1) / |r|.den * |r|.den :=
      nat_le_ceil_mul _ _ hd
    have hnat' : (|r|.num.natAbs : ℚ) ≤
        (((|r|.num.natAbs + |r|.den - 1) / |r|.den : ℕ) : ℚ) * (|r|.den : ℚ) := by
      exact_mod_cast hnat
    have hdpos : (0 : ℚ) < |r|.den := by exact_mod_cast hd
    rw [hnum, ← hmul] at hnat'
    exact le_of_mul_le_mul_right hnat' hdpos
  exact_mod_cast key

private lemma exp_le_three_pow {t : ℝ} {n : ℕ} (h : t ≤ n) : Real.exp t ≤ 3 ^ n := by
  calc Real.exp t ≤ Real.exp n := Real.exp_le_exp.2 h
    _ = Real.exp 1 ^ n := by simpa using Real.exp_nat_mul 1 n
    _ ≤ 3 ^ n := by
      apply pow_le_pow_left₀ (Real.exp_pos 1).le
      have := Real.exp_one_lt_d9
      norm_num at this ⊢
      linarith

private lemma sigmoidLo_le (a : ℚ) : ((sigmoidLo a : ℚ) : ℝ) ≤ Real.sigmoid a := by
  simp only [sigmoidLo]
  split_ifs with h
  · have h0 : (0 : ℝ) ≤ a := by exact_mod_cast h
    calc ((1 / 2 : ℚ) : ℝ) = Real.sigmoid 0 := by rw [Real.sigmoid_zero]; norm_num
      _ ≤ _ := Real.sigmoid_le h0
  · have hne : -(a : ℝ) ≤ ceilAbs a := (neg_le_abs _).trans (abs_le_ceilAbs a)
    have := exp_le_three_pow hne
    rw [Real.sigmoid_def]
    push_cast
    rw [one_div]
    exact inv_anti₀ (by positivity) (by linarith)

private lemma sigmoid_le_sigmoidHi (b : ℚ) : Real.sigmoid b ≤ ((sigmoidHi b : ℚ) : ℝ) := by
  simp only [sigmoidHi]
  split_ifs with h
  · have h0 : (b : ℝ) ≤ 0 := by exact_mod_cast h
    calc Real.sigmoid b ≤ Real.sigmoid 0 := Real.sigmoid_le h0
      _ = ((1 / 2 : ℚ) : ℝ) := by rw [Real.sigmoid_zero]; norm_num
  · have hne : (b : ℝ) ≤ ceilAbs b := (le_abs_self _).trans (abs_le_ceilAbs b)
    have hexp := exp_le_three_pow hne
    have h1 : 1 ≤ (3 : ℝ) ^ ceilAbs b * Real.exp (-(b : ℝ)) := by
      have := mul_le_mul_of_nonneg_right hexp (Real.exp_pos (-(b : ℝ))).le
      rwa [← Real.exp_add, add_neg_cancel, Real.exp_zero] at this
    rw [Real.sigmoid_def]
    push_cast
    rw [inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith

private lemma exp_le_expHi {x : ℝ} {b : ℚ} (h : x ≤ b) : Real.exp x ≤ ((expHi b : ℚ) : ℝ) := by
  simp only [expHi]
  split_ifs with hb
  · have : (b : ℝ) ≤ 0 := by exact_mod_cast hb
    simpa using (Real.exp_le_one_iff.2 (h.trans this))
  · have hne : x ≤ ceilAbs b := h.trans ((le_abs_self _).trans (abs_le_ceilAbs b))
    have := exp_le_three_pow hne
    push_cast
    exact this

private lemma logistic_mem {i : Interval} {x : ℝ} (h : i.Contains x) :
    (Interval.logistic i).Contains (Real.sigmoid x) := by
  obtain ⟨l, u⟩ := i
  have h01 : (⟨.fin 0, .fin 1⟩ : Interval).Contains (Real.sigmoid x) := by
    refine ⟨?_, ?_⟩
    · simp only [ExtRat.LeR]; simpa using (Real.sigmoid_pos x).le
    · simp only [ExtRat.GeR]; simpa using (Real.sigmoid_lt_one x).le
  rcases l with _ | a | _ <;> rcases u with _ | b | _ <;>
    try (simp only [Interval.logistic]; exact h01)
  simp only [Interval.logistic]
  obtain ⟨ha, hb⟩ := h
  simp only [ExtRat.LeR, ExtRat.GeR] at ha hb
  split_ifs with hab
  · exact ⟨(sigmoidLo_le a).trans (Real.sigmoid_le ha),
      (Real.sigmoid_le hb).trans (sigmoid_le_sigmoidHi b)⟩
  · exact h01

private lemma clampCast (x a b : ℚ) (hab : a ≤ b) :
    (((if x < a then a else if x > b then b else x : ℚ)) : ℝ) =
      max (a : ℝ) (min (b : ℝ) (x : ℝ)) := by
  have hab' : (a : ℝ) ≤ b := by exact_mod_cast hab
  split_ifs with h1 h2
  · have h1' : (x : ℝ) < a := by exact_mod_cast h1
    rw [max_eq_left ((min_le_right _ _).trans h1'.le)]
  · have h2' : (b : ℝ) < x := by exact_mod_cast h2
    rw [min_eq_left h2'.le, max_eq_right hab']
  · have h1' : (a : ℝ) ≤ x := by exact_mod_cast not_lt.1 h1
    have h2' : (x : ℝ) ≤ b := by exact_mod_cast not_lt.1 h2
    rw [min_eq_right h2', max_eq_right h1']

private lemma clip_mem {i : Interval} {a b : ℚ} (hab : a ≤ b) {x : ℝ} (h : i.Contains x) :
    (Interval.clip i a b).Contains (max (a : ℝ) (min (b : ℝ) x)) := by
  have hab' : (a : ℝ) ≤ b := by exact_mod_cast hab
  obtain ⟨l, u⟩ := i
  obtain ⟨hl, hu⟩ := h
  simp only [Interval.clip, hab, ↓reduceIte]
  constructor
  · rcases l with _ | r | _
    · simp only [ExtRat.LeR]; exact le_max_left _ _
    · simp only [ExtRat.LeR] at hl ⊢
      rw [clampCast r a b hab]
      exact max_le_max le_rfl (min_le_min le_rfl hl)
    · exact absurd hl (by simp [ExtRat.LeR])
  · rcases u with _ | r | _
    · exact absurd hu (by simp [ExtRat.GeR])
    · simp only [ExtRat.GeR] at hu ⊢
      rw [clampCast r a b hab]
      exact max_le_max le_rfl (min_le_min le_rfl hu)
    · simp only [ExtRat.GeR]; exact max_le hab' (min_le_left _ _)

private lemma sqrtScale_mem {c : ℚ} {i : Interval} {y : ℝ} (h : i.Contains y) :
    (Interval.mul ⟨.fin 0, .fin (if c ≤ 1 then 1 else c)⟩ i).Contains (Real.sqrt (c : ℝ) * y) := by
  apply mul_mem _ h
  refine ⟨by simpa [ExtRat.LeR] using Real.sqrt_nonneg _, ?_⟩
  simp only [ExtRat.GeR]
  split_ifs with hc
  · have : (c : ℝ) ≤ 1 := by exact_mod_cast hc
    simpa using Real.sqrt_le_one.2 this
  · have : (1 : ℝ) < c := by exact_mod_cast not_le.1 hc
    rw [Real.sqrt_le_left (by linarith)]
    nlinarith

private lemma ae_draw_iff (k : Key) {P : ℝ → Prop} (hP : MeasurableSet {x | P x}) :
    (∀ᵐ ω ∂PE, P (ω k)) ↔ ∀ᵐ x ∂pLaw k.2, P x := by
  rw [← map_eval_PE k]
  exact (ae_map_iff (measurable_pi_apply k).aemeasurable hP).symm

private lemma memLp_draw_iff (k : Key) (p : ENNReal) :
    MemLp (fun ω : Key → ℝ => ω k) p PE ↔ MemLp id p (pLaw k.2) := by
  rw [← map_eval_PE k]
  exact (memLp_map_measure_iff aestronglyMeasurable_id
    (measurable_pi_apply k).aemeasurable).symm

private lemma measurableSet_contains (i : Interval) : MeasurableSet {x : ℝ | i.Contains x} := by
  obtain ⟨l, u⟩ := i
  have h1 : MeasurableSet {x : ℝ | l.LeR x} := by
    rcases l with _ | r | _
    · simp [ExtRat.LeR]
    · exact measurableSet_le measurable_const measurable_id
    · simp [ExtRat.LeR]
  have h2 : MeasurableSet {x : ℝ | u.GeR x} := by
    rcases u with _ | r | _
    · simp [ExtRat.GeR]
    · exact measurableSet_le measurable_id measurable_const
    · simp [ExtRat.GeR]
  exact h1.inter h2

private lemma exists_ae_bound {f : (Key → ℝ) → ℝ} (h : MemLp f ⊤ PE) :
    ∃ C : ℝ, ∀ᵐ ω ∂PE, |f ω| ≤ C := by
  have hM : eLpNormEssSup f PE ≠ ⊤ := by
    have := h.eLpNorm_ne_top
    rwa [eLpNorm_exponent_top h.aestronglyMeasurable] at this
  refine ⟨(eLpNormEssSup f PE).toReal, ?_⟩
  filter_upwards [ae_le_eLpNormEssSup (μ := PE) (f := f)] with x hx
  rwa [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_le_iff_le_toReal hM] at hx

private lemma memLp_top_of_ae_abs {f : (Key → ℝ) → ℝ} (hf : Measurable f) (C : ℝ)
    (h : ∀ᵐ ω ∂PE, |f ω| ≤ C) : MemLp f ⊤ PE :=
  memLp_top_of_bound hf.aestronglyMeasurable C (by simpa using h)

private lemma memLp_top_of_forall_abs {f : (Key → ℝ) → ℝ} (hf : Measurable f) (C : ℝ)
    (h : ∀ ω, |f ω| ≤ C) : MemLp f ⊤ PE :=
  memLp_top_of_ae_abs hf C (ae_of_all _ h)


-- ---------------------------------------------------------------------------
-- Coherence with the primitive laws
-- ---------------------------------------------------------------------------

theorem draw_support (id : String) (d : Dist) (i : Interval) (hd : d.wellFormed = true) :
    ExprSupport (.draw id d) i ↔ LawSupport d.law i := by
  have e : pLaw (id, d).2 = d.law := pLaw_of_wellFormed hd
  have := ae_draw_iff (id, d) (measurableSet_contains i)
  rw [e] at this
  exact this

theorem draw_logistic_support (id : String) (d : Dist) (i : Interval) (hd : d.wellFormed = true)
    (h : ExprSupport (.logistic (.draw id d)) i) : ∀ᵐ x ∂d.law, i.Contains (Real.sigmoid x) := by
  have e : pLaw (id, d).2 = d.law := pLaw_of_wellFormed hd
  have hP : MeasurableSet {x : ℝ | i.Contains (Real.sigmoid x)} :=
    (measurableSet_contains i).preimage (Continuous.measurable continuous_sigmoid)
  have := (ae_draw_iff (id, d) hP).1 h
  rwa [e] at this

theorem draw_bounded (id : String) (d : Dist) (hd : d.wellFormed = true) :
    ExprBounded (.draw id d) ↔ LawBounded d.law := by
  have e : pLaw (id, d).2 = d.law := pLaw_of_wellFormed hd
  have := memLp_draw_iff (id, d) ⊤
  rw [e] at this
  exact this

theorem draw_inLp (id : String) (d : Dist) (p : ℚ) (hd : d.wellFormed = true) :
    ExprInLp (.draw id d) p ↔ LawInLp d.law p := by
  have e : pLaw (id, d).2 = d.law := pLaw_of_wellFormed hd
  have := memLp_draw_iff (id, d) (ENNReal.ofReal (p : ℝ))
  rw [e] at this
  exact this

theorem draw_hasMean (id : String) (d : Dist) (m : ℚ) (hd : d.wellFormed = true)
    (h : LawHasMean d.law m) : ExprHasMean (.draw id d) m := by
  have e : pLaw (id, d).2 = d.law := pLaw_of_wellFormed hd
  have hm : AEMeasurable (fun ω : Key → ℝ => ω (id, d)) PE :=
    (measurable_pi_apply (id, d)).aemeasurable
  have hmap : PE.map (fun ω : Key → ℝ => ω (id, d)) = d.law := by
    rw [map_eval_PE]; exact e
  obtain ⟨hi, hint⟩ := h
  refine ⟨?_, ?_⟩
  · rw [← hmap] at hi
    exact (integrable_map_measure aestronglyMeasurable_id hm).1 hi
  · have := integral_map (μ := PE) hm (f := fun x : ℝ => x) aestronglyMeasurable_id
    rw [hmap] at this
    show ∫ ω : Key → ℝ, ω (id, d) ∂PE = m
    rw [← this]
    exact hint

theorem draw_nonDegenerate (id : String) (d : Dist) (hd : d.wellFormed = true)
    (h : LawNonDegenerate d.law) : ExprNonDegenerate (.draw id d) := by
  have e : pLaw (id, d).2 = d.law := pLaw_of_wellFormed hd
  intro c hc
  apply h c
  have := (ae_draw_iff (id, d) (P := fun x => x = c) (measurableSet_eq)).1 hc
  rwa [e] at this

-- ---------------------------------------------------------------------------
-- Support
-- ---------------------------------------------------------------------------

theorem support_const (c : ℚ) : ExprSupport (.const c) ⟨.fin c, .fin c⟩ := by
  refine ae_of_all _ fun ω => ?_
  exact ⟨le_rfl, le_rfl⟩

theorem support_add (e1 e2 : Expr) (i1 i2 : Interval) (h1 : ExprSupport e1 i1)
    (h2 : ExprSupport e2 i2) : ExprSupport (.add e1 e2) (Interval.add i1 i2) := by
  filter_upwards [h1, h2] with ω a b
  exact add_mem a b

theorem support_scale (c : ℚ) (e : Expr) (i : Interval) (h : ExprSupport e i) :
    ExprSupport (.scale c e) (Interval.scale c i) := by
  filter_upwards [h] with ω a
  exact scale_mem a

theorem support_mul (e1 e2 : Expr) (i1 i2 : Interval) (h1 : ExprSupport e1 i1)
    (h2 : ExprSupport e2 i2) : ExprSupport (.mul e1 e2) (Interval.mul i1 i2) := by
  filter_upwards [h1, h2] with ω a b
  exact mul_mem a b

theorem support_logistic (e : Expr) (i : Interval) (h : ExprSupport e i) :
    ExprSupport (.logistic e) (Interval.logistic i) := by
  filter_upwards [h] with ω a
  exact logistic_mem a

theorem support_clip (e : Expr) (a b : ℚ) (i : Interval) (hab : a ≤ b) (h : ExprSupport e i) :
    ExprSupport (.clip e a b) (Interval.clip i a b) := by
  filter_upwards [h] with ω x
  exact clip_mem hab x

theorem support_tanh (e : Expr) : ExprSupport (.tanh e) ⟨.fin (-1), .fin 1⟩ := by
  refine ae_of_all _ fun ω => ?_
  refine ⟨?_, ?_⟩
  · simpa [ExtRat.LeR, evalE] using (Real.neg_one_lt_tanh _).le
  · simpa [ExtRat.GeR, evalE] using (Real.tanh_lt_one _).le

theorem support_exp (e : Expr) (i : Interval) (h : ExprSupport e i) :
    ExprSupport (.exp e) (Interval.exp i) := by
  filter_upwards [h] with ω a
  obtain ⟨l, u⟩ := i
  have h0 : (0 : ℝ) ≤ Real.exp (evalE e ω) := (Real.exp_pos _).le
  rcases u with _ | b | _
  · exact absurd a.2 (by simp [ExtRat.GeR])
  · show (⟨.fin 0, .fin (expHi b)⟩ : Interval).Contains (Real.exp (evalE e ω))
    refine ⟨?_, ?_⟩
    · simpa [ExtRat.LeR] using h0
    · simp only [ExtRat.GeR]
      exact exp_le_expHi a.2
  · show (⟨.fin 0, .posInf⟩ : Interval).Contains (Real.exp (evalE e ω))
    exact ⟨by simpa [ExtRat.LeR] using h0, by simp [ExtRat.GeR]⟩

theorem support_sqrtScale (c : ℚ) (e : Expr) (i : Interval) (h : ExprSupport e i) :
    ExprSupport (.sqrtScale c e) (Interval.mul ⟨.fin 0, .fin (if c ≤ 1 then 1 else c)⟩ i) := by
  filter_upwards [h] with ω a
  exact sqrtScale_mem a

theorem support_mono (e : Expr) (i : Interval) (lo hi : ℚ) (h : ExprSupport e i)
    (hsub : i.subsetOf lo hi = true) : ExprSupport e ⟨.fin lo, .fin hi⟩ := by
  filter_upwards [h] with ω a
  obtain ⟨l, u⟩ := i
  obtain ⟨hl, hu⟩ := a
  simp only [Interval.subsetOf, Bool.and_eq_true] at hsub
  obtain ⟨s1, s2⟩ := hsub
  refine ⟨?_, ?_⟩
  · rcases l with _ | r | _
    · simp [ExtRat.le] at s1
    · simp only [ExtRat.le, decide_eq_true_eq] at s1
      simp only [ExtRat.LeR] at hl ⊢
      exact (by exact_mod_cast s1 : (lo : ℝ) ≤ r).trans hl
    · exact absurd hl (by simp [ExtRat.LeR])
  · rcases u with _ | r | _
    · exact absurd hu (by simp [ExtRat.GeR])
    · simp only [ExtRat.le, decide_eq_true_eq] at s2
      simp only [ExtRat.GeR] at hu ⊢
      exact hu.trans (by exact_mod_cast s2)
    · simp [ExtRat.le] at s2

-- ---------------------------------------------------------------------------
-- Boundedness
-- ---------------------------------------------------------------------------

theorem bounded_const (c : ℚ) : ExprBounded (.const c) :=
  memLp_const (c : ℝ)

theorem bounded_add (e1 e2 : Expr) (h1 : ExprBounded e1) (h2 : ExprBounded e2) :
    ExprBounded (.add e1 e2) := by
  have : evalE (.add e1 e2) = fun ω => evalE e1 ω + evalE e2 ω := by
    funext ω; simp [evalE]
  unfold ExprBounded at *
  rw [this]
  exact h1.add h2

theorem bounded_scale_zero (e : Expr) : ExprBounded (.scale 0 e) := by
  have : evalE (.scale 0 e) = fun _ => 0 := by
    funext ω; simp [evalE]
  unfold ExprBounded
  rw [this]
  exact memLp_const 0

theorem bounded_scale (c : ℚ) (e : Expr) (h : ExprBounded e) : ExprBounded (.scale c e) := by
  have : evalE (.scale c e) = fun ω => (c : ℝ) * evalE e ω := by
    funext ω; simp [evalE]
  unfold ExprBounded at *
  rw [this]
  exact h.const_mul _

theorem not_bounded_scale (c : ℚ) (e : Expr) (hc : c ≠ 0) (h : ¬ ExprBounded e) :
    ¬ ExprBounded (.scale c e) := by
  intro hb
  apply h
  have hc' : (c : ℝ) ≠ 0 := by exact_mod_cast hc
  have : evalE e = fun ω => ((c : ℝ))⁻¹ * evalE (.scale c e) ω := by
    funext ω; simp [evalE]; field_simp
  unfold ExprBounded at *
  rw [this]
  exact hb.const_mul _

theorem bounded_mul (e1 e2 : Expr) (h1 : ExprBounded e1) (h2 : ExprBounded e2) :
    ExprBounded (.mul e1 e2) := by
  obtain ⟨C1, hC1⟩ := exists_ae_bound h1
  obtain ⟨C2, hC2⟩ := exists_ae_bound h2
  refine memLp_top_of_ae_abs (measurable_evalE _) (C1 * C2) ?_
  filter_upwards [hC1, hC2] with ω a b
  simp only [evalE, abs_mul]
  exact mul_le_mul a b (abs_nonneg _) ((abs_nonneg _).trans a)

theorem bounded_logistic (e : Expr) (_ : e.wellFormed = true) : ExprBounded (.logistic e) := by
  refine memLp_top_of_forall_abs (measurable_evalE _) 1 fun ω => ?_
  simp only [evalE]
  rw [abs_of_pos (Real.sigmoid_pos _)]
  exact (Real.sigmoid_lt_one _).le

theorem bounded_clip (e : Expr) (a b : ℚ) (_ : e.wellFormed = true) (hab : a ≤ b) :
    ExprBounded (.clip e a b) := by
  have hab' : (a : ℝ) ≤ b := by exact_mod_cast hab
  refine memLp_top_of_forall_abs (measurable_evalE _) (max |(a : ℝ)| |(b : ℝ)|) fun ω => ?_
  simp only [evalE]
  rw [abs_le]
  have h1 : -(max |(a : ℝ)| |(b : ℝ)|) ≤ a :=
    (neg_le_neg (le_max_left _ _)).trans (neg_abs_le _)
  have h2 : (b : ℝ) ≤ max |(a : ℝ)| |(b : ℝ)| := (le_abs_self _).trans (le_max_right _ _)
  exact ⟨h1.trans (le_max_left _ _), (max_le hab' (min_le_left _ _)).trans h2⟩

theorem bounded_tanh (e : Expr) : ExprBounded (.tanh e) := by
  refine memLp_top_of_forall_abs (measurable_evalE _) 1 fun ω => ?_
  simp only [evalE]
  exact (Real.abs_tanh_lt_one _).le

theorem bounded_exp (e : Expr) (i : Interval) (b : ℚ) (h : ExprSupport e i)
    (hb : i.hi = .fin b) : ExprBounded (.exp e) := by
  refine memLp_top_of_ae_abs (measurable_evalE _) ((expHi b : ℚ) : ℝ) ?_
  filter_upwards [h] with ω a
  have hx : evalE e ω ≤ b := by
    have := a.2
    rw [hb] at this
    exact this
  simp only [evalE]
  rw [abs_of_pos (Real.exp_pos _)]
  exact exp_le_expHi hx

theorem bounded_sqrtScale_zero (e : Expr) : ExprBounded (.sqrtScale 0 e) := by
  have : evalE (.sqrtScale 0 e) = fun _ => 0 := by
    funext ω; simp [evalE]
  unfold ExprBounded
  rw [this]
  exact memLp_const 0

theorem bounded_sqrtScale (c : ℚ) (e : Expr) (h : ExprBounded e) :
    ExprBounded (.sqrtScale c e) := by
  have : evalE (.sqrtScale c e) = fun ω => Real.sqrt (c : ℝ) * evalE e ω := by
    funext ω; simp [evalE]
  unfold ExprBounded at *
  rw [this]
  exact h.const_mul _

theorem not_bounded_sqrtScale (c : ℚ) (e : Expr) (hc : c > 0) (h : ¬ ExprBounded e) :
    ¬ ExprBounded (.sqrtScale c e) := by
  intro hb
  apply h
  have hc' : Real.sqrt (c : ℝ) ≠ 0 :=
    (Real.sqrt_pos.2 (by exact_mod_cast hc)).ne'
  have : evalE e = fun ω => (Real.sqrt (c : ℝ))⁻¹ * evalE (.sqrtScale c e) ω := by
    funext ω; simp [evalE]; field_simp
  unfold ExprBounded at *
  rw [this]
  exact hb.const_mul _

-- ---------------------------------------------------------------------------
-- Tier 0 expression support & boundedness laws
-- ---------------------------------------------------------------------------

theorem support_abs (e : Expr) (i : Interval) (h : ExprSupport e i) :
    ExprSupport (.abs e) (Interval.abs i) := by
  filter_upwards [h] with ω hx
  simp only [evalE, Interval.abs]
  cases hlo : i.lo with
  | negInf =>
    cases hhi : i.hi with
    | fin b =>
      simp only [Interval.Contains, ExtRat.LeR, ExtRat.GeR, hlo, hhi] at hx ⊢
      split_ifs with hb
      · exact ⟨by push_cast; linarith [neg_abs_le (evalE e ω), hx.2], trivial⟩
      · exact ⟨by simp [abs_nonneg], trivial⟩
    | _ =>
      simp only [Interval.Contains, ExtRat.LeR, ExtRat.GeR]
      exact ⟨by simp [abs_nonneg], trivial⟩
  | fin a =>
    cases hhi : i.hi with
    | posInf =>
      simp only [Interval.Contains, ExtRat.LeR, ExtRat.GeR, hlo, hhi] at hx ⊢
      split_ifs with ha
      · exact ⟨hx.1.trans (le_abs_self _), trivial⟩
      · exact ⟨by simp [abs_nonneg], trivial⟩
    | fin b =>
      simp only [Interval.Contains, ExtRat.LeR, ExtRat.GeR, hlo, hhi] at hx
      by_cases hab : a ≤ b
      · simp only [hab, ite_true, Interval.Contains, ExtRat.LeR, ExtRat.GeR]
        have hlo' : ((if (0 : ℚ) ≤ a then a else if b ≤ 0 then -b else 0 : ℚ) : ℝ) ≤ |evalE e ω| := by
          split_ifs with ha hb
          · exact hx.1.trans (le_abs_self _)
          · push_cast; linarith [neg_abs_le (evalE e ω), hx.2]
          · simp
        have hhi' : |evalE e ω| ≤ ((if ratAbs a ≥ ratAbs b then ratAbs a else ratAbs b : ℚ) : ℝ) := by
          have hra : ((ratAbs a : ℚ) : ℝ) = |(a : ℝ)| := by
            unfold ratAbs; split_ifs with hlt
            · have : (a : ℝ) < 0 := by exact_mod_cast hlt
              rw [abs_of_neg this]; push_cast; rfl
            · have : (0 : ℝ) ≤ a := by exact_mod_cast (not_lt.mp hlt)
              rw [abs_of_nonneg this]
          have hrb : ((ratAbs b : ℚ) : ℝ) = |(b : ℝ)| := by
            unfold ratAbs; split_ifs with hlt
            · have : (b : ℝ) < 0 := by exact_mod_cast hlt
              rw [abs_of_neg this]; push_cast; rfl
            · have : (0 : ℝ) ≤ b := by exact_mod_cast (not_lt.mp hlt)
              rw [abs_of_nonneg this]
          have habs : |evalE e ω| ≤ max |(a : ℝ)| |(b : ℝ)| := abs_le_max_abs_abs hx.1 hx.2
          by_cases hge : ratAbs a ≥ ratAbs b
          · simp only [hge, ite_true]
            have : |(b : ℝ)| ≤ |(a : ℝ)| := by rw [← hra, ← hrb]; exact_mod_cast hge
            rw [hra]; exact habs.trans (max_le le_rfl this)
          · simp only [hge, ite_false]
            have : |(a : ℝ)| ≤ |(b : ℝ)| := by rw [← hra, ← hrb]; exact_mod_cast (le_of_not_ge hge)
            rw [hrb]; exact habs.trans (max_le this le_rfl)
        exact ⟨hlo', hhi'⟩
      · simp only [hab, ite_false, Interval.Contains, ExtRat.LeR, ExtRat.GeR]
        exact ⟨by simp, trivial⟩
    | negInf =>
      simp only [Interval.Contains, ExtRat.LeR, ExtRat.GeR]
      exact ⟨by simp [abs_nonneg], trivial⟩
  | posInf =>
    simp only [Interval.Contains, ExtRat.LeR, ExtRat.GeR]
    exact ⟨by simp [abs_nonneg], trivial⟩

private noncomputable def stdNcdf (x : ℝ) : ℝ :=
  (gaussianReal 0 1 (Set.Iic x)).toReal

private lemma stdNcdf_nonneg (x : ℝ) : 0 ≤ stdNcdf x := ENNReal.toReal_nonneg

private lemma stdNcdf_le_one (x : ℝ) : stdNcdf x ≤ 1 := by
  have h := measure_mono (μ := gaussianReal 0 1) (Set.subset_univ (Set.Iic x))
  have h1 : (gaussianReal 0 1 Set.univ).toReal = 1 := by simp
  rw [← h1]
  exact ENNReal.toReal_mono (measure_ne_top _ _) h

private lemma stdNcdf_mono {x y : ℝ} (h : x ≤ y) : stdNcdf x ≤ stdNcdf y :=
  ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (Set.Iic_subset_Iic.mpr h))

private lemma stdNcdf_neg (x : ℝ) : stdNcdf (-x) = 1 - stdNcdf x := by
  have hsym : (gaussianReal (0 : ℝ) 1).map (fun t : ℝ => -t) = gaussianReal 0 1 := by
    simpa using gaussianReal_map_neg (μ := (0 : ℝ)) (v := 1)
  have hIci : gaussianReal 0 1 (Set.Iic (-x)) = gaussianReal 0 1 (Set.Ici x) := by
    conv_lhs => rw [← hsym]
    rw [Measure.map_apply measurable_neg measurableSet_Iic]
    congr 1; ext t; simp [neg_le]
  have hsing : gaussianReal (0 : ℝ) 1 {x} = 0 := by
    have hac : gaussianReal (0 : ℝ) 1 ≪ volume := gaussianReal_absolutelyContinuous 0 one_ne_zero
    exact hac (by simp)
  have hdisj : gaussianReal 0 1 (Set.Iic x ∩ Set.Ici x) = 0 := by
    have : Set.Iic x ∩ Set.Ici x = {x} := Set.Iic_inter_Ici.trans (Set.Icc_self x)
    rw [this]; exact hsing
  have hunion : Set.Iic x ∪ Set.Ici x = Set.univ := by
    ext t; simp [le_total]
  have hadd := measure_union_add_inter (μ := gaussianReal 0 1) (s := Set.Iic x) (t := Set.Ici x)
    measurableSet_Ici
  rw [hunion, hdisj, add_zero, measure_univ, ← hIci] at hadd
  have htr := congrArg ENNReal.toReal hadd
  rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _), ENNReal.toReal_one] at htr
  unfold stdNcdf; linarith

private lemma stdNcdf_zero : stdNcdf 0 = 1 / 2 := by
  have h := stdNcdf_neg 0
  simp only [neg_zero] at h
  linarith

private lemma stdNcdf_le_ncdfHi {b : ℚ} : stdNcdf (b : ℝ) ≤ (ncdfHi b : ℝ) := by
  unfold ncdfHi
  split_ifs with hb
  · have hbR : (b : ℝ) ≤ 0 := by exact_mod_cast hb
    push_cast
    exact (stdNcdf_mono hbR).trans (by rw [stdNcdf_zero])
  · have hbR : (0 : ℝ) < b := by exact_mod_cast (lt_of_not_ge hb)
    have hIoi : 1 - stdNcdf (b : ℝ) = (gaussianReal 0 1 (Set.Ioi (b : ℝ))).toReal := by
      have hcompl := measure_compl (μ := gaussianReal 0 1) (s := Set.Iic (b : ℝ)) measurableSet_Iic
        (measure_ne_top _ _)
      rw [Set.compl_Iic, measure_univ] at hcompl
      have htr := congrArg ENNReal.toReal hcompl
      rw [ENNReal.toReal_sub_of_le (measure_mono (Set.subset_univ _) |>.trans_eq measure_univ)
          (by simp), ENNReal.toReal_one] at htr
      exact htr.symm
    have hsub : Set.Ioc (b : ℝ) ((b : ℝ) + 1) ⊆ Set.Ioi (b : ℝ) := fun _ hx => hx.1
    have hmono : (gaussianReal 0 1 (Set.Ioc (b : ℝ) ((b : ℝ) + 1))).toReal ≤
        (gaussianReal 0 1 (Set.Ioi (b : ℝ))).toReal :=
      ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsub)
    have hdens : gaussianReal (0 : ℝ) 1 (Set.Ioc (b : ℝ) ((b : ℝ) + 1)) =
        ∫⁻ t in Set.Ioc (b : ℝ) ((b : ℝ) + 1), gaussianPDF 0 1 t ∂volume := by
      rw [gaussianReal_of_var_ne_zero 0 one_ne_zero, withDensity_apply _ measurableSet_Ioc]
    set tq : ℚ := b + 1
    set k : ℕ := ceilAbs (tq * tq / 2)
    have hlow : (1 : ℝ) / (3 * ((3 ^ k : ℕ) : ℝ)) ≤
        (gaussianReal 0 1 (Set.Ioc (b : ℝ) ((b : ℝ) + 1))).toReal := by
      rw [hdens]
      have hc0 : (0 : ℝ) < 1 / (3 * ((3 ^ k : ℕ) : ℝ)) := by positivity
      have hpi : Real.sqrt (2 * Real.pi) ≤ 3 := by
        have h9 : 2 * Real.pi ≤ 3 ^ 2 := by
          have := Real.pi_lt_d2; linarith
        exact (Real.sqrt_le_sqrt h9).trans (by rw [Real.sqrt_sq (by norm_num)])
      have hexp : ∀ x ∈ Set.Ioc (b : ℝ) ((b : ℝ) + 1),
          ENNReal.ofReal (1 / (3 * ((3 ^ k : ℕ) : ℝ))) ≤ gaussianPDF 0 1 x := by
        intro x hx
        rw [gaussianPDF, ENNReal.ofReal_le_ofReal_iff (gaussianPDFReal_nonneg _ _ _)]
        simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero, inv_eq_one_div]
        have hx2 : x ^ 2 / 2 ≤ ((tq * tq / 2 : ℚ) : ℝ) := by
          have hx0 : 0 < x := lt_trans hbR hx.1
          have hx1 : x ≤ (tq : ℝ) := by push_cast [tq]; exact hx.2
          push_cast; nlinarith
        have h3 : Real.exp (x ^ 2 / 2) ≤ ((3 ^ k : ℕ) : ℝ) := by
          have h1 : Real.exp (x ^ 2 / 2) ≤ Real.exp ((tq * tq / 2 : ℚ) : ℝ) :=
            Real.exp_le_exp.2 hx2
          have h2 : Real.exp ((tq * tq / 2 : ℚ) : ℝ) ≤ (3 : ℝ) ^ k :=
            exp_le_three_pow ((le_abs_self _).trans (abs_le_ceilAbs (tq * tq / 2)))
          simpa using h1.trans h2
        have hden_le : Real.sqrt (2 * Real.pi) * Real.exp (x ^ 2 / 2) ≤ 3 * ((3 ^ k : ℕ) : ℝ) :=
          mul_le_mul hpi h3 (Real.exp_pos _).le (by norm_num)
        have hneg_eq : -x ^ 2 / 2 = -(x ^ 2 / 2) := by ring
        rw [hneg_eq, Real.exp_neg, one_div, one_div, ← mul_inv]
        exact inv_anti₀ (by positivity) hden_le
      have hlint : ENNReal.ofReal (1 / (3 * ((3 ^ k : ℕ) : ℝ))) ≤
          ∫⁻ t in Set.Ioc (b : ℝ) ((b : ℝ) + 1), gaussianPDF 0 1 t ∂volume := by
        calc ENNReal.ofReal (1 / (3 * ((3 ^ k : ℕ) : ℝ)))
            = ENNReal.ofReal (1 / (3 * ((3 ^ k : ℕ) : ℝ))) * volume (Set.Ioc (b : ℝ) ((b : ℝ) + 1)) := by
              rw [Real.volume_Ioc, add_sub_cancel_left, ENNReal.ofReal_one, mul_one]
          _ = ∫⁻ _ in Set.Ioc (b : ℝ) ((b : ℝ) + 1),
                ENNReal.ofReal (1 / (3 * ((3 ^ k : ℕ) : ℝ))) ∂volume := by
              rw [setLIntegral_const]
          _ ≤ ∫⁻ t in Set.Ioc (b : ℝ) ((b : ℝ) + 1), gaussianPDF 0 1 t ∂volume :=
              setLIntegral_mono_ae (measurable_gaussianPDF 0 1).aemeasurable
                (ae_of_all _ fun t ht => hexp t ht)
      have hne : (∫⁻ t in Set.Ioc (b : ℝ) ((b : ℝ) + 1), gaussianPDF 0 1 t ∂volume) ≠ ⊤ := by
        rw [← hdens]; exact measure_ne_top _ _
      rw [← ENNReal.toReal_ofReal hc0.le]
      exact ENNReal.toReal_mono hne hlint
    have hgoal : (1 : ℝ) / (3 * ((3 ^ k : ℕ) : ℝ)) ≤ 1 - stdNcdf (b : ℝ) := by
      rw [hIoi]; exact hlow.trans hmono
    push_cast [k, tq] at hgoal ⊢
    linarith

private lemma ncdfLo_le_stdNcdf {a : ℚ} : (ncdfLo a : ℝ) ≤ stdNcdf (a : ℝ) := by
  unfold ncdfLo
  split_ifs with ha
  · have haR : (0 : ℝ) ≤ a := by exact_mod_cast ha
    push_cast
    exact (by rw [stdNcdf_zero] : (1 : ℝ) / 2 ≤ stdNcdf 0).trans (stdNcdf_mono haR)
  · have haR : (a : ℝ) < 0 := by exact_mod_cast (lt_of_not_ge ha)
    have hna : (-a : ℚ) > 0 := by linarith [lt_of_not_ge ha]
    have hhi := stdNcdf_le_ncdfHi (b := -a)
    have hneg : stdNcdf (a : ℝ) = 1 - stdNcdf ((-a : ℚ) : ℝ) := by
      have := stdNcdf_neg ((-a : ℚ) : ℝ)
      push_cast at this ⊢
      simpa using this
    have hrat : ratAbs a = -a := by unfold ratAbs; simp [lt_of_not_ge ha]
    have hnc : ncdfHi (-a) = 1 - 1 / (3 * ((3 ^ ceilAbs ((ratAbs a + 1) * (ratAbs a + 1) / 2) : ℕ) : ℚ)) := by
      unfold ncdfHi
      have hnot : ¬ (-a ≤ 0) := by linarith
      simp [hnot, hrat]
    rw [hnc] at hhi
    rw [hneg]
    push_cast at hhi ⊢
    linarith

theorem support_ncdf (e : Expr) (i : Interval) (h : ExprSupport e i) :
    ExprSupport (.ncdf e) (Interval.ncdf i) := by
  filter_upwards [h] with ω hx
  change (Interval.ncdf i).Contains (stdNcdf (evalE e ω))
  cases hlo : i.lo with
  | negInf =>
    cases hhi : i.hi with
    | fin b =>
      simp only [Interval.ncdf, Interval.Contains, ExtRat.LeR, ExtRat.GeR, hlo, hhi] at hx ⊢
      exact ⟨by simpa using stdNcdf_nonneg _, (stdNcdf_mono hx.2).trans stdNcdf_le_ncdfHi⟩
    | _ =>
      simp only [Interval.ncdf, Interval.Contains, ExtRat.LeR, ExtRat.GeR, hlo, hhi]
      exact ⟨by simpa using stdNcdf_nonneg _, by simpa using stdNcdf_le_one _⟩
  | fin a =>
    cases hhi : i.hi with
    | posInf =>
      simp only [Interval.ncdf, Interval.Contains, ExtRat.LeR, ExtRat.GeR, hlo, hhi] at hx ⊢
      exact ⟨ncdfLo_le_stdNcdf.trans (stdNcdf_mono hx.1), by simpa using stdNcdf_le_one _⟩
    | fin b =>
      simp only [Interval.ncdf, Interval.Contains, ExtRat.LeR, ExtRat.GeR, hlo, hhi] at hx ⊢
      split_ifs with hab
      · exact ⟨ncdfLo_le_stdNcdf.trans (stdNcdf_mono hx.1), (stdNcdf_mono hx.2).trans stdNcdf_le_ncdfHi⟩
      · exact ⟨by simpa using stdNcdf_nonneg _, by simpa using stdNcdf_le_one _⟩
    | negInf =>
      simp only [Interval.ncdf, Interval.Contains, ExtRat.LeR, ExtRat.GeR, hlo, hhi]
      exact ⟨by simpa using stdNcdf_nonneg _, by simpa using stdNcdf_le_one _⟩
  | posInf =>
    simp only [Interval.ncdf, Interval.Contains, ExtRat.LeR, ExtRat.GeR, hlo]
    exact ⟨by simpa using stdNcdf_nonneg _, by simpa using stdNcdf_le_one _⟩

theorem support_sin (e : Expr) : ExprSupport (.sin e) ⟨.fin (-1), .fin 1⟩ :=
  ae_of_all _ fun ω => by
    simp only [evalE, Interval.Contains, ExtRat.LeR, ExtRat.GeR]
    push_cast
    exact ⟨Real.neg_one_le_sin _, Real.sin_le_one _⟩

theorem support_ind (e : Expr) (c : ℚ) : ExprSupport (.ind e c) ⟨.fin 0, .fin 1⟩ :=
  ae_of_all _ fun ω => by
    simp only [evalE, Interval.Contains, ExtRat.LeR, ExtRat.GeR]
    push_cast
    split_ifs <;> norm_num

theorem support_center (e : Expr) (i : Interval) (h : ExprSupport e i) :
    ExprSupport (.center e) (Interval.center i) := by
  cases hlo : i.lo with
  | fin a =>
    cases hhi : i.hi with
    | fin b =>
      simp only [Interval.center, hlo, hhi]
      split_ifs with hab
      · have hbd : ExprBounded e := by
          refine memLp_top_of_ae_abs (measurable_evalE e) (max |(a : ℝ)| |(b : ℝ)|) ?_
          filter_upwards [h] with ω hω
          simp only [Interval.Contains, ExtRat.LeR, ExtRat.GeR, hlo, hhi] at hω
          exact abs_le_max_abs_abs hω.1 hω.2
        have hint : Integrable (evalE e) PE := memLp_one_iff_integrable.1 (MemLp.mono_exponent hbd le_top)
        have hge : (a : ℝ) ≤ ∫ ω', evalE e ω' ∂PE := by
          have h1 := integral_mono_ae (integrable_const (a : ℝ)) hint (by
            filter_upwards [h] with ω hω
            simp only [Interval.Contains, ExtRat.LeR, ExtRat.GeR, hlo, hhi] at hω
            exact hω.1)
          simpa using h1
        have hle : ∫ ω', evalE e ω' ∂PE ≤ (b : ℝ) := by
          have h1 := integral_mono_ae hint (integrable_const (b : ℝ)) (by
            filter_upwards [h] with ω hω
            simp only [Interval.Contains, ExtRat.LeR, ExtRat.GeR, hlo, hhi] at hω
            exact hω.2)
          simpa using h1
        filter_upwards [h] with ω hω
        simp only [evalE, Interval.Contains, ExtRat.LeR, ExtRat.GeR, hlo, hhi] at hω ⊢
        push_cast
        exact ⟨by linarith, by linarith⟩
      · exact ae_of_all _ fun _ => ⟨trivial, trivial⟩
    | _ =>
      simp only [Interval.center, hlo, hhi]
      exact ae_of_all _ fun _ => ⟨trivial, trivial⟩
  | _ =>
    simp only [Interval.center, hlo]
    exact ae_of_all _ fun _ => ⟨trivial, trivial⟩

theorem bounded_abs (e : Expr) (h : ExprBounded e) : ExprBounded (.abs e) := by
  obtain ⟨C, hC⟩ := exists_ae_bound h
  refine memLp_top_of_ae_abs (measurable_evalE _) C ?_
  filter_upwards [hC] with ω hω
  simpa [evalE] using hω

theorem not_bounded_abs (e : Expr) (h : ¬ ExprBounded e) : ¬ ExprBounded (.abs e) := by
  intro hb
  apply h
  obtain ⟨C, hC⟩ := exists_ae_bound hb
  refine memLp_top_of_ae_abs (measurable_evalE e) C ?_
  filter_upwards [hC] with ω hω
  simpa [evalE] using hω

theorem bounded_ncdf (e : Expr) : ExprBounded (.ncdf e) :=
  memLp_top_of_forall_abs (measurable_evalE _) 1 fun ω => by
    change |stdNcdf (evalE e ω)| ≤ 1
    rw [abs_of_nonneg (stdNcdf_nonneg _)]
    exact stdNcdf_le_one _

theorem bounded_sin (e : Expr) : ExprBounded (.sin e) :=
  memLp_top_of_forall_abs (measurable_evalE _) 1 fun ω => by
    simpa [evalE] using Real.abs_sin_le_one (evalE e ω)

theorem bounded_ind (e : Expr) (c : ℚ) : ExprBounded (.ind e c) :=
  memLp_top_of_forall_abs (measurable_evalE _) 1 fun ω => by
    simp only [evalE]; split_ifs <;> norm_num

theorem bounded_center (e : Expr) (h : ExprBounded e) : ExprBounded (.center e) := by
  have : evalE (.center e) = fun ω => evalE e ω - ∫ ω', evalE e ω' ∂PE := rfl
  unfold ExprBounded at *
  rw [this]
  exact h.sub (memLp_const _)

theorem not_bounded_center (e : Expr) (h : ¬ ExprBounded e) : ¬ ExprBounded (.center e) := by
  intro hb
  apply h
  have : evalE e = fun ω => evalE (.center e) ω + ∫ ω', evalE e ω' ∂PE := by
    funext ω; simp [evalE]
  unfold ExprBounded at *
  rw [this]
  exact hb.add (memLp_const _)

end DGPType.Model
