import DGPType.Model.PropLaws

/-!
# DGPType.Model.SlopeLaws

Sign of `Cov(x, u)` for an endogenous regression error (`ExprCovSign`), which refutes a claimed OLS
slope (`not_olsSlope_clusterLinear` in `DGPType.Model.DGPLaws`).

`monoIn_sound`: `Expr.monoIn` finds strictly monotone functions of one expression `b`. Two such
functions are correlated unless `b` is a.s. constant (`cov_pos_of_comonotone`), and covariances of
one sign add up (`covSign_add`). Only one-variable monotonicity is used, so no association
inequality for product measures is needed.
-/

open MeasureTheory ProbabilityTheory

namespace DGPType.Model

/-- Strictly increasing (`up = true`) or strictly decreasing (`up = false`). -/
def StrictDir (up : Bool) (f : ℝ → ℝ) : Prop := if up then StrictMono f else StrictAnti f

private lemma StrictDir.comp_mono {up : Bool} {f g : ℝ → ℝ} (hg : StrictMono g)
    (hf : StrictDir up f) : StrictDir up (g ∘ f) := by
  cases up
  · exact hg.comp_strictAnti hf
  · exact hg.comp hf

private lemma StrictDir.comp_anti {up : Bool} {f g : ℝ → ℝ} (hg : StrictAnti g)
    (hf : StrictDir (!up) f) : StrictDir up (g ∘ f) := by
  cases up
  · exact hg.comp_strictMono hf
  · exact hg.comp hf

private lemma StrictDir.add {up : Bool} {f g : ℝ → ℝ} (hf : StrictDir up f)
    (hg : StrictDir up g) : StrictDir up (fun x => f x + g x) := by
  cases up
  · exact StrictAnti.add hf hg
  · exact StrictMono.add hf hg

private lemma evalE_factors {b e : Expr} (h : ∀ f ∈ e.factors, f = b) (ω : Key → ℝ) :
    evalE e ω = evalE b ω ^ e.factors.length := by
  induction e with
  | mul e1 e2 ih1 ih2 =>
    simp only [Expr.factors, List.mem_append] at h
    simp only [Expr.factors, List.length_append, pow_add, evalE,
      ih1 fun f hf => h f (Or.inl hf), ih2 fun f hf => h f (Or.inr hf)]
  | _ => simp [Expr.factors, ← h _ (List.mem_singleton.2 rfl)]

/-- An even power of `b` times `b` is an odd power of `b`. -/
private lemma evalE_evenPower {b e : Expr} (h : e.isEvenPowerOf b = true) :
    ∃ n, Odd n ∧ ∀ ω, evalE b ω * evalE e ω = evalE b ω ^ n := by
  simp only [Expr.isEvenPowerOf, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at h
  refine ⟨e.factors.length + 1, (Nat.even_iff.2 h.2).add_one, fun ω => ?_⟩
  rw [evalE_factors h.1 ω, pow_succ, mul_comm]

private lemma tanh_strictMono : StrictMono Real.tanh := by
  intro a b h
  rw [tanh_eq_sigmoid, tanh_eq_sigmoid]
  linarith [Real.sigmoid_strictMono (show 2 * a < 2 * b by linarith)]

/-- Soundness of `Expr.monoIn`. -/
theorem monoIn_sound (b e : Expr) : ∀ up, e.monoIn b up = true →
    ∃ f : ℝ → ℝ, StrictDir up f ∧ ∀ ω, evalE e ω = f (evalE b ω) := by
  have base : ∀ (e : Expr) (up : Bool), (up && e == b) = true →
      ∃ f : ℝ → ℝ, StrictDir up f ∧ ∀ ω, evalE e ω = f (evalE b ω) := by
    intro e up h
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨id, strictMono_id, fun _ => rfl⟩
  have post : ∀ {e e' : Expr} {up : Bool} (g : ℝ → ℝ), StrictMono g →
      (∀ ω, evalE e' ω = g (evalE e ω)) →
      (∃ f : ℝ → ℝ, StrictDir up f ∧ ∀ ω, evalE e ω = f (evalE b ω)) →
      ∃ f : ℝ → ℝ, StrictDir up f ∧ ∀ ω, evalE e' ω = f (evalE b ω) := by
    rintro e e' up g hg he ⟨f, hf, hfe⟩
    exact ⟨g ∘ f, hf.comp_mono hg, fun ω => by rw [he, hfe]; rfl⟩
  induction e with
  | add e1 e2 ih1 ih2 =>
    intro up h
    simp only [Expr.monoIn, Bool.or_eq_true, Bool.and_eq_true (e1.monoIn b up),
      Bool.and_eq_true (e1.constVal.isSome)] at h
    rcases h with (h | ⟨h1, h2 | h2⟩) | ⟨h1, h2⟩
    · exact base _ up h
    · obtain ⟨f, hf, hfe⟩ := ih1 up h1
      obtain ⟨g, hg, hge⟩ := ih2 up h2
      exact ⟨_, hf.add hg, fun ω => by simp [evalE, hfe, hge]⟩
    · obtain ⟨c, hc⟩ := Option.isSome_iff_exists.1 h2
      exact post (fun x => x + (c : ℝ)) (fun _ _ h => by simpa using h)
        (fun ω => by simp [evalE, evalE_of_constVal e2 c hc ω]) (ih1 up h1)
    · obtain ⟨c, hc⟩ := Option.isSome_iff_exists.1 h1
      exact post (fun x => (c : ℝ) + x) (fun _ _ h => by simpa using h)
        (fun ω => by simp [evalE, evalE_of_constVal e1 c hc ω]) (ih2 up h2)
  | scale c e ih =>
    intro up h
    simp only [Expr.monoIn, Bool.or_eq_true, Bool.and_eq_true (decide _), decide_eq_true_eq] at h
    rcases h with (h | ⟨hc, h⟩) | ⟨hc, h⟩
    · exact base _ up h
    · have hc' : (0 : ℝ) < c := by exact_mod_cast hc
      exact post (fun x => (c : ℝ) * x) (fun _ _ h => mul_lt_mul_of_pos_left h hc')
        (fun ω => rfl) (ih up h)
    · have hc' : (c : ℝ) < 0 := by exact_mod_cast hc
      obtain ⟨f, hf, hfe⟩ := ih (!up) h
      have hg : StrictAnti fun x : ℝ => (c : ℝ) * x := fun _ _ h => mul_lt_mul_of_neg_left h hc'
      exact ⟨_, hf.comp_anti hg, fun ω => by simp [evalE, hfe]⟩
  | sqrtScale c e ih =>
    intro up h
    simp only [Expr.monoIn, Bool.or_eq_true, Bool.and_eq_true (decide _), decide_eq_true_eq] at h
    rcases h with h | ⟨hc, h⟩
    · exact base _ up h
    · have hc' : (0 : ℝ) < Real.sqrt c := Real.sqrt_pos.2 (by exact_mod_cast hc)
      exact post (fun x => Real.sqrt c * x) (fun _ _ h => mul_lt_mul_of_pos_left h hc')
        (fun ω => rfl) (ih up h)
  | mul e1 e2 ih1 ih2 =>
    intro up h
    simp only [Expr.monoIn, Bool.or_eq_true, Bool.and_eq_true (Expr.isEvenPowerOf _ _)] at h
    rcases h with (h | ⟨hp, h⟩) | ⟨hp, h⟩
    · exact base _ up h
    · obtain ⟨n, hn, he⟩ := evalE_evenPower hp
      exact post (fun x => x ^ n) hn.strictMono_pow (fun ω => he ω) (ih1 up h)
    · obtain ⟨n, hn, he⟩ := evalE_evenPower hp
      exact post (fun x => x ^ n) hn.strictMono_pow
        (fun ω => by rw [← he ω]; exact mul_comm _ _) (ih2 up h)
  | logistic e ih =>
    intro up h
    simp only [Expr.monoIn, Bool.or_eq_true] at h
    rcases h with h | h
    · exact base _ up h
    · exact post _ Real.sigmoid_strictMono (fun ω => rfl) (ih up h)
  | tanh e ih =>
    intro up h
    simp only [Expr.monoIn, Bool.or_eq_true] at h
    rcases h with h | h
    · exact base _ up h
    · exact post _ tanh_strictMono (fun ω => rfl) (ih up h)
  | exp e ih =>
    intro up h
    simp only [Expr.monoIn, Bool.or_eq_true] at h
    rcases h with h | h
    · exact base _ up h
    · exact post _ Real.exp_strictMono (fun ω => rfl) (ih up h)
  | ncdf e ih =>
    intro up h
    simp only [Expr.monoIn, Bool.or_eq_true] at h
    rcases h with h | h
    · exact base _ up h
    · exact post _ Phi_strictMono (fun ω => rfl) (ih up h)
  | center e ih =>
    intro up h
    simp only [Expr.monoIn, Bool.or_eq_true] at h
    rcases h with h | h
    · exact base _ up h
    · exact post (fun x => x - ∫ ω', evalE e ω' ∂PE) (fun _ _ h => by simpa using h)
        (fun ω => rfl) (ih up h)
  | _ => intro up h; exact base _ up (by simpa only [Expr.monoIn] using h)

/-- **Strict Chebyshev association inequality.** Two square-integrable functions that order the
outcomes as `B` does have positive covariance unless `B` is a.s. constant. With an independent copy
`ω'`, `2 Cov(X, Y) = ∫∫ (X ω - X ω') (Y ω - Y ω')`, and the inner integral is nonnegative. -/
lemma cov_pos_of_comonotone {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {B X Y : α → ℝ} (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ)
    (hB : ∀ c : ℝ, ¬ ∀ᵐ ω ∂μ, B ω = c)
    (h0 : ∀ ω ω', 0 ≤ (X ω - X ω') * (Y ω - Y ω'))
    (hne : ∀ ω ω', (X ω - X ω') * (Y ω - Y ω') = 0 → B ω = B ω') : 0 < cov[X, Y; μ] := by
  have iX : Integrable X μ := hX.integrable (by norm_num)
  have iY : Integrable Y μ := hY.integrable (by norm_num)
  have iXY : Integrable (fun ω => X ω * Y ω) μ := hX.integrable_mul hY
  have hcov : cov[X, Y; μ] = (∫ ω, X ω * Y ω ∂μ) - (∫ ω, X ω ∂μ) * ∫ ω, Y ω ∂μ :=
    covariance_eq_sub hX hY
  have a1 : ∀ ω', Integrable (fun ω => X ω * Y ω - Y ω' * X ω) μ :=
    fun ω' => iXY.sub (iX.const_mul _)
  have a2 : ∀ ω', Integrable (fun ω => X ω * Y ω - Y ω' * X ω - X ω' * Y ω) μ :=
    fun ω' => (a1 ω').sub (iY.const_mul _)
  have hexp : ∀ ω', (fun ω => (X ω - X ω') * (Y ω - Y ω')) =
      fun ω => X ω * Y ω - Y ω' * X ω - X ω' * Y ω + X ω' * Y ω' := by
    intro ω'; funext ω; ring
  have iin : ∀ ω', Integrable (fun ω => (X ω - X ω') * (Y ω - Y ω')) μ := by
    intro ω'
    rw [hexp]
    exact (a2 ω').add (integrable_const _)
  set I : α → ℝ := fun ω' => ∫ ω, (X ω - X ω') * (Y ω - Y ω') ∂μ with hI
  have hIval : I = fun ω' => (∫ ω, X ω * Y ω ∂μ) - (∫ ω, X ω ∂μ) * Y ω' -
      (∫ ω, Y ω ∂μ) * X ω' + X ω' * Y ω' := by
    funext ω'
    simp only [hI, hexp]
    rw [integral_add (a2 ω') (integrable_const _),
      integral_sub (a1 ω') (iY.const_mul _),
      integral_sub iXY (iX.const_mul _), integral_const_mul, integral_const_mul]
    simp
    ring
  have j1 : Integrable (fun ω' => (∫ ω, X ω * Y ω ∂μ) - (∫ ω, X ω ∂μ) * Y ω') μ :=
    (integrable_const _).sub (iY.const_mul _)
  have j2 : Integrable (fun ω' => (∫ ω, X ω * Y ω ∂μ) - (∫ ω, X ω ∂μ) * Y ω' -
      (∫ ω, Y ω ∂μ) * X ω') μ := j1.sub (iX.const_mul _)
  have iI : Integrable I μ := by rw [hIval]; exact j2.add iXY
  have hII : ∫ ω', I ω' ∂μ = 2 * cov[X, Y; μ] := by
    rw [hIval, integral_add j2 iXY, integral_sub j1 (iX.const_mul _),
      integral_sub (integrable_const _) (iY.const_mul _), integral_const_mul, integral_const_mul,
      hcov]
    simp
    ring
  have hI0 : 0 ≤ I := fun ω' => integral_nonneg fun ω => h0 ω ω'
  by_contra hc
  have hz : ∫ ω', I ω' ∂μ = 0 :=
    le_antisymm (by rw [hII]; linarith) (integral_nonneg hI0)
  obtain ⟨ω', hω'⟩ := ((integral_eq_zero_iff_of_nonneg hI0 iI).1 hz).exists
  have hae := (integral_eq_zero_iff_of_nonneg (fun ω => h0 ω ω') (iin ω')).1 hω'
  exact hB (B ω') (by filter_upwards [hae] with ω hω; exact hne ω ω' hω)

private lemma StrictDir.mul_nonneg {p : Bool} {f g : ℝ → ℝ} (hf : StrictDir p f)
    (hg : StrictDir p g) (s t : ℝ) :
    0 ≤ (f s - f t) * (g s - g t) ∧ ((f s - f t) * (g s - g t) = 0 → s = t) := by
  rcases lt_trichotomy s t with h | rfl | h
  · have : 0 < (f s - f t) * (g s - g t) := by
      cases p
      · exact mul_pos (sub_pos.2 (hf h)) (sub_pos.2 (hg h))
      · exact mul_pos_of_neg_of_neg (sub_neg.2 (hf h)) (sub_neg.2 (hg h))
    exact ⟨this.le, fun h' => absurd h' this.ne'⟩
  · simp
  · have : 0 < (f s - f t) * (g s - g t) := by
      cases p
      · exact mul_pos_of_neg_of_neg (sub_neg.2 (hf h)) (sub_neg.2 (hg h))
      · exact mul_pos (sub_pos.2 (hf h)) (sub_pos.2 (hg h))
    exact ⟨this.le, fun h' => absurd h' this.ne'⟩

/-- Strictly monotone functions of one non-degenerate expression are correlated, with the sign
given by whether their directions agree. -/
theorem covSign_of_monoIn (b x u : Expr) (p q : Bool) (hb : ExprNonDegenerate b)
    (hx : ExprInLp x 2) (hu : ExprInLp u 2) (hxb : x.monoIn b p = true)
    (hub : u.monoIn b q = true) : ExprCovSign (p == q) x u := by
  have hx2 := memLp_of_inLp_two hx
  have hu2 := memLp_of_inLp_two hu
  obtain ⟨f, hf, hfe⟩ := monoIn_sound b x p hxb
  obtain ⟨g, hg, hge⟩ := monoIn_sound b u q hub
  refine ⟨hx2, hu2, ?_⟩
  by_cases hpq : p = q
  · subst hpq
    simp only [beq_self_eq_true, ite_true]
    refine cov_pos_of_comonotone hx2 hu2 hb (fun ω ω' => ?_) (fun ω ω' => ?_) <;>
      simp only [hfe, hge]
    exacts [(hf.mul_nonneg hg _ _).1, (hf.mul_nonneg hg _ _).2]
  · have hq : q = !p := by cases p <;> cases q <;> simp_all
    subst hq
    have hn : StrictDir p fun t => -g t := by
      cases p
      · exact StrictMono.neg hg
      · exact StrictAnti.neg hg
    have : 0 < cov[evalE x, fun ω => -evalE u ω; PE] := by
      refine cov_pos_of_comonotone hx2 hu2.neg hb (fun ω ω' => ?_) (fun ω ω' => ?_) <;>
        simp only [hfe, hge]
      exacts [(hf.mul_nonneg hn _ _).1, (hf.mul_nonneg hn _ _).2]
    rw [covariance_fun_neg_right] at this
    have hb' : (p == !p) = false := by cases p <;> rfl
    simp only [hb', Bool.false_eq_true, ite_false]
    linarith

theorem covSign_comm (up : Bool) (x u : Expr) (h : ExprCovSign up x u) : ExprCovSign up u x := by
  obtain ⟨hx, hu, h⟩ := h
  exact ⟨hu, hx, by rwa [covariance_comm]⟩

/-- Summands whose covariances with `x` are zero or have one sign, one of them non-zero. -/
theorem covSign_add (up : Bool) (x u1 u2 : Expr) (h1 : ExprCovSign up x u1 ∨ ExprUncorr x u1)
    (h2 : ExprCovSign up x u2 ∨ ExprUncorr x u2) (h : ExprCovSign up x u1 ∨ ExprCovSign up x u2) :
    ExprCovSign up x (.add u1 u2) := by
  have hx : MemLp (evalE x) 2 PE := h.elim (·.1) (·.1)
  have hu1 : MemLp (evalE u1) 2 PE := h1.elim (·.2.1) (·.2.1)
  have hu2 : MemLp (evalE u2) 2 PE := h2.elim (·.2.1) (·.2.1)
  have he : evalE (.add u1 u2) = evalE u1 + evalE u2 := by funext ω; simp [evalE]
  refine ⟨hx, by rw [he]; exact hu1.add hu2, ?_⟩
  rw [he, covariance_add_right hx hu1 hu2]
  cases up <;> simp only [ExprCovSign, ExprUncorr, Bool.false_eq_true, ite_true, ite_false] at * <;>
    rcases h1 with ⟨-, -, h1⟩ | ⟨-, -, h1⟩ <;> rcases h2 with ⟨-, -, h2⟩ | ⟨-, -, h2⟩ <;>
    rcases h with ⟨-, -, h⟩ | ⟨-, -, h⟩ <;> linarith

end DGPType.Model
