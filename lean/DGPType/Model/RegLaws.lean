import DGPType.Model.RegMEst
import DGPType.Model.RegLocalMass
import DGPType.Model.SymLaws

/-!
# DGPType.Model.RegLaws

Semantics and laws of the `linearVec` DGP (Tier 2, regression).

A `linearVec n xs β₀ β u` DGP has i.i.d. rows `(x_1, …, x_K, y)` with
`y = β₀ + Σ_k β_k x_k + u`; the population coefficient statements below concern the common
single-row law `PE` (`n` only fixes the number of rows).  With the regressor vector
`x̃ = (1, x_1, …, x_K)` (`regX`) and the response `y` (`regY`):

* `RegOlsCoef`: `x̃, y ∈ L²` and the normal equations `E[x̃_k (y - x̃'β)] = 0` have a *unique*
  solution `β`, whose coordinate `j` is `v`.
* `RegMedianCoef`: `x̃ ∈ L¹` and the median-regression score equations `E[x̃_k sgn(y - x̃'β)] = 0`
  have a unique solution `β` with coordinate `j` equal to `v`.
* `RegHuberCoef k`: likewise with the Huber score `ψ_k(t) = max (-k) (min k t)`.
-/

open MeasureTheory ProbabilityTheory

namespace DGPType.Model

-- ---------------------------------------------------------------------------
-- Regressor vector and response
-- ---------------------------------------------------------------------------

/-- The regressor vector `x̃ = (1, x_1, …, x_K)`. -/
noncomputable def regX (xs : List Expr) : Fin (xs.length + 1) → (Key → ℝ) → ℝ :=
  Fin.cases (motive := fun _ => (Key → ℝ) → ℝ) (fun _ => 1) (fun k ω => evalE (xs.get k) ω)

/-- The response `y = β₀ + Σ β_k x_k + u`. -/
noncomputable def regY (b0 : ℚ) (b : List ℚ) (xs : List Expr) (u : Expr) : (Key → ℝ) → ℝ :=
  evalE (linVecY b0 b xs u)

/-- The coefficient vector `(c₀, β_1, …, β_K)`. -/
noncomputable def betaVec (c0 : ℝ) (b : List ℚ) (K : ℕ) : Fin (K + 1) → ℝ :=
  Fin.cases (motive := fun _ => ℝ) c0 (fun k => ((b.getD k 0 : ℚ) : ℝ))

lemma regX_zero (xs : List Expr) : regX xs 0 = fun _ => 1 := rfl

lemma regX_succ (xs : List Expr) (k : Fin xs.length) :
    regX xs k.succ = fun ω => evalE (xs.get k) ω := rfl

lemma measurable_regX (xs : List Expr) (k : Fin (xs.length + 1)) : Measurable (regX xs k) := by
  refine Fin.cases ?_ (fun k => ?_) k
  · exact measurable_const
  · exact measurable_evalE _

lemma lin_regX (xs : List Expr) (δ : Fin (xs.length + 1) → ℝ) (ω : Key → ℝ) :
    lin δ (regX xs) ω = δ 0 + ∑ k : Fin xs.length, δ k.succ * evalE (xs.get k) ω := by
  simp only [lin, Fin.sum_univ_succ, regX_zero, regX_succ, mul_one]

lemma evalE_linComb : ∀ (xs : List Expr) (b : List ℚ), b.length = xs.length → ∀ ω,
    evalE (linComb b xs) ω =
      ∑ k : Fin xs.length, ((b.getD k 0 : ℚ) : ℝ) * evalE (xs.get k) ω
  | [], b, h, ω => by
    cases b with
    | nil => simp [linComb, evalE]
    | cons _ _ => simp at h
  | x :: xs, b, h, ω => by
    cases b with
    | nil => simp at h
    | cons c cs =>
      have h' : cs.length = xs.length := by simpa using h
      show evalE (linComb (c :: cs) (x :: xs)) ω =
        ∑ k : Fin (xs.length + 1), (((c :: cs).getD k 0 : ℚ) : ℝ) * evalE ((x :: xs).get k) ω
      rw [Fin.sum_univ_succ]
      simp only [linComb, evalE]
      rw [evalE_linComb xs cs h' ω]
      simp

lemma regY_eq (b0 : ℚ) (b : List ℚ) (xs : List Expr) (u : Expr) (hb : b.length = xs.length)
    (c : ℝ) (ω : Key → ℝ) :
    regY b0 b xs u ω =
      ∑ l, betaVec ((b0 : ℝ) + c) b xs.length l * regX xs l ω + (evalE u ω - c) := by
  rw [Fin.sum_univ_succ]
  have e1 : regY b0 b xs u ω = (b0 : ℝ) + (evalE (linComb b xs) ω + evalE u ω) := rfl
  rw [e1, evalE_linComb xs b hb ω]
  simp only [betaVec, regX_zero, regX_succ, Fin.cases_zero, Fin.cases_succ]
  ring

lemma memLp_of_inLp_two {e : Expr} (h : ExprInLp e 2) : MemLp (evalE e) 2 PE := by
  have : ENNReal.ofReal (((2 : ℚ) : ℝ)) = 2 := by norm_num
  unfold ExprInLp at h
  rwa [this] at h

lemma memLp_of_inLp_one {e : Expr} (h : ExprInLp e 1) : MemLp (evalE e) 1 PE := by
  have : ENNReal.ofReal (((1 : ℚ) : ℝ)) = 1 := by norm_num
  unfold ExprInLp at h
  rwa [this] at h

lemma memLp_regX (xs : List Expr) (p : ENNReal) (hx : ∀ x ∈ xs, MemLp (evalE x) p PE)
    (k : Fin (xs.length + 1)) : MemLp (regX xs k) p PE := by
  refine Fin.cases ?_ (fun k => ?_) k
  · exact memLp_const 1
  · exact hx _ (List.get_mem _ _)

lemma hAI_of_affIndep {xs : List Expr} (h : ExprsAffIndep xs) :
    ∀ δ : Fin (xs.length + 1) → ℝ, lin δ (regX xs) =ᵐ[PE] 0 → δ = 0 := by
  intro δ hδ
  have := h (δ 0) (fun k => δ k.succ) (by
    filter_upwards [hδ] with ω hω
    rw [lin_regX] at hω
    simpa using hω)
  obtain ⟨h0, hd⟩ := this
  funext i
  refine Fin.cases ?_ (fun k => ?_) i
  · simpa using h0
  · simpa using congrFun hd k

-- ---------------------------------------------------------------------------
-- Independence of the error from the regressors
-- ---------------------------------------------------------------------------

/-- Coordinates read by the regressor list. -/
def Tkeys (xs : List Expr) : Finset Key := (xs.flatMap Expr.drawDecls).toFinset

lemma keys_subset_Tkeys {xs : List Expr} {x : Expr} (hx : x ∈ xs) : keys x ⊆ Tkeys xs := by
  intro k hk
  simp only [keys, List.mem_toFinset] at hk
  simp only [Tkeys, List.mem_toFinset, List.mem_flatMap]
  exact ⟨x, hx, hk⟩

lemma regX_congr (xs : List Expr) (k : Fin (xs.length + 1)) {ω ω' : Key → ℝ}
    (h : ∀ i ∈ Tkeys xs, ω i = ω' i) : regX xs k ω = regX xs k ω' := by
  revert k
  intro k
  refine Fin.cases ?_ (fun k => ?_) k
  · rfl
  · exact evalE_congr _ fun i hi => h i (keys_subset_Tkeys (List.get_mem _ _) hi)

lemma lin_congr (xs : List Expr) (δ : Fin (xs.length + 1) → ℝ) {ω ω' : Key → ℝ}
    (h : ∀ i ∈ Tkeys xs, ω i = ω' i) : lin δ (regX xs) ω = lin δ (regX xs) ω' := by
  unfold lin
  exact Finset.sum_congr rfl fun l _ => by rw [regX_congr xs l h]

lemma indep_u_fun (u : Expr) (xs : List Expr)
    (hd : ∀ x ∈ xs, listsDisjoint u.drawIds x.drawIds = true) {β : Type*} [MeasurableSpace β]
    (g : (Key → ℝ) → β) (hg : Measurable g)
    (hgT : ∀ ω ω', (∀ k ∈ Tkeys xs, ω k = ω' k) → g ω = g ω') : IndepFun (evalE u) g PE := by
  refine indepFun_of_disjoint (S := keys u) (T := Tkeys xs) ?_ (measurable_evalE u) hg
    (fun ω ω' h => evalE_congr u h) hgT
  rw [Finset.disjoint_left]
  intro k hk1 hk2
  simp only [Tkeys, List.mem_toFinset, List.mem_flatMap] at hk2
  obtain ⟨x, hx, hkx⟩ := hk2
  exact keys_fst_notMem (hd x hx) k hk1 (by rw [drawIds_eq_map]; exact List.mem_map_of_mem hkx)

lemma indep_eps_lin (u : Expr) (xs : List Expr) (c : ℝ)
    (hd : ∀ x ∈ xs, listsDisjoint u.drawIds x.drawIds = true) (δ : Fin (xs.length + 1) → ℝ) :
    IndepFun (fun ω => evalE u ω - c) (lin δ (regX xs)) PE := by
  have hm : Measurable (lin δ (regX xs)) := measurable_lin (measurable_regX xs)
  have := (indep_u_fun u xs hd (lin δ (regX xs)) hm (fun ω ω' h => lin_congr xs δ h)).comp
    (φ := fun t : ℝ => t - c) (ψ := id) (measurable_id.sub_const c) measurable_id
  exact this

lemma indep_eps_regX (u : Expr) (xs : List Expr) (c : ℝ)
    (hd : ∀ x ∈ xs, listsDisjoint u.drawIds x.drawIds = true) (k : Fin (xs.length + 1)) :
    IndepFun (fun ω => evalE u ω - c) (regX xs k) PE := by
  have := (indep_u_fun u xs hd (regX xs k) (measurable_regX xs k)
    (fun ω ω' h => regX_congr xs k h)).comp
    (φ := fun t : ℝ => t - c) (ψ := id) (measurable_id.sub_const c) measurable_id
  exact this

-- ---------------------------------------------------------------------------
-- Coefficient predicates
-- ---------------------------------------------------------------------------

/-- OLS coefficient `j` is `v`: regressors and response are in `L²` and the normal equations have
a unique solution whose coordinate `j` is `v`. -/
def RegOlsCoef (xs : List Expr) (b0 : ℚ) (b : List ℚ) (u : Expr) (j : ℕ) (v : ℚ) : Prop :=
  (∀ k, MemLp (regX xs k) 2 PE) ∧ MemLp (regY b0 b xs u) 2 PE ∧
    CoefIs id (regX xs) (regY b0 b xs u) PE j (v : ℝ)

/-- The sign score of median regression. -/
noncomputable def sgnR (t : ℝ) : ℝ := if 0 < t then 1 else if t < 0 then -1 else 0

/-- The Huber score `ψ_k(t) = max (-k) (min k t)`. -/
noncomputable def huberPsi (k : ℚ) (t : ℝ) : ℝ := max (-(k : ℝ)) (min (k : ℝ) t)

/-- Median-regression coefficient `j` is `v`: regressors are in `L¹` and the score equations
`E[x̃_k sgn(y - x̃'β)] = 0` have a unique solution whose coordinate `j` is `v`. -/
def RegMedianCoef (xs : List Expr) (b0 : ℚ) (b : List ℚ) (u : Expr) (j : ℕ) (v : ℚ) : Prop :=
  (∀ k, MemLp (regX xs k) 1 PE) ∧ CoefIs sgnR (regX xs) (regY b0 b xs u) PE j (v : ℝ)

/-- Huber-regression coefficient (threshold `k`) `j` is `v`. -/
def RegHuberCoef (k : ℚ) (xs : List Expr) (b0 : ℚ) (b : List ℚ) (u : Expr) (j : ℕ) (v : ℚ) :
    Prop :=
  (∀ i, MemLp (regX xs i) 1 PE) ∧ CoefIs (huberPsi k) (regX xs) (regY b0 b xs u) PE j (v : ℝ)

/-- Named coefficient targets of a vector-regression DGP (the `linearVec` arm of
`DgpNamedCoef`). -/
def DgpRegCoef : DGP → String → ℕ → ℚ → Prop
  | .linearVec _ xs b0 b u, name, j, v =>
      (name = "ols_coef" ∧ RegOlsCoef xs b0 b u j v) ∨
      (name = "median_coef" ∧ RegMedianCoef xs b0 b u j v)
  | _, _, _, _ => False

/-- Huber-regression coefficient targets. -/
def DgpHuberCoef : DGP → ℚ → ℕ → ℚ → Prop
  | .linearVec _ xs b0 b u, k, j, v => RegHuberCoef k xs b0 b u j v
  | _, _, _, _ => False

-- ---------------------------------------------------------------------------
-- Score functions
-- ---------------------------------------------------------------------------

lemma sgnR_mono : Monotone sgnR := by
  intro a b hab
  unfold sgnR
  split_ifs <;> linarith

lemma sgnR_odd (t : ℝ) : sgnR (-t) = -sgnR t := by
  unfold sgnR
  split_ifs <;> first | (exfalso; linarith) | norm_num

lemma sgnR_pos {t : ℝ} (h : 0 < t) : 0 < sgnR t := by
  unfold sgnR; rw [if_pos h]; exact one_pos

lemma sgnR_bdd (t : ℝ) : |sgnR t| ≤ 1 := by
  unfold sgnR
  split_ifs <;> norm_num

lemma huberPsi_mono (k : ℚ) : Monotone (huberPsi k) :=
  fun _ _ h => max_le_max le_rfl (min_le_min le_rfl h)

lemma huberPsi_odd (k : ℚ) (hk : 0 ≤ k) (t : ℝ) : huberPsi k (-t) = -huberPsi k t := by
  have hk' : (0 : ℝ) ≤ k := by exact_mod_cast hk
  unfold huberPsi
  simp only [max_def, min_def]
  split_ifs <;> linarith

lemma huberPsi_pos {k : ℚ} (hk : 0 < k) {t : ℝ} (ht : 0 < t) : 0 < huberPsi k t := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  exact lt_of_lt_of_le (lt_min hk' ht) (le_max_right _ _)

lemma huberPsi_bdd {k : ℚ} (hk : 0 < k) (t : ℝ) : |huberPsi k t| ≤ k := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  exact abs_le.2 ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

-- ---------------------------------------------------------------------------
-- Coordinates of the true coefficient vector
-- ---------------------------------------------------------------------------

lemma betaVec_pos (c0 : ℝ) (b : List ℚ) (K j : ℕ) (hj : j + 1 < K + 1) :
    betaVec c0 b K ⟨j + 1, hj⟩ = ((b.getD j 0 : ℚ) : ℝ) := by
  have : (⟨j + 1, hj⟩ : Fin (K + 1)) = Fin.succ ⟨j, Nat.lt_of_succ_lt_succ hj⟩ := rfl
  rw [this]
  simp [betaVec]

lemma betaVec_zero (c0 : ℝ) (b : List ℚ) (K : ℕ) (hj : 0 < K + 1) :
    betaVec c0 b K ⟨0, hj⟩ = c0 := by
  have : (⟨0, hj⟩ : Fin (K + 1)) = 0 := rfl
  rw [this]
  simp [betaVec]

lemma betaVec_mest (b0 c : ℚ) (b : List ℚ) (K j : ℕ) (hj : j < K + 1) :
    betaVec ((b0 : ℝ) + c) b K ⟨j, hj⟩ = ((mestTrue b0 b c j : ℚ) : ℝ) := by
  cases j with
  | zero => rw [betaVec_zero]; simp [mestTrue]
  | succ j => rw [betaVec_pos]; simp [mestTrue]

-- ---------------------------------------------------------------------------
-- OLS
-- ---------------------------------------------------------------------------

lemma ols_orth (xs : List Expr) (u : Expr) (hu : MemLp (evalE u) 2 PE)
    (hU : ∀ x ∈ xs, ExprUncorr x u) (m : ℝ) (hm : ∫ ω, evalE u ω ∂PE = m)
    (k : Fin (xs.length + 1)) : ∫ ω, regX xs k ω * (evalE u ω - m) ∂PE = 0 := by
  have hui : Integrable (evalE u) PE := hu.integrable (by norm_num)
  refine Fin.cases ?_ (fun k => ?_) k
  · show ∫ ω, (1 : ℝ) * (evalE u ω - m) ∂PE = 0
    simp only [one_mul]
    rw [integral_sub hui (integrable_const m), hm]
    simp
  · obtain ⟨hx2, -, hcov⟩ := hU _ (List.get_mem xs k)
    show ∫ ω, evalE (xs.get k) ω * (evalE u ω - m) ∂PE = 0
    rw [covariance_eq_sub hx2 hu] at hcov
    try simp only [Pi.mul_apply] at hcov
    have hxi : Integrable (evalE (xs.get k)) PE := hx2.integrable (by norm_num)
    have e1 : (fun ω => evalE (xs.get k) ω * (evalE u ω - m)) =
        fun ω => evalE (xs.get k) ω * evalE u ω - m * evalE (xs.get k) ω := by
      funext ω; ring
    have hI1 : Integrable (fun ω => evalE (xs.get k) ω * evalE u ω) PE := hx2.integrable_mul hu
    have hI2 : Integrable (fun ω => m * evalE (xs.get k) ω) PE := hxi.const_mul m
    rw [e1, integral_sub hI1 hI2, integral_const_mul]
    have : ∫ ω, evalE (xs.get k) ω * evalE u ω ∂PE =
        (∫ ω, evalE (xs.get k) ω ∂PE) * ∫ ω, evalE u ω ∂PE := by linarith
    rw [this, hm]; ring

/-- Under the OLS hypotheses the normal equations have the unique root `(b₀ + E u, β)`. -/
theorem ols_roots (n : ℕ) (xs : List Expr) (b0 : ℚ) (b : List ℚ) (u : Expr) (hb : b.length = xs.length)
    (hx : ∀ x ∈ xs, ExprInLp x 2) (hu : ExprInLp u 2) (hai : ExprsAffIndep xs)
    (hU : ∀ x ∈ xs, ExprUncorr x u) (m : ℝ) (hm : ∫ ω, evalE u ω ∂PE = m) :
    (∀ k, MemLp (regX xs k) 2 PE) ∧ MemLp (regY b0 b xs u) 2 PE ∧
      ∀ β, ScoreRoot id (regX xs) (regY b0 b xs u) PE β ↔
        β = betaVec ((b0 : ℝ) + m) b xs.length := by
  have hu2 := memLp_of_inLp_two hu
  have hX : ∀ k, MemLp (regX xs k) 2 PE :=
    memLp_regX xs 2 (fun x hx' => memLp_of_inLp_two (hx x hx'))
  have hε : MemLp (fun ω => evalE u ω - m) 2 PE := hu2.sub (memLp_const m)
  have hy : ∀ ω, regY b0 b xs u ω =
      ∑ l, betaVec ((b0 : ℝ) + m) b xs.length l * regX xs l ω + (evalE u ω - m) :=
    fun ω => regY_eq b0 b xs u hb m ω
  refine ⟨hX, ?_, ols_score_iff (regX xs) (regY b0 b xs u) (fun ω => evalE u ω - m)
    (betaVec ((b0 : ℝ) + m) b xs.length) hX hε (ols_orth xs u hu2 hU m hm) hy
    (hAI_of_affIndep hai)⟩
  have : regY b0 b xs u = fun ω =>
      ∑ l, betaVec ((b0 : ℝ) + m) b xs.length l * regX xs l ω + (evalE u ω - m) := funext hy
  rw [this]
  exact (memLp_finsetSum _ fun l _ => (hX l).const_mul _).add hε

theorem olsCoef_zero_iff (n : ℕ) (xs : List Expr) (b0 : ℚ) (b : List ℚ) (u : Expr) (m v : ℚ)
    (hn : n ≥ 1) (hb : b.length = xs.length) (hx : ∀ x ∈ xs, ExprInLp x 2) (hu : ExprInLp u 2)
    (hai : ExprsAffIndep xs) (hU : ∀ x ∈ xs, ExprUncorr x u) (hm : ExprHasMean u m) :
    DgpRegCoef (.linearVec n xs b0 b u) "ols_coef" 0 v ↔ v = b0 + m := by
  obtain ⟨hX, hY, hroot⟩ := ols_roots n xs b0 b u hb hx hu hai hU m hm.2
  have hcoef := coefIs_iff (ψ := id) (X := regX xs) (y := regY b0 b xs u) (P := PE) _ hroot 0 (v : ℝ)
  constructor
  · rintro (⟨-, -, -, hc⟩ | ⟨h, -⟩)
    · obtain ⟨h0, hv⟩ := hcoef.1 hc
      rw [betaVec_zero] at hv
      have h1 : (v : ℝ) = (b0 : ℝ) + m := hv.symm
      exact_mod_cast h1
    · exact absurd h (by simp)
  · intro h
    refine Or.inl ⟨rfl, hX, hY, hcoef.2 ⟨Nat.succ_pos _, ?_⟩⟩
    rw [betaVec_zero, h]; simp

theorem olsCoef_pos_iff (n : ℕ) (xs : List Expr) (b0 : ℚ) (b : List ℚ) (u : Expr) (j : ℕ) (v : ℚ)
    (hn : n ≥ 1) (hb : b.length = xs.length) (hx : ∀ x ∈ xs, ExprInLp x 2) (hu : ExprInLp u 2)
    (hai : ExprsAffIndep xs) (hU : ∀ x ∈ xs, ExprUncorr x u) (hj1 : 1 ≤ j) (hj : j ≤ xs.length) :
    DgpRegCoef (.linearVec n xs b0 b u) "ols_coef" j v ↔ v = b.getD (j - 1) 0 := by
  have hu2 := memLp_of_inLp_two hu
  obtain ⟨hX, hY, hroot⟩ := ols_roots n xs b0 b u hb hx hu hai hU _ rfl
  have hcoef := coefIs_iff (ψ := id) (X := regX xs) (y := regY b0 b xs u) (P := PE) _ hroot j (v : ℝ)
  obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
  have hjl : j' + 1 < xs.length + 1 := by omega
  have hval : betaVec ((b0 : ℝ) + ∫ ω, evalE u ω ∂PE) b xs.length ⟨j' + 1, hjl⟩ =
      ((b.getD j' 0 : ℚ) : ℝ) := betaVec_pos _ _ _ _ _
  simp only [Nat.add_sub_cancel]
  constructor
  · rintro (⟨-, -, -, hc⟩ | ⟨h, -⟩)
    · obtain ⟨h0, hv⟩ := hcoef.1 hc
      have : betaVec ((b0 : ℝ) + ∫ ω, evalE u ω ∂PE) b xs.length ⟨j' + 1, h0⟩ = _ := hval
      rw [this] at hv
      exact_mod_cast hv.symm
    · exact absurd h (by simp)
  · intro h
    refine Or.inl ⟨rfl, hX, hY, hcoef.2 ⟨hjl, ?_⟩⟩
    rw [hval, h]

/-- Independent `L²` expressions are uncorrelated. -/
theorem uncorr_of_disjoint (x u : Expr) (hx : ExprInLp x 2) (hu : ExprInLp u 2)
    (hd : listsDisjoint x.drawIds u.drawIds = true) : ExprUncorr x u :=
  ⟨memLp_of_inLp_two hx, memLp_of_inLp_two hu,
    (indep_of_disjoint x u hd).covariance_eq_zero (memLp_of_inLp_two hx) (memLp_of_inLp_two hu)⟩

-- ---------------------------------------------------------------------------
-- M-estimation: median and Huber
-- ---------------------------------------------------------------------------

theorem mest_roots (ψ : ℝ → ℝ) (hm : Monotone ψ) (hodd : ∀ t, ψ (-t) = -ψ t)
    (hpos : ∀ t, 0 < t → 0 < ψ t) {B : ℝ} (hB : ∀ t, |ψ t| ≤ B)
    (xs : List Expr) (b0 : ℚ) (b : List ℚ) (u : Expr) (c : ℚ) (hb : b.length = xs.length)
    (hx : ∀ x ∈ xs, ExprInLp x 1) (hai : ExprsAffIndep xs)
    (hd : ∀ x ∈ xs, listsDisjoint u.drawIds x.drawIds = true) (hsym : ExprSymmetric u c)
    (hloc : ExprLocalMass u c) :
    (∀ k, MemLp (regX xs k) 1 PE) ∧
      ∀ β, ScoreRoot ψ (regX xs) (regY b0 b xs u) PE β ↔
        β = betaVec ((b0 : ℝ) + c) b xs.length := by
  have hX1 : ∀ k, MemLp (regX xs k) 1 PE :=
    memLp_regX xs 1 (fun x hx' => memLp_of_inLp_one (hx x hx'))
  refine ⟨hX1, ?_⟩
  have hy : ∀ ω, regY b0 b xs u ω =
      ∑ l, betaVec ((b0 : ℝ) + c) b xs.length l * regX xs l ω + (evalE u ω - c) :=
    fun ω => regY_eq b0 b xs u hb c ω
  have hsym' : PE.map (fun ω => evalE u ω - (c : ℝ)) =
      PE.map (fun ω => -(evalE u ω - (c : ℝ))) := by
    have : (fun ω => -(evalE u ω - (c : ℝ))) = fun ω => (c : ℝ) - evalE u ω :=
      funext fun ω => neg_sub _ _
    rw [this]; exact hsym
  exact mest_score_iff hm hodd hpos hB (regX xs) (regY b0 b xs u) (fun ω => evalE u ω - c)
    (betaVec ((b0 : ℝ) + c) b xs.length) (measurable_regX xs)
    (fun k => (hX1 k).integrable le_rfl) ((measurable_evalE u).sub_const _) hsym'
    (fun w hw => hloc w hw) (indep_eps_regX u xs c hd) (indep_eps_lin u xs c hd) hy
    (hAI_of_affIndep hai)

theorem medianCoef_iff (n : ℕ) (xs : List Expr) (b0 : ℚ) (b : List ℚ) (u : Expr) (c : ℚ) (j : ℕ)
    (v : ℚ) (hn : n ≥ 1) (hb : b.length = xs.length) (hx : ∀ x ∈ xs, ExprInLp x 1)
    (hai : ExprsAffIndep xs) (hd : ∀ x ∈ xs, listsDisjoint u.drawIds x.drawIds = true)
    (hsym : ExprSymmetric u c) (hloc : ExprLocalMass u c) (hj : j ≤ xs.length) :
    DgpRegCoef (.linearVec n xs b0 b u) "median_coef" j v ↔ v = mestTrue b0 b c j := by
  obtain ⟨hX1, hroot⟩ := mest_roots sgnR sgnR_mono sgnR_odd (fun t ht => sgnR_pos ht)
    (fun t => sgnR_bdd t) xs b0 b u c hb hx hai hd hsym hloc
  have hcoef := coefIs_iff (ψ := sgnR) (X := regX xs) (y := regY b0 b xs u) (P := PE) _ hroot j
    (v : ℝ)
  have hjl : j < xs.length + 1 := Nat.lt_succ_of_le hj
  have hval := betaVec_mest b0 c b xs.length j hjl
  constructor
  · rintro (⟨h, -⟩ | ⟨-, -, hc⟩)
    · exact absurd h (by simp)
    · obtain ⟨h0, hv⟩ := hcoef.1 hc
      have : betaVec ((b0 : ℝ) + c) b xs.length ⟨j, h0⟩ = _ := hval
      rw [this] at hv
      exact_mod_cast hv.symm
  · intro h
    exact Or.inr ⟨rfl, hX1, hcoef.2 ⟨hjl, by rw [hval, h]⟩⟩

theorem huberCoef_iff (n : ℕ) (xs : List Expr) (b0 : ℚ) (b : List ℚ) (u : Expr) (c k : ℚ)
    (j : ℕ) (v : ℚ) (hn : n ≥ 1) (hb : b.length = xs.length) (hk : 0 < k)
    (hx : ∀ x ∈ xs, ExprInLp x 1) (hai : ExprsAffIndep xs)
    (hd : ∀ x ∈ xs, listsDisjoint u.drawIds x.drawIds = true) (hsym : ExprSymmetric u c)
    (hloc : ExprLocalMass u c) (hj : j ≤ xs.length) :
    DgpHuberCoef (.linearVec n xs b0 b u) k j v ↔ v = mestTrue b0 b c j := by
  obtain ⟨hX1, hroot⟩ := mest_roots (huberPsi k) (huberPsi_mono k) (huberPsi_odd k hk.le)
    (fun t ht => huberPsi_pos hk ht) (B := k) (huberPsi_bdd hk) xs b0 b u c hb hx hai hd hsym hloc
  have hcoef := coefIs_iff (ψ := huberPsi k) (X := regX xs) (y := regY b0 b xs u) (P := PE) _ hroot
    j (v : ℝ)
  have hjl : j < xs.length + 1 := Nat.lt_succ_of_le hj
  have hval := betaVec_mest b0 c b xs.length j hjl
  constructor
  · rintro ⟨-, hc⟩
    obtain ⟨h0, hv⟩ := hcoef.1 hc
    have : betaVec ((b0 : ℝ) + c) b xs.length ⟨j, h0⟩ = _ := hval
    rw [this] at hv
    exact_mod_cast hv.symm
  · intro h
    exact ⟨hX1, hcoef.2 ⟨hjl, by rw [hval, h]⟩⟩

-- ---------------------------------------------------------------------------
-- Refutation: no coefficient beyond `K`; singular designs
-- ---------------------------------------------------------------------------

lemma coefIs_lt {Ω : Type*} [MeasurableSpace Ω] {N : ℕ} {ψ : ℝ → ℝ} {X : Fin N → Ω → ℝ}
    {y : Ω → ℝ} {P : Measure Ω} {j : ℕ} {v : ℝ} (h : CoefIs ψ X y P j v) : j < N := by
  obtain ⟨_, _, _, hj, _⟩ := h
  exact hj

lemma not_coefIs_of_dep {Ω : Type*} [MeasurableSpace Ω] {N : ℕ} (ψ : ℝ → ℝ)
    (X : Fin N → Ω → ℝ) (y : Ω → ℝ) (P : Measure Ω) (j : ℕ) (v : ℝ) (δ : Fin N → ℝ)
    (hδ : δ ≠ 0) (hz : ∀ ω, lin δ X ω = 0) : ¬ CoefIs ψ X y P j v := by
  rintro ⟨β, hβ, huniq, -⟩
  have hres : ∀ ω, y ω - ∑ l, (β + δ) l * X l ω = y ω - ∑ l, β l * X l ω := by
    intro ω
    have := hz ω
    simp only [lin] at this
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, this, add_zero]
  have hroot : ScoreRoot ψ X y P (β + δ) := by
    intro k
    simp only [hres]
    exact hβ k
  have := huniq _ hroot
  exact hδ (by simpa using this)

/-- A singular regressor list gives a nontrivial exact linear dependency among `(1, x)`. -/
lemma exists_dep_of_singular (xs : List Expr) (h : regSingular xs = true) :
    ∃ δ : Fin (xs.length + 1) → ℝ, δ ≠ 0 ∧ ∀ ω, lin δ (regX xs) ω = 0 := by
  classical
  simp only [regSingular, List.any_eq_true, List.mem_range, Bool.or_eq_true] at h
  obtain ⟨i, hi, hc | hd⟩ := h
  · -- a constant regressor
    obtain ⟨c, hcv⟩ := Option.isSome_iff_exists.1 hc
    set i0 : Fin xs.length := ⟨i, hi⟩ with hi0
    have hget : xs.getD i (.const 0) = xs.get i0 := by simp [i0, hi]
    rw [hget] at hcv
    have hconst : ∀ e : Expr, ∀ c : ℚ, e.constVal = some c → ∀ ω, evalE e ω = c := by
      intro e
      induction e with
      | const c' => intro c h ω; simp only [Expr.constVal, Option.some.injEq] at h; subst h; rfl
      | scale k e ih =>
        intro c h ω
        simp only [Expr.constVal] at h
        split at h
        · rename_i hk
          obtain rfl := Option.some.inj h
          have : k = 0 := beq_iff_eq.1 hk
          subst this; simp [evalE]
        · cases hm : e.constVal with
          | none => simp [hm] at h
          | some c' =>
            simp only [hm, Option.map_some, Option.some.injEq] at h
            subst h
            simp only [evalE, ih c' hm ω]; push_cast; ring
      | add e1 e2 ih1 ih2 =>
        intro c h ω
        simp only [Expr.constVal] at h
        cases hm1 : e1.constVal with
        | none => simp [hm1] at h
        | some a =>
          cases hm2 : e2.constVal with
          | none => simp [hm1, hm2] at h
          | some b =>
            simp only [hm1, hm2, Option.some.injEq] at h
            subst h
            simp only [evalE, ih1 a hm1 ω, ih2 b hm2 ω]; push_cast; ring
      | mul e1 e2 ih1 ih2 =>
        intro c h ω
        simp only [Expr.constVal] at h
        cases hm1 : e1.constVal with
        | none => simp [hm1] at h
        | some a =>
          cases hm2 : e2.constVal with
          | none => simp [hm1, hm2] at h
          | some b =>
            simp only [hm1, hm2, Option.some.injEq] at h
            subst h
            simp only [evalE, ih1 a hm1 ω, ih2 b hm2 ω]; push_cast; ring
      | _ => intro c h ω; simp [Expr.constVal] at h
    refine ⟨Fin.cases (motive := fun _ => ℝ) (c : ℝ) (fun k => if k = i0 then -1 else 0), ?_, ?_⟩
    · intro h0
      have := congrFun h0 i0.succ
      simp at this
    · intro ω
      rw [lin_regX]
      simp only [Fin.cases_zero, Fin.cases_succ]
      have : ∑ k : Fin xs.length, (if k = i0 then (-1 : ℝ) else 0) * evalE (xs.get k) ω =
          -evalE (xs.get i0) ω := by
        rw [Finset.sum_eq_single i0]
        · simp
        · intro k _ hk; simp [hk]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [this, hconst _ c hcv ω]; ring
  · -- two identical regressors
    obtain ⟨i', hi', heq⟩ := hd
    have hi'' : i' < i := hi'
    have hi2 : i' < xs.length := by omega
    set i0 : Fin xs.length := ⟨i, hi⟩ with hi0
    set i1 : Fin xs.length := ⟨i', hi2⟩ with hi1
    have hne : i0 ≠ i1 := by
      intro h; have := congrArg Fin.val h; simp [i0, i1] at this; omega
    have heq' : xs.get i0 = xs.get i1 := by
      have := beq_iff_eq.1 heq
      simpa [i0, i1, hi, hi2] using this
    refine ⟨Fin.cases (motive := fun _ => ℝ) 0
      (fun k => if k = i0 then 1 else if k = i1 then -1 else 0), ?_, ?_⟩
    · intro h0
      have := congrFun h0 i0.succ
      simp at this
    · intro ω
      rw [lin_regX]
      simp only [Fin.cases_zero, Fin.cases_succ]
      have hterm : ∀ k : Fin xs.length,
          (if k = i0 then (1 : ℝ) else if k = i1 then -1 else 0) * evalE (xs.get k) ω =
            (if k = i0 then evalE (xs.get k) ω else 0) -
              (if k = i1 then evalE (xs.get k) ω else 0) := by
        intro k
        by_cases h0 : k = i0
        · subst h0; simp [hne]
        · by_cases h1 : k = i1 <;> simp [h0, h1, hne, hne.symm]
      simp only [hterm, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
      rw [heq']; ring

theorem not_namedCoef_linearVec_gt (n : ℕ) (xs : List Expr) (b0 : ℚ) (b : List ℚ) (u : Expr)
    (name : String) (j : ℕ) (v : ℚ) (h : xs.length < j) :
    ¬ DgpRegCoef (.linearVec n xs b0 b u) name j v := by
  rintro (⟨_, -, -, hc⟩ | ⟨_, -, hc⟩)
  · have := coefIs_lt hc; omega
  · have := coefIs_lt hc; omega

theorem not_huberCoef_linearVec_gt (n : ℕ) (xs : List Expr) (b0 : ℚ) (b : List ℚ) (u : Expr)
    (k : ℚ) (j : ℕ) (v : ℚ) (h : xs.length < j) : ¬ DgpHuberCoef (.linearVec n xs b0 b u) k j v := by
  rintro ⟨-, hc⟩
  have := coefIs_lt hc; omega

theorem not_namedCoef_linearVec_singular (n : ℕ) (xs : List Expr) (b0 : ℚ) (b : List ℚ) (u : Expr)
    (name : String) (j : ℕ) (v : ℚ) (h : regSingular xs = true) :
    ¬ DgpRegCoef (.linearVec n xs b0 b u) name j v := by
  obtain ⟨δ, hδ, hz⟩ := exists_dep_of_singular xs h
  rintro (⟨_, -, -, hc⟩ | ⟨_, -, hc⟩)
  · exact not_coefIs_of_dep _ _ _ _ _ _ δ hδ hz hc
  · exact not_coefIs_of_dep _ _ _ _ _ _ δ hδ hz hc

lemma memLp_linComb {p : ENNReal} : ∀ (b : List ℚ) (xs : List Expr),
    (∀ x ∈ xs, MemLp (evalE x) p PE) → MemLp (evalE (linComb b xs)) p PE
  | c :: cs, x :: xs, h =>
    ((h x (by simp)).const_mul (c : ℝ)).add (memLp_linComb cs xs fun y hy => h y (by simp [hy]))
  | [], _, _ => memLp_const _
  | _ :: _, [], _ => memLp_const _

lemma inLp_of_memLp_two {e : Expr} (h : MemLp (evalE e) 2 PE) : ExprInLp e 2 := by
  have : ENNReal.ofReal (((2 : ℚ) : ℝ)) = 2 := by norm_num
  unfold ExprInLp
  rwa [this]

lemma inLp_of_memLp_one {e : Expr} (h : MemLp (evalE e) 1 PE) : ExprInLp e 1 := by
  have : ENNReal.ofReal (((1 : ℚ) : ℝ)) = 1 := by norm_num
  unfold ExprInLp
  rwa [this]

lemma memLp_of_regX {xs : List Expr} {p : ENNReal} (h : ∀ k, MemLp (regX xs k) p PE) :
    ∀ x ∈ xs, MemLp (evalE x) p PE := by
  intro x hx
  obtain ⟨k, rfl⟩ := List.get_of_mem hx
  exact h k.succ

/-- The error is the response minus an `L²` combination of the regressors. -/
theorem inLp_of_olsCoef (n : ℕ) (xs : List Expr) (b0 : ℚ) (b : List ℚ) (u : Expr) (j : ℕ) (v : ℚ)
    (h : DgpRegCoef (.linearVec n xs b0 b u) "ols_coef" j v) : ∀ e ∈ u :: xs, ExprInLp e 2 := by
  rcases h with ⟨_, hX, hY, _⟩ | ⟨hname, _⟩
  · have hx := memLp_of_regX hX
    have hu : MemLp (evalE u) 2 PE := by
      have := (hY.sub (memLp_const (b0 : ℝ))).sub (memLp_linComb b xs hx)
      refine this.ae_eq (Filter.Eventually.of_forall fun ω => ?_)
      simp [regY, linVecY, evalE]
    intro e he
    rcases List.mem_cons.1 he with rfl | he
    · exact inLp_of_memLp_two hu
    · exact inLp_of_memLp_two (hx e he)
  · simp at hname

theorem inLp_of_medianCoef (n : ℕ) (xs : List Expr) (b0 : ℚ) (b : List ℚ) (u : Expr) (j : ℕ)
    (v : ℚ) (h : DgpRegCoef (.linearVec n xs b0 b u) "median_coef" j v) :
    ∀ x ∈ xs, ExprInLp x 1 := by
  rcases h with ⟨hname, _⟩ | ⟨_, hX, _⟩
  · simp at hname
  · exact fun x hx => inLp_of_memLp_one (memLp_of_regX hX x hx)

theorem inLp_of_huberCoef (n : ℕ) (xs : List Expr) (b0 : ℚ) (b : List ℚ) (u : Expr) (k : ℚ)
    (j : ℕ) (v : ℚ) (h : DgpHuberCoef (.linearVec n xs b0 b u) k j v) : ∀ x ∈ xs, ExprInLp x 1 :=
  fun x hx => inLp_of_memLp_one (memLp_of_regX h.1 x hx)

theorem not_huberCoef_linearVec_singular (n : ℕ) (xs : List Expr) (b0 : ℚ) (b : List ℚ)
    (u : Expr) (k : ℚ) (j : ℕ) (v : ℚ) (h : regSingular xs = true) :
    ¬ DgpHuberCoef (.linearVec n xs b0 b u) k j v := by
  obtain ⟨δ, hδ, hz⟩ := exists_dep_of_singular xs h
  rintro ⟨-, hc⟩
  exact not_coefIs_of_dep _ _ _ _ _ _ δ hδ hz hc

-- ---------------------------------------------------------------------------
-- Row structure
-- ---------------------------------------------------------------------------

theorem linearVec_exchangeable (n : ℕ) (xs : List Expr) (b0 : ℚ) (b : List ℚ) (u : Expr)
    (_ : n ≥ 1) (_ : xs.all Expr.wellFormed = true) (_ : u.wellFormed = true) :
    DgpRowExchangeableX (.linearVec n xs b0 b u) :=
  Or.inr (Or.inl ⟨n, xs ++ [linVecY b0 b xs u], rfl, fun σ =>
    exchangeable_of_rows (N := n) (fun _ => vecF (xs ++ [linVecY b0 b xs u]))
      (fun _ => measurable_vecF _) (PE.map (vecF (xs ++ [linVecY b0 b xs u])))
      (fun _ => rfl) σ⟩)

theorem linearVec_clusterIndep (n minG : ℕ) (xs : List Expr) (b0 : ℚ) (b : List ℚ) (u : Expr)
    (hn : n ≥ minG) (_ : xs.all Expr.wellFormed = true) (_ : u.wellFormed = true) :
    DgpClusterIndepX (.linearVec n xs b0 b u) minG :=
  Or.inr (Or.inl ⟨n, xs ++ [linVecY b0 b xs u], rfl, hn,
    iIndepFun_rows (N := n) (fun _ => vecF (xs ++ [linVecY b0 b xs u]))
      (fun _ => measurable_vecF _)⟩)

end DGPType.Model
