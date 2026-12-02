import DGPType.Model.DGPLaws
import DGPType.Model.ExprLaws

/-!
# DGPType.Model.Tier3Laws

Concrete Mathlib proofs for the four Tier 3 statistical DGP families:
1. Stationary AR(1) time series (`ar1`, `stationary`)
2. Right-censored Cox proportional-hazards survival (`survivalCox`, `indepCensoring`)
3. Multinomial logistic models (`multinomialLogit`, `overlap`)
4. Covariate-shift weighted exchangeability (`weightedCovShift`, `weightedExchangeable`)
-/

open MeasureTheory ProbabilityTheory

namespace DGPType.Model

-- ---------------------------------------------------------------------------
-- 1. Stationary AR(1) time series
-- ---------------------------------------------------------------------------

theorem stationary_ar1 (n : ℕ) (phi : ℚ) (eps : Expr)
    (h1 : -1 < phi) (h2 : phi < 1) (hlp : ExprInLp eps 2) :
    DgpStationary (.ar1 n phi eps) := by
  refine ⟨?_, hlp⟩
  rw [abs_lt]
  exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩

theorem not_stationary_ar1_unitRoot (n : ℕ) (phi : ℚ) (eps : Expr)
    (h : ¬ (-1 < phi ∧ phi < 1)) : ¬ DgpStationary (.ar1 n phi eps) := by
  intro ⟨habs, _⟩
  rw [abs_lt] at habs
  exact h ⟨by exact_mod_cast habs.1, by exact_mod_cast habs.2⟩

theorem not_stationary_ar1_notL2 (n : ℕ) (phi : ℚ) (eps : Expr)
    (h : ¬ ExprInLp eps 2) : ¬ DgpStationary (.ar1 n phi eps) :=
  fun ⟨_, hlp⟩ => h hlp

-- ---------------------------------------------------------------------------
-- 3. Right-censored Cox proportional-hazards survival
-- ---------------------------------------------------------------------------

theorem indepCensoring_survivalCox (n : ℕ) (xs : List Expr) (b0 : ℚ) (b : List ℚ) (eC : Expr)
    (hci : ExprCondIndep [eC] [coxEventTime b0 b xs] xs)
    (hsupp : ExprSupport eC eC.support) (hnn : eC.isNonnegSupport = true)
    (hbd : ExprBounded (linPredExpr b0 b xs)) :
    DgpIndepCensoring (.survivalCox n xs b0 b eC) := by
  refine ⟨hci, ?_, hbd⟩
  unfold Expr.isNonnegSupport at hnn
  cases hlo : eC.support.lo with
  | negInf => simp [hlo] at hnn
  | posInf => simp [hlo] at hnn
  | fin a =>
    simp only [hlo, Bool.and_eq_true, decide_eq_true_eq] at hnn
    have ha : (0 : ℝ) ≤ (a : ℝ) := by exact_mod_cast hnn.2
    filter_upwards [hsupp] with ω hω
    have h1 := hω.1
    rw [hlo] at h1
    exact ha.trans h1

theorem not_indepCensoring_survivalCox_unbounded (n : ℕ) (xs : List Expr) (b0 : ℚ) (b : List ℚ)
    (eC : Expr) (h : ¬ ExprBounded (linPredExpr b0 b xs)) :
    ¬ DgpIndepCensoring (.survivalCox n xs b0 b eC) :=
  fun ⟨_, _, hbd⟩ => h hbd

-- ---------------------------------------------------------------------------
-- 4. Weighted exchangeability under covariate shift
-- ---------------------------------------------------------------------------

theorem weightedExchangeable_covShift (n : ℕ) (eX eW : Expr)
    (hsupp : ExprSupport eW eW.support) (hpos : eW.isStrictlyPositive = true)
    (hlp : ExprInLp eW 1) :
    DgpWeightedExchangeable (.weightedCovShift n eX eW) := by
  refine ⟨?_, hlp⟩
  by_cases hexp : ∃ e1, eW = .exp e1
  · rcases hexp with ⟨e1, rfl⟩
    exact ae_of_all _ fun ω => Real.exp_pos _
  · have hpos' : (match eW.support.lo with
        | .fin a => eW.wellFormed && decide (0 < a)
        | _ => false) = true := by
      cases eW with
      | exp e1 => exact absurd ⟨e1, rfl⟩ hexp
      | _ => exact hpos
    cases hlo : eW.support.lo with
    | negInf => simp [hlo] at hpos'
    | posInf => simp [hlo] at hpos'
    | fin a =>
      simp only [hlo, Bool.and_eq_true, decide_eq_true_eq] at hpos'
      have ha : (0 : ℝ) < (a : ℝ) := by exact_mod_cast hpos'.2
      filter_upwards [hsupp] with ω hω
      have h1 := hω.1
      rw [hlo] at h1
      exact lt_of_lt_of_le ha h1

theorem not_weightedExchangeable_covShift_notL1 (n : ℕ) (eX eW : Expr)
    (h : ¬ ExprInLp eW 1) : ¬ DgpWeightedExchangeable (.weightedCovShift n eX eW) :=
  fun ⟨_, hlp⟩ => h hlp

-- ---------------------------------------------------------------------------
-- 5. Multinomial logistic overlap (certification & full-support refutation)
-- ---------------------------------------------------------------------------

private lemma etasFiniteRange_sound :
    ∀ (etas : List Expr) (lo hi : ℚ),
      etasFiniteRange etas = some (lo, hi) →
      (∀ e ∈ etas, ExprSupport e e.support) →
      lo ≤ 0 ∧ 0 ≤ hi ∧
      ∀ᵐ ω ∂PE, ∀ e ∈ etas, (lo : ℝ) ≤ evalE e ω ∧ evalE e ω ≤ (hi : ℝ) := by
  intro etas
  induction etas with
  | nil =>
    intro lo hi h _
    simp only [etasFiniteRange, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    exact ⟨le_rfl, le_rfl, ae_of_all _ fun _ _ hm => by cases hm⟩
  | cons e rest ih =>
    intro lo hi h hsupp
    simp only [etasFiniteRange] at h
    cases hs : e.support with
    | mk slo shi =>
      cases slo with
      | negInf => simp [hs] at h
      | posInf => simp [hs] at h
      | fin a =>
        cases shi with
        | negInf => simp [hs] at h
        | posInf => simp [hs] at h
        | fin b =>
          cases hrest : etasFiniteRange rest with
          | none => simp [hs, hrest] at h
          | some p =>
            rcases p with ⟨rlo, rhi⟩
            simp only [hs, hrest] at h
            by_cases hab : a ≤ b
            · simp only [hab, ite_true, Option.some.injEq, Prod.mk.injEq] at h
              rcases h with ⟨rfl, rfl⟩
              have ⟨hrlo, hrhi, hae⟩ := ih rlo rhi hrest (fun x hx => hsupp x (List.mem_cons_of_mem _ hx))
              have he := hsupp e List.mem_cons_self
              have hlo_le : (if a < rlo then a else rlo) ≤ 0 := by
                split_ifs <;> linarith
              have hhi_ge : 0 ≤ (if b > rhi then b else rhi) := by
                split_ifs <;> linarith
              refine ⟨hlo_le, hhi_ge, ?_⟩
              filter_upwards [he, hae] with ω hωe hωr x hx
              rcases List.mem_cons.mp hx with rfl | hx'
              · rw [hs] at hωe
                have h1 : (a : ℝ) ≤ evalE x ω := hωe.1
                have h2 : evalE x ω ≤ (b : ℝ) := hωe.2
                constructor
                · split_ifs with hlt
                  · exact h1
                  · have : (rlo : ℝ) ≤ a := by exact_mod_cast (not_lt.mp hlt)
                    exact this.trans h1
                · split_ifs with hgt
                  · exact h2
                  · have : (b : ℝ) ≤ rhi := by exact_mod_cast (not_lt.mp hgt)
                    exact h2.trans this
              · have ⟨h1, h2⟩ := hωr x hx'
                constructor
                · split_ifs with hlt
                  · have : (a : ℝ) ≤ rlo := by exact_mod_cast hlt.le
                    exact this.trans h1
                  · exact h1
                · split_ifs with hgt
                  · have : (rhi : ℝ) ≤ b := by exact_mod_cast hgt.le
                    exact h2.trans this
                  · exact h2
            · simp [hab] at h

private lemma list_sum_exp_le {etas : List Expr} {hi : ℝ} {ω : Key → ℝ}
    (h : ∀ e ∈ etas, evalE e ω ≤ hi) :
    (etas.map (fun e => Real.exp (evalE e ω))).sum ≤ (etas.length : ℝ) * Real.exp hi := by
  induction etas with
  | nil => simp
  | cons e rest ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    have h1 : Real.exp (evalE e ω) ≤ Real.exp hi := Real.exp_le_exp.2 (h e List.mem_cons_self)
    have h2 := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    linarith

private lemma exp_le_three_pow_ceilAbs' (r : ℚ) :
    Real.exp (r : ℝ) ≤ ((3 ^ ceilAbs r : ℕ) : ℝ) := by
  have h1 : |(r : ℝ)| ≤ (ceilAbs r : ℝ) := by
    unfold ceilAbs
    set absR : ℚ := if r < 0 then -r else r
    have habs : (absR : ℝ) = |(r : ℝ)| := by
      unfold absR; split_ifs with hlt
      · have : (r : ℝ) < 0 := by exact_mod_cast hlt
        rw [abs_of_neg this]; push_cast; rfl
      · have : (0 : ℝ) ≤ r := by exact_mod_cast (not_lt.mp hlt)
        rw [abs_of_nonneg this]
    rw [← habs]
    have hnn : 0 ≤ absR := by
      unfold absR; split_ifs with hlt <;> linarith
    have hnum : (absR : ℝ) = (absR.num.natAbs : ℝ) / (absR.den : ℝ) := by
      have hnonneg : 0 ≤ absR.num := Rat.num_nonneg.2 hnn
      rw [Rat.cast_def]
      congr 1
      have : (absR.num : ℝ) = ((absR.num.toNat : ℕ) : ℝ) := by
        exact_mod_cast (Int.toNat_of_nonneg hnonneg).symm
      rw [this]
      have hna : absR.num.natAbs = absR.num.toNat := by omega
      rw [hna]
    rw [hnum]
    have hd : (0 : ℝ) < (absR.den : ℝ) := by exact_mod_cast absR.pos
    rw [div_le_iff₀ hd]
    have hnat : absR.num.natAbs ≤ ((absR.num.natAbs + absR.den - 1) / absR.den) * absR.den := by
      have hpos : 0 < absR.den := absR.pos
      have hdm := Nat.div_add_mod (absR.num.natAbs + absR.den - 1) absR.den
      have hmod := Nat.mod_lt (absR.num.natAbs + absR.den - 1) hpos
      rw [mul_comm]
      omega
    exact_mod_cast hnat
  have h2 : (r : ℝ) ≤ (ceilAbs r : ℝ) := (le_abs_self _).trans h1
  calc Real.exp (r : ℝ) ≤ Real.exp (ceilAbs r : ℝ) := Real.exp_le_exp.2 h2
    _ = (Real.exp 1) ^ (ceilAbs r) := by rw [← Real.exp_nat_mul, mul_one]
    _ ≤ (3 : ℝ) ^ (ceilAbs r) :=
      pow_le_pow_left₀ (Real.exp_pos 1).le (Real.exp_one_lt_d9.le.trans (by norm_num)) _
    _ = ((3 ^ ceilAbs r : ℕ) : ℝ) := by push_cast; rfl

theorem overlap_multinomialLogit (n : ℕ) (xs etas : List Expr) (eta lo : ℚ)
    (hpos : 0 < eta) (hsupp : ∀ e ∈ etas, ExprSupport e e.support)
    (hml : multinomialOverlapLo etas = some lo) (hle : eta ≤ lo) :
    DgpOverlap (.multinomialLogit n xs etas) eta := by
  unfold multinomialOverlapLo at hml
  cases hfr : etasFiniteRange etas with
  | none => simp [hfr] at hml
  | some p =>
    rcases p with ⟨rlo, rhi⟩
    simp only [hfr, Option.some.injEq] at hml
    have ⟨hrlo0, hrhi0, hae⟩ := etasFiniteRange_sound etas rlo rhi hfr hsupp
    refine ⟨by exact_mod_cast hpos, fun k hk => ?_⟩
    filter_upwards [hae] with ω hω
    have hK_pos : (0 : ℝ) < (etas.length + 1 : ℕ) := by positivity
    have hden_pos : 0 < (1 : ℝ) + (etas.map (fun e => Real.exp (evalE e ω))).sum := by
      have hsum_nn : 0 ≤ (etas.map (fun e => Real.exp (evalE e ω))).sum :=
        List.sum_nonneg (by intro y hy; rw [List.mem_map] at hy; rcases hy with ⟨e, _, rfl⟩; exact (Real.exp_pos _).le)
      linarith
    have hden_le : (1 : ℝ) + (etas.map (fun e => Real.exp (evalE e ω))).sum ≤
        ((etas.length + 1 : ℕ) : ℝ) * Real.exp (rhi : ℝ) := by
      have h1 : (1 : ℝ) ≤ Real.exp (rhi : ℝ) := by
        rw [← Real.exp_zero]; exact Real.exp_le_exp.2 (by exact_mod_cast hrhi0)
      have h2 := list_sum_exp_le (hi := (rhi : ℝ)) (fun e he => (hω e he).2)
      push_cast; linarith
    have hfrac : Real.exp (rlo : ℝ) / (((etas.length + 1 : ℕ) : ℝ) * Real.exp (rhi : ℝ)) ≤
        softmaxProb etas k ω := by
      unfold softmaxProb
      have hdiv1 : Real.exp (rlo : ℝ) / (((etas.length + 1 : ℕ) : ℝ) * Real.exp (rhi : ℝ)) ≤
          Real.exp (rlo : ℝ) / ((1 : ℝ) + (etas.map (fun e => Real.exp (evalE e ω))).sum) :=
        div_le_div_of_nonneg_left (Real.exp_pos _).le hden_pos hden_le
      cases k with
      | zero =>
        have hnum : Real.exp (rlo : ℝ) ≤ (1 : ℝ) := by
          rw [← Real.exp_zero]; exact Real.exp_le_exp.2 (by exact_mod_cast hrlo0)
        exact hdiv1.trans (div_le_div_of_nonneg_right hnum hden_pos.le)
      | succ k' =>
        have hk' : k' < etas.length := by omega
        simp only [List.getElem?_eq_getElem hk']
        have hnum : Real.exp (rlo : ℝ) ≤ Real.exp (evalE etas[k'] ω) :=
          Real.exp_le_exp.2 (hω _ (List.getElem_mem hk')).1
        exact hdiv1.trans (div_le_div_of_nonneg_right hnum hden_pos.le)
    have hlo_le : (lo : ℝ) ≤ Real.exp (rlo : ℝ) / (((etas.length + 1 : ℕ) : ℝ) * Real.exp (rhi : ℝ)) := by
      rw [← hml]
      have hexp_diff : Real.exp ((rhi - rlo : ℚ) : ℝ) ≤ ((3 ^ ceilAbs (rhi - rlo) : ℕ) : ℝ) :=
        exp_le_three_pow_ceilAbs' (rhi - rlo)
      have hratio : Real.exp (rlo : ℝ) / (((etas.length + 1 : ℕ) : ℝ) * Real.exp (rhi : ℝ)) =
          1 / (((etas.length + 1 : ℕ) : ℝ) * Real.exp ((rhi - rlo : ℚ) : ℝ)) := by
        push_cast
        rw [Real.exp_sub]
        field_simp [(Real.exp_pos _).ne', hK_pos.ne']
      rw [hratio]
      have hcast : ((1 / ((etas.length + 1 : ℕ) * (3 ^ ceilAbs (rhi - rlo) : ℕ) : ℚ) : ℚ) : ℝ) =
          1 / (((etas.length + 1 : ℕ) : ℝ) * ((3 ^ ceilAbs (rhi - rlo) : ℕ) : ℝ)) := by
        push_cast; rfl
      rw [hcast]
      exact one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_left hexp_diff hK_pos.le)
    exact (by exact_mod_cast hle : (eta : ℝ) ≤ lo).trans (hlo_le.trans hfrac)

theorem not_overlap_multinomialLogit_nonpos (n : ℕ) (xs etas : List Expr) (eta : ℚ)
    (h : ¬ (0 < eta)) : ¬ DgpOverlap (.multinomialLogit n xs etas) eta := by
  intro ⟨hpos, _⟩
  exact h (by exact_mod_cast hpos)

theorem not_overlap_multinomialLogit_fullSupport (n : ℕ) (xs : List Expr) (e1 : Expr) (eta : ℚ)
    (hpos : 0 < eta) (hfs : ExprFullSupport e1) :
    ¬ DgpOverlap (.multinomialLogit n xs [e1]) eta := by
  intro ⟨_, hall⟩
  have h0 := hall 0 (by simp)
  have hetaR : (0 : ℝ) < (eta : ℝ) := by exact_mod_cast hpos
  set M : ℝ := Real.log (1 / (eta : ℝ)) + 1
  have hnull : PE {ω | M < evalE e1 ω} = 0 := by
    rw [measure_eq_zero_iff_ae_notMem]
    filter_upwards [h0] with ω hω hgt
    simp only [softmaxProb, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hω
    have hexp : 1 / (eta : ℝ) < Real.exp (evalE e1 ω) := by
      have hlog : Real.log (1 / (eta : ℝ)) < evalE e1 ω := by linarith
      have := Real.exp_lt_exp.2 hlog
      rwa [Real.exp_log (by positivity)] at this
    have hden : 1 / (eta : ℝ) < 1 + Real.exp (evalE e1 ω) := by linarith
    have hlt : 1 / (1 + Real.exp (evalE e1 ω)) < (eta : ℝ) := by
      have h1 := one_div_lt_one_div_of_lt (by positivity) hden
      simpa using h1
    linarith
  exact (hfs M).2.ne' hnull

end DGPType.Model
