import DGPType.Soundness

/-!
# DGPType.Model.Basic

Concrete denotation of the canonical AST on infinite products of the primitive laws
(`MeasureTheory.Measure.infinitePi`).

* **Expression level.** One independent coordinate per draw key `(id, d)` under `PE`;
  `evalE e` is the pointwise value of `e`. Expressions with disjoint draw IDs read disjoint
  coordinates and are therefore independent.
* **DGP level.** One coordinate per `(cluster g, slot s, key)` under `PD`. Slot `0` of cluster
  `g` holds its cluster-level draws, slot `j + 1` the row-level draws of its row `j`, and global
  draws live in cluster `0`, slot `0`. The row `(g, j)` reads its draws through the injective
  reindexing `Design.slot g j`, so every row has expression-level law `PE` (`map_env`).
-/

open MeasureTheory ProbabilityTheory

namespace DGPType.Model

/-- A draw key: the draw ID together with its declared marginal. -/
abbrev Key := String × Dist

/-- Marginal of a key: the Mathlib law of a well-formed primitive and a point mass otherwise.
Ill-formed draws never reach a verdict, since `check` answers `invalidInput` first. -/
noncomputable def pLaw (d : Dist) : Measure ℝ :=
  if d.wellFormed then d.law else Measure.dirac 0

instance isProbabilityMeasure_pLaw (d : Dist) : IsProbabilityMeasure (pLaw d) := by
  unfold pLaw
  split_ifs with h
  · exact Dist.isProbabilityMeasure_law d h
  · infer_instance

lemma pLaw_of_wellFormed {d : Dist} (h : d.wellFormed = true) : pLaw d = d.law := by
  simp [pLaw, h]

/-- Expression-level probability space: independent coordinates, one per draw key. -/
noncomputable def PE : Measure (Key → ℝ) := Measure.infinitePi fun k : Key => pLaw k.2

instance : IsProbabilityMeasure PE := by unfold PE; infer_instance

/-- Pointwise denotation of an expression. -/
noncomputable def evalE : Expr → (Key → ℝ) → ℝ
  | .draw id d, ω => ω (id, d)
  | .const c, _ => c
  | .add e1 e2, ω => evalE e1 ω + evalE e2 ω
  | .scale c e, ω => c * evalE e ω
  | .mul e1 e2, ω => evalE e1 ω * evalE e2 ω
  | .logistic e, ω => Real.sigmoid (evalE e ω)
  | .clip e a b, ω => max (a : ℝ) (min (b : ℝ) (evalE e ω))
  | .tanh e, ω => Real.tanh (evalE e ω)
  | .exp e, ω => Real.exp (evalE e ω)
  | .sqrtScale c e, ω => Real.sqrt c * evalE e ω
  | .abs e, ω => |evalE e ω|
  | .ncdf e, ω => (gaussianReal 0 1 (Set.Iic (evalE e ω))).toReal
  | .sin e, ω => Real.sin (evalE e ω)
  | .ind e c, ω => if evalE e ω > (c : ℝ) then 1 else 0
  | .center e, ω => evalE e ω - ∫ ω', evalE e ω' ∂PE

lemma measurable_ncdf : Measurable (fun x : ℝ => (gaussianReal 0 1 (Set.Iic x)).toReal) :=
  Monotone.measurable fun _ _ h =>
    ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (Set.Iic_subset_Iic.mpr h))

lemma measurable_evalE (e : Expr) : Measurable (evalE e) := by
  induction e with
  | draw id d => exact measurable_pi_apply (id, d)
  | const c => exact measurable_const
  | add e1 e2 ih1 ih2 => exact ih1.add ih2
  | scale c e ih => exact ih.const_mul _
  | mul e1 e2 ih1 ih2 => exact ih1.mul ih2
  | logistic e ih => exact (continuous_sigmoid).measurable.comp ih
  | clip e a b ih => exact measurable_const.max (measurable_const.min ih)
  | tanh e ih =>
    have hc : Continuous Real.tanh := by
      have : Real.tanh = fun x => Real.sinh x / Real.cosh x := by
        funext x; exact Real.tanh_eq_sinh_div_cosh x
      rw [this]
      exact Real.continuous_sinh.div Real.continuous_cosh (fun x => (Real.cosh_pos x).ne')
    exact hc.measurable.comp ih
  | exp e ih => exact Real.continuous_exp.measurable.comp ih
  | sqrtScale c e ih => exact ih.const_mul _
  | abs e ih => exact continuous_abs.measurable.comp ih
  | ncdf e ih => exact measurable_ncdf.comp ih
  | sin e ih => exact Real.continuous_sin.measurable.comp ih
  | ind e c ih =>
    exact Measurable.ite (measurableSet_lt measurable_const ih) measurable_const measurable_const
  | center e ih => exact ih.sub measurable_const

/-- The law of one draw coordinate is the primitive marginal of its key. -/
lemma map_eval_PE (k : Key) : PE.map (fun ω => ω k) = pLaw k.2 := by
  exact Measure.infinitePi_map_eval (fun k : Key => pLaw k.2) k

/-- Keys read by an expression. -/
def keys (e : Expr) : Finset Key := e.drawDecls.toFinset

lemma evalE_congr (e : Expr) {ω ω' : Key → ℝ} (h : ∀ k ∈ keys e, ω k = ω' k) :
    evalE e ω = evalE e ω' := by
  induction e with
  | draw id d => exact h (id, d) (by simp [keys, Expr.drawDecls])
  | const c => rfl
  | add e1 e2 ih1 ih2 =>
    simp only [evalE]
    rw [ih1 (fun k hk => h k (by simp [keys, Expr.drawDecls, List.toFinset_append] at hk ⊢; tauto)),
      ih2 (fun k hk => h k (by simp [keys, Expr.drawDecls, List.toFinset_append] at hk ⊢; tauto))]
  | scale c e ih =>
    simp only [evalE]
    rw [ih (fun k hk => h k (by simpa [keys, Expr.drawDecls] using hk))]
  | mul e1 e2 ih1 ih2 =>
    simp only [evalE]
    rw [ih1 (fun k hk => h k (by simp [keys, Expr.drawDecls, List.toFinset_append] at hk ⊢; tauto)),
      ih2 (fun k hk => h k (by simp [keys, Expr.drawDecls, List.toFinset_append] at hk ⊢; tauto))]
  | logistic e ih =>
    simp only [evalE]
    rw [ih (fun k hk => h k (by simpa [keys, Expr.drawDecls] using hk))]
  | clip e a b ih =>
    simp only [evalE]
    rw [ih (fun k hk => h k (by simpa [keys, Expr.drawDecls] using hk))]
  | tanh e ih =>
    simp only [evalE]
    rw [ih (fun k hk => h k (by simpa [keys, Expr.drawDecls] using hk))]
  | exp e ih =>
    simp only [evalE]
    rw [ih (fun k hk => h k (by simpa [keys, Expr.drawDecls] using hk))]
  | sqrtScale c e ih =>
    simp only [evalE]
    rw [ih (fun k hk => h k (by simpa [keys, Expr.drawDecls] using hk))]
  | abs e ih =>
    simp only [evalE]
    rw [ih (fun k hk => h k (by simpa [keys, Expr.drawDecls] using hk))]
  | ncdf e ih =>
    simp only [evalE]
    rw [ih (fun k hk => h k (by simpa [keys, Expr.drawDecls] using hk))]
  | sin e ih =>
    simp only [evalE]
    rw [ih (fun k hk => h k (by simpa [keys, Expr.drawDecls] using hk))]
  | ind e c ih =>
    simp only [evalE]
    rw [ih (fun k hk => h k (by simpa [keys, Expr.drawDecls] using hk))]
  | center e ih =>
    simp only [evalE]
    rw [ih (fun k hk => h k (by simpa [keys, Expr.drawDecls] using hk))]

lemma drawIdsAcc_eq (e : Expr) : ∀ acc, e.drawIdsAcc acc = e.drawDecls.map Prod.fst ++ acc := by
  induction e with
  | draw id d => intro acc; simp [Expr.drawIdsAcc, Expr.drawDecls]
  | const c => intro acc; simp [Expr.drawIdsAcc, Expr.drawDecls]
  | add e1 e2 ih1 ih2 => intro acc; simp [Expr.drawIdsAcc, Expr.drawDecls, ih1, ih2]
  | scale c e ih => intro acc; simpa [Expr.drawIdsAcc, Expr.drawDecls] using ih acc
  | mul e1 e2 ih1 ih2 => intro acc; simp [Expr.drawIdsAcc, Expr.drawDecls, ih1, ih2]
  | logistic e ih => intro acc; simpa [Expr.drawIdsAcc, Expr.drawDecls] using ih acc
  | clip e a b ih => intro acc; simpa [Expr.drawIdsAcc, Expr.drawDecls] using ih acc
  | tanh e ih => intro acc; simpa [Expr.drawIdsAcc, Expr.drawDecls] using ih acc
  | exp e ih => intro acc; simpa [Expr.drawIdsAcc, Expr.drawDecls] using ih acc
  | sqrtScale c e ih => intro acc; simpa [Expr.drawIdsAcc, Expr.drawDecls] using ih acc
  | abs e ih => intro acc; simpa [Expr.drawIdsAcc, Expr.drawDecls] using ih acc
  | ncdf e ih => intro acc; simpa [Expr.drawIdsAcc, Expr.drawDecls] using ih acc
  | sin e ih => intro acc; simpa [Expr.drawIdsAcc, Expr.drawDecls] using ih acc
  | ind e c ih => intro acc; simpa [Expr.drawIdsAcc, Expr.drawDecls] using ih acc
  | center e ih => intro acc; simpa [Expr.drawIdsAcc, Expr.drawDecls] using ih acc

lemma drawIds_eq_map (e : Expr) : e.drawIds = e.drawDecls.map Prod.fst := by
  simpa [Expr.drawIds] using drawIdsAcc_eq e []

/-- Every key read by `e` has an ID outside `xs` when the draw IDs are disjoint from `xs`. -/
lemma keys_fst_notMem {e : Expr} {xs : List String} (h : listsDisjoint e.drawIds xs = true) :
    ∀ k ∈ keys e, k.1 ∉ xs := by
  intro k hk
  have hk' : k ∈ e.drawDecls := by simpa [keys] using hk
  have h1 : k.1 ∈ e.drawIds := by
    rw [drawIds_eq_map]; exact List.mem_map_of_mem hk'
  simp only [listsDisjoint, List.all_eq_true, Bool.not_eq_true'] at h
  simpa using h _ h1

/-- Functions of disjoint finite sets of coordinates are independent under `PE`. -/
lemma indepFun_of_disjoint {β γ : Type*} [MeasurableSpace β] [MeasurableSpace γ]
    {f : (Key → ℝ) → β} {g : (Key → ℝ) → γ} {S T : Finset Key} (hST : Disjoint S T)
    (hf : Measurable f) (hg : Measurable g)
    (hfS : ∀ ω ω', (∀ k ∈ S, ω k = ω' k) → f ω = f ω')
    (hgT : ∀ ω ω', (∀ k ∈ T, ω k = ω' k) → g ω = g ω') :
    IndepFun f g PE := by
  classical
  have hI : iIndepFun (fun (k : Key) (ω : Key → ℝ) => ω k) PE :=
    iIndepFun_infinitePi (P := fun k : Key => pLaw k.2) (X := fun _ x => x)
      (fun _ => measurable_id)
  have h := hI.indepFun_finset S T hST (fun i => measurable_pi_apply i)
  have extm : ∀ U : Finset Key, Measurable
      (fun (x : U → ℝ) (k : Key) => if h : k ∈ U then x ⟨k, h⟩ else 0) := by
    intro U
    refine Measurable.of_eval (fun k => ?_)
    by_cases hk : k ∈ U
    · simp only [hk, dite_true]; exact measurable_pi_apply _
    · simp only [hk, dite_false]; exact measurable_const
  have hf' : f = (f ∘ fun (x : S → ℝ) (k : Key) => if h : k ∈ S then x ⟨k, h⟩ else 0) ∘
      (fun ω (i : S) => ω i) := by
    funext ω
    simp only [Function.comp]
    apply hfS
    intro k hk
    simp [hk]
  have hg' : g = (g ∘ fun (x : T → ℝ) (k : Key) => if h : k ∈ T then x ⟨k, h⟩ else 0) ∘
      (fun ω (i : T) => ω i) := by
    funext ω
    simp only [Function.comp]
    apply hgT
    intro k hk
    simp [hk]
  rw [hf', hg']
  exact h.comp (hf.comp (extm S)) (hg.comp (extm T))

/-- Expressions with disjoint draw IDs are independent. -/
lemma indepFun_evalE {e1 e2 : Expr} (h : listsDisjoint e1.drawIds e2.drawIds = true) :
    IndepFun (evalE e1) (evalE e2) PE := by
  refine indepFun_of_disjoint (S := keys e1) (T := keys e2) ?_ (measurable_evalE e1)
    (measurable_evalE e2) (fun ω ω' hω => evalE_congr e1 hω)
    (fun ω ω' hω => evalE_congr e2 hω)
  rw [Finset.disjoint_left]
  intro k hk1 hk2
  have h2 := keys_fst_notMem h k hk1
  have h3 : k.1 ∈ e2.drawIds := by
    have hk' : k ∈ e2.drawDecls := by simpa [keys] using hk2
    rw [drawIds_eq_map]; exact List.mem_map_of_mem hk'
  exact h2 h3

/-- A real random variable independent of itself is almost surely constant. -/
lemma ae_eq_const_of_indepFun_self {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → ℝ} (hX : Measurable X) (h : IndepFun X X μ) :
    ∃ c, ∀ᵐ ω ∂μ, X ω = c := by
  have hZm : Measurable fun ω => Real.arctan (X ω) := Real.continuous_arctan.measurable.comp hX
  have hZi : IndepFun (fun ω => Real.arctan (X ω)) (fun ω => Real.arctan (X ω)) μ :=
    h.comp Real.continuous_arctan.measurable Real.continuous_arctan.measurable
  have hZL : MemLp (fun ω => Real.arctan (X ω)) 2 μ := by
    refine MemLp.of_bound hZm.aestronglyMeasurable (Real.pi / 2) (ae_of_all _ fun ω => ?_)
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨(Real.neg_pi_div_two_lt_arctan _).le, (Real.arctan_lt_pi_div_two _).le⟩
  have hcov := hZi.covariance_eq_zero hZL hZL
  rw [covariance_self hZm.aemeasurable] at hcov
  have hae := ae_eq_integral_of_variance_eq_zero hZL hcov
  refine ⟨Real.tan (μ[fun ω => Real.arctan (X ω)]), ?_⟩
  filter_upwards [hae] with ω hω
  rw [← hω, Real.tan_arctan]

-- ---------------------------------------------------------------------------
-- Expression-level semantic predicates
-- ---------------------------------------------------------------------------

def ExprSupport (e : Expr) (i : Interval) : Prop := ∀ᵐ ω ∂PE, i.Contains (evalE e ω)

def ExprBounded (e : Expr) : Prop := MemLp (evalE e) ⊤ PE

def ExprInLp (e : Expr) (p : ℚ) : Prop := MemLp (evalE e) (ENNReal.ofReal (p : ℝ)) PE

def ExprHasMean (e : Expr) (m : ℚ) : Prop :=
  Integrable (evalE e) PE ∧ ∫ ω, evalE e ω ∂PE = m

def ExprNonDegenerate (e : Expr) : Prop := ∀ c : ℝ, ¬ ∀ᵐ ω ∂PE, evalE e ω = c

def ExprIndep (e1 e2 : Expr) : Prop := IndepFun (evalE e1) (evalE e2) PE

/-- Values of a list of expressions as a sequence (`0` past its end). -/
noncomputable def evalV (es : List Expr) (ω : Key → ℝ) : ℕ → ℝ :=
  fun i => evalE (es.getD i (.const 0)) ω

lemma measurable_evalV (es : List Expr) : Measurable (evalV es) :=
  Measurable.of_eval fun i => measurable_evalE _

/-- Joint law of `(C, A, B)` for the vectors of expressions `cs`, `as`, `bs`. -/
noncomputable def jointCAB (as bs cs : List Expr) : Measure ((ℕ → ℝ) × (ℕ → ℝ) × (ℕ → ℝ)) :=
  PE.map fun ω => (evalV cs ω, evalV as ω, evalV bs ω)

instance (as bs cs : List Expr) : IsProbabilityMeasure (jointCAB as bs cs) := by
  unfold jointCAB; infer_instance

/-- `A ⊥ B | C`: Mathlib's conditional independence of the `A` and `B` coordinates given the `C`
coordinate under the joint law of `(C, A, B)`. -/
def ExprCondIndep (as bs cs : List Expr) : Prop :=
  (fun p : (ℕ → ℝ) × (ℕ → ℝ) × (ℕ → ℝ) => p.2.1) ⟂ᵢ[Prod.fst, measurable_fst; jointCAB as bs cs]
    (fun p => p.2.2)

/-- `E[e | C] = m` a.s.: `e` is integrable and its conditional expectation given the σ-algebra
generated by the values `C` of `cs` is the constant `m`. -/
def ExprMeanIndep (e : Expr) (cs : List Expr) (m : ℚ) : Prop :=
  Integrable (evalE e) PE ∧
    PE[evalE e | MeasurableSpace.comap (evalV cs) inferInstance] =ᵐ[PE] fun _ => (m : ℝ)

/-- `x` and `u` are square-integrable and uncorrelated. Both moment conditions are part of the
predicate: Mathlib's `covariance` is junk (`0`) outside `L¹`, so `cov = 0` alone is not
additive in `u` (e.g. for Cauchy `x`). -/
def ExprUncorr (x u : Expr) : Prop :=
  MemLp (evalE x) 2 PE ∧ MemLp (evalE u) 2 PE ∧ cov[evalE x, evalE u; PE] = 0

/-- `x, u ∈ L²` and `Cov(x, u)` is positive (`up = true`) or negative (`up = false`). -/
def ExprCovSign (up : Bool) (x u : Expr) : Prop :=
  MemLp (evalE x) 2 PE ∧ MemLp (evalE u) 2 PE ∧
    if up then 0 < cov[evalE x, evalE u; PE] else cov[evalE x, evalE u; PE] < 0

/-- Both tails `(-∞, -M)` and `(M, +∞)` have strictly positive probability under `PE`. -/
def ExprFullSupport (e : Expr) : Prop :=
  ∀ M : ℝ, 0 < PE {ω | evalE e ω < -M} ∧ 0 < PE {ω | M < evalE e ω}

/-- `exp(t · evalE e)` is integrable under `PE` for every `t : ℝ`. -/
def ExprExpAllLp (e : Expr) : Prop :=
  ∀ t : ℝ, Integrable (fun ω => Real.exp (t * evalE e ω)) PE

/-- Law of `evalE e` is symmetric about 0 (`X =_d -X`). -/
def ExprSymZero (e : Expr) : Prop :=
  PE.map (evalE e) = PE.map (fun ω => -evalE e ω)

-- ---------------------------------------------------------------------------
-- DGP level: designs, rows and clusters
-- ---------------------------------------------------------------------------

/-- DGP-level sample space: coordinates `(cluster, slot, key)`. -/
abbrev Ω := ℕ × ℕ × Key → ℝ

/-- DGP-level probability space: independent coordinates with the marginal of their key. -/
noncomputable def PD : Measure Ω := Measure.infinitePi fun i : ℕ × ℕ × Key => pLaw i.2.2.2

instance : IsProbabilityMeasure PD := by unfold PD; infer_instance

/-- Coordinate read by row `j` of cluster `g` for key `k`. -/
def Design.slot (D : Design) (g j : ℕ) (k : Key) : ℕ × ℕ × Key :=
  if k.1 ∈ D.globalIds then (0, 0, k)
  else if k.1 ∈ D.clusterIds then (g, 0, k)
  else (g, j + 1, k)

/-- Draw environment of row `j` of cluster `g`. -/
def Design.env (D : Design) (g j : ℕ) (ω : Ω) : Key → ℝ := fun k => ω (D.slot g j k)

/-- Observables `(x, y)` of row `j` of cluster `g`. -/
noncomputable def Design.rowVal (D : Design) (g j : ℕ) (ω : Ω) : ℝ × ℝ :=
  (evalE D.x (D.env g j ω), evalE D.y (D.env g j ω))

private lemma slot_snd (D : Design) (g j : ℕ) (k : Key) : (D.slot g j k).2.2 = k := by
  unfold Design.slot
  split_ifs <;> rfl

lemma measurable_env (D : Design) (g j : ℕ) : Measurable (D.env g j) := by
  exact Measurable.of_eval (fun k => measurable_pi_apply _)

/-- Every row has the expression-level law (`slot g j` is injective and preserves keys). -/
lemma map_env (D : Design) (g j : ℕ) : PD.map (D.env g j) = PE := by
  have hinj : Function.Injective (D.slot g j) := by
    intro a b hab
    have := congrArg (fun p => p.2.2) hab
    simpa [slot_snd] using this
  have hm := Measure.map_infinitePi_infinitePi_of_inj
    (P := fun i : ℕ × ℕ × Key => pLaw i.2.2.2) hinj
  have e : (fun k : Key => pLaw (D.slot g j k).2.2.2) = fun k : Key => pLaw k.2 := by
    funext k; rw [slot_snd]
  unfold PD PE
  rw [e] at hm
  exact hm

/-- Rows of a design: cluster `g` and row index `j < sizes[g]`. -/
abbrev Design.Row (D : Design) : Type := Σ g : Fin D.sizes.length, Fin (D.sizes.get g)

-- ---------------------------------------------------------------------------
-- DGP-level semantic predicates
-- ---------------------------------------------------------------------------

/-- The joint law of all rows is invariant under every permutation of the rows. -/
def DgpRowExchangeable (q : DGP) : Prop :=
  ∃ D, q.design = some D ∧ ∀ σ : Equiv.Perm D.Row,
    PD.map (fun ω (r : D.Row) => D.rowVal (σ r).1 (σ r).2 ω) =
      PD.map (fun ω (r : D.Row) => D.rowVal r.1 r.2 ω)

/-- At least `minG` clusters, and the row vectors of different clusters are mutually
independent. -/
def DgpClusterIndep (q : DGP) (minG : ℕ) : Prop :=
  ∃ D, q.design = some D ∧ minG ≤ D.sizes.length ∧
    iIndepFun (fun (g : Fin D.sizes.length) (ω : Ω) (j : Fin (D.sizes.get g)) =>
      D.rowVal g j ω) PD

/-- `v` is the population OLS slope of `Y` on `X`: `Cov(X, Y) = v · Var(X)` with `Var(X) ≠ 0`. -/
def OlsSlopeIs (X Y : Ω → ℝ) (v : ℝ) : Prop :=
  MemLp X 2 PD ∧ MemLp Y 2 PD ∧ variance X PD ≠ 0 ∧ cov[X, Y; PD] = v * variance X PD

/-- Context draw of a tabular bandit: `C ~ Categorical(q)` on the values `0, …, C - 1`. -/
def banditCtxKey (q : List ℚ) : Key := ("bandit.ctx", .categorical q)

/-- Action draw of context `c`: `A_c ~ Categorical(mu[c])`, one independent coordinate per
context. The realised action is the coordinate of the realised context. -/
def banditActKey (mu : List (List ℚ)) (c : ℕ) : Key :=
  (Bandit.actId c, .categorical (mu.getD c []))

/-- Importance weight `π(a | c) / μ(a | c) · m[c][a]` (`0` when `μ(a | c) = 0`). -/
noncomputable def banditWeight (mu pi m : List (List ℚ)) (c a : ℕ) : ℝ :=
  ((Bandit.entry pi c a : ℚ) : ℝ) / ((Bandit.entry mu c a : ℚ) : ℝ) *
    ((Bandit.entry m c a : ℚ) : ℝ)

/-- IPW reward of one round: with `C` the realised context and `A` the action drawn in it,
`π(A | C) / μ(A | C) · m[C][A]`. -/
noncomputable def banditIpw (q : List ℚ) (mu pi m : List (List ℚ)) (ω : Key → ℝ) : ℝ :=
  banditWeight mu pi m ⌊ω (banditCtxKey q)⌋₊ ⌊ω (banditActKey mu ⌊ω (banditCtxKey q)⌋₊)⌋₊

/-- `η`-overlap of the logging policy: `0 < η` and `η ≤ μ(a | c)` for every supported context
`c < C` (`q_c > 0`) and every action `a < K`. -/
def BanditOverlap (q : List ℚ) (mu : List (List ℚ)) (η : ℝ) : Prop :=
  0 < η ∧ ∀ c, c < q.length → (0 : ℝ) < ((q.getD c 0 : ℚ) : ℝ) →
    ∀ a, a < (mu.getD c []).length → η ≤ ((Bandit.entry mu c a : ℚ) : ℝ)

/-- Softmax class probability `p_k = exp(η_k) / (1 + Σ_j exp(η_j))` with baseline `η_0 = 0`. -/
noncomputable def softmaxProb (etas : List Expr) (k : ℕ) (ω : Key → ℝ) : ℝ :=
  let denom : ℝ := (1 : ℝ) + (etas.map (fun e => Real.exp (evalE e ω))).sum
  match k with
  | 0 => (1 : ℝ) / denom
  | k + 1 => match etas[k]? with
    | some e => Real.exp (evalE e ω) / denom
    | none => 0

/-- Uniform `η`-overlap of all `K = etas.length + 1` softmax class probabilities. -/
def MultinomialOverlap (etas : List Expr) (eta : ℝ) : Prop :=
  0 < eta ∧ ∀ k ≤ etas.length, ∀ᵐ ω ∂PE, eta ≤ softmaxProb etas k ω

/-- Causal `L^2`-stationarity of an AR(1) time series (`|phi| < 1` and `eps ∈ L^2`). -/
def DgpStationary : DGP → Prop
  | .ar1 _ phi eps => |(phi : ℝ)| < 1 ∧ ExprInLp eps 2
  | _ => False

/-- Non-informative censoring in a Cox PH design: `C ⊥ T | X` for the censoring time `C` and the
event time `T = coxEventTime` (so `T | X ~ Exp(exp η)`), `C ≥ 0` a.s., and a bounded log-hazard. -/
def DgpIndepCensoring : DGP → Prop
  | .survivalCox _ xs beta0 beta eC =>
      ExprCondIndep [eC] [coxEventTime beta0 beta xs] xs ∧ (∀ᵐ ω ∂PE, 0 ≤ evalE eC ω) ∧
      ExprBounded (linPredExpr beta0 beta xs)
  | _ => False

/-- Positive, integrable likelihood-ratio weight `w(X) > 0, w ∈ L^1` (weighted exchangeability). -/
def DgpWeightedExchangeable : DGP → Prop
  | .weightedCovShift _ _ eW => (∀ᵐ ω ∂PE, 0 < evalE eW ω) ∧ ExprInLp eW 1
  | _ => False

/-- The `overlap η` contract: holds for a tabular bandit or multinomial logit with `η`-overlap. -/
def DgpOverlap : DGP → ℚ → Prop
  | .bandit _ q mu _ _, eta => BanditOverlap q mu (eta : ℝ)
  | .multinomialLogit _ _ etas, eta => MultinomialOverlap etas (eta : ℝ)
  | _, _ => False

/-- Named estimands:
    - `"ols_slope"`: population OLS slope of `y` on `x` in every row;
    - `"ate"`: uniform overlap `∃ η > 0, P(η ≤ e(X) ≤ 1 - η) = 1` jointly with
      mean potential-outcome contrast `E[Y(1) - Y(0)] = v`;
    - `"mean_diff"`: two-sample mean contrast `E[e1 - e2] = v`;
    - `"glm_slope"`: well-specified GLM slope `v = beta1` with bounded linear predictor `eEta`;
    - `"policy_value"`: uniform logging-policy overlap jointly with target policy value `E[eReward] = v`. -/
def DgpNamedTarget (q : DGP) (name : String) (v : ℚ) : Prop :=
  (name = "ols_slope" ∧ ∃ D, q.design = some D ∧
    ∀ g j : ℕ, OlsSlopeIs (fun ω => (D.rowVal g j ω).1) (fun ω => (D.rowVal g j ω).2) v) ∨
  (name = "ate" ∧ ∃ n eX eProp eY0 eY1, q = .potentialOutcomes n eX eProp eY0 eY1 ∧
    (∃ η : ℝ, 0 < η ∧ ∀ᵐ ω ∂PE, η ≤ evalE eProp ω ∧ evalE eProp ω ≤ 1 - η) ∧
    ExprHasMean (.add eY1 (.scale (-1) eY0)) v) ∨
  (name = "mean_diff" ∧ ∃ n1 n2 e1 e2, q = .twoSample n1 n2 e1 e2 ∧
    ExprInLp e1 1 ∧ ExprInLp e2 1 ∧
    (∫ ω, evalE e1 ω ∂PE) - (∫ ω, evalE e2 ω ∂PE) = (v : ℝ)) ∨
  (name = "glm_slope" ∧ ∃ n eX eEta b1, q = .glm n eX eEta b1 ∧
    v = b1 ∧ ExprBounded eEta) ∨
  (name = "policy_value" ∧ ∃ n eProp eReward, q = .banditOPE n eProp eReward ∧
    (∃ η : ℝ, 0 < η ∧ ∀ᵐ ω ∂PE, η ≤ evalE eProp ω ∧ evalE eProp ω ≤ 1 - η) ∧
    ExprHasMean eReward v) ∨
  (name = "mean" ∧ ∃ n e, q = .iid n e ∧ ExprHasMean e v)
  ∨
  (name = "policy_value" ∧ ∃ n qs mu pi m, q = .bandit n qs mu pi m ∧
    (∃ η : ℝ, BanditOverlap qs mu η) ∧ ∫ ω, banditIpw qs mu pi m ω ∂PE = (v : ℝ))

end DGPType.Model
