import DGPType.Sampling
import DGPType.Model.Basic

/-! Correctness of the vector sampling plan, with ideal primitives and real arithmetic. -/

open MeasureTheory

namespace DGPType.Sampling
open Model

abbrev Plan.Row (p : Plan) := Σ g : Fin p.sizes.length, Fin (p.sizes.get g)

def Plan.address (p : Plan) (r : p.Row) (k : Key) : ℕ × ℕ × Key :=
  let ij := (p.access k).index r.1 r.2
  (ij.1, ij.2, k)

/-- Only distinct, referenced cells are sampled. Shared reads use the same cell. -/
abbrev Plan.Cell (p : Plan) :=
  ↥(Set.range fun i : p.Row × ↥p.draws.toFinset => p.address i.1 i.2.val)

instance (p : Plan) : Finite p.Cell := (Set.finite_range
  (fun i : p.Row × ↥p.draws.toFinset => p.address i.1 i.2.val)).to_subtype

/-- The finite product law: one independent random value per vector element. -/
noncomputable def Plan.bank (p : Plan) : Measure (p.Cell → ℝ) :=
  Measure.infinitePi fun i : p.Cell => pLaw i.val.2.2.2

/-- Values outside the manifest are immaterial: `evalE_congr` below proves they are never read. -/
def Plan.readCell (p : Plan) (r : p.Row) (k : Key) (z : p.Cell → ℝ) : ℝ :=
  if h : k ∈ p.draws.toFinset then z ⟨p.address r k, ⟨(r, ⟨k, h⟩), rfl⟩⟩ else 0

noncomputable def Plan.execute (p : Plan) (z : p.Cell → ℝ) (r : p.Row) : ℝ × ℝ :=
  let env := fun k => p.readCell r k z
  (evalE p.x env, evalE p.y env)

private lemma measurable_execute (p : Plan) : Measurable p.execute := by
  apply Measurable.of_eval
  intro r
  have he : Measurable (fun z k => p.readCell r k z) := by
    apply Measurable.of_eval
    intro k
    unfold Plan.readCell
    split_ifs
    · exact measurable_pi_apply _
    · exact measurable_const
  exact ((measurable_evalE p.x).comp he).prodMk ((measurable_evalE p.y).comp he)

theorem address_eq_slot (D : Design) (r : D.Row) (k : Key) :
    (compile D).address r k = D.slot r.1 r.2 k := by
  simp only [Plan.address, compile, Design.slot]
  split_ifs <;> rfl

/-- Coupling: restricting the canonical random environment to the sampled vectors
    gives identical observables simultaneously at every row, not just equal marginals. -/
theorem execute_restrict (D : Design) (ω : Ω) (r : D.Row) :
    (compile D).execute (fun i => ω i.val) r = D.rowVal r.1 r.2 ω := by
  have read (k : Key) (hk : k ∈ (compile D).draws.toFinset) :
      (compile D).readCell r k (fun i => ω i.val) = D.env r.1 r.2 ω k := by
    unfold Plan.readCell
    rw [dite_eq_left hk]
    exact congrArg ω (address_eq_slot D r k)
  apply Prod.ext
  · apply evalE_congr D.x
    intro k hk
    apply read
    simp [compile, keys] at hk ⊢
    exact Or.inl hk
  · apply evalE_congr D.y
    intro k hk
    apply read
    simp [compile, keys] at hk ⊢
    exact Or.inr hk

/-- The entire sampled dataset has the canonical joint law, for every row design. -/
theorem compile_joint_law (D : Design) :
    (compile D).bank.map (compile D).execute =
      PD.map (fun ω (r : D.Row) => D.rowVal r.1 r.2 ω) := by
  let project := fun (ω : Ω) (i : (compile D).Cell) => ω i.val
  have hi : Function.Injective (fun i : (compile D).Cell => i.val) := Subtype.val_injective
  have hp : PD.map project = (compile D).bank :=
    Measure.map_infinitePi_infinitePi_of_inj (P := fun i : ℕ × ℕ × Key => pLaw i.2.2.2) hi
  have hm : Measurable project := Measurable.of_eval fun _ => measurable_pi_apply _
  rw [← hp, Measure.map_map (measurable_execute _) hm]
  exact congrArg (fun f => PD.map f) (funext fun ω => funext fun r => execute_restrict D ω r)

end DGPType.Sampling
