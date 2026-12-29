import DGPType.Checker

/-! Executable sampling compiler. No Mathlib dependency in the command-line binary. -/

namespace DGPType.Sampling

inductive Access where
  | broadcast | gather | direct

/-- A vector element is addressed by (cluster, slot). Slot zero is shared;
    positive slots are independent row elements in cluster-major order. -/
def Access.index : Access → Nat → Nat → Nat × Nat
  | .broadcast, _, _ => (0, 0)
  | .gather, g, _ => (g, 0)
  | .direct, g, j => (g, j + 1)

structure Plan where
  sizes : List Nat
  draws : List (String × Dist)
  access : (String × Dist) → Access
  x : Expr
  y : Expr

/-- Keep the first occurrence of a draw in evaluation order, including across outputs. -/
def compile (D : Model.Design) : Plan where
  sizes := D.sizes
  draws := (D.x.drawDecls ++ D.y.drawDecls).eraseDups
  access := fun k =>
    if k.1 ∈ D.globalIds then .broadcast
    else if k.1 ∈ D.clusterIds then .gather
    else .direct
  x := D.x
  y := D.y

end DGPType.Sampling
