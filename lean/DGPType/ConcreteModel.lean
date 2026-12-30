import DGPType.Checker

/-!
# DGPType.ConcreteModel

A concrete, zero-axiom-parameter probability model (no `S : ProbSemantics`
argument) for Negative Test #1: `ConstantBroadcast G m (Bernoulli (1/2))`.

On the concrete sample space `Ω = Bool` with uniform probability `P(A) = (#{ω | A ω}) / 2`,
the broadcast dataset `rows(ω)(i) = ω` is proved:
1. **Row-exchangeable** under every permutation `π : Fin (G * m) → Fin (G * m)`;
2. **NOT cluster-independent** for any `G ≥ 2, m ≥ 1`, because
   `P(X_{0,0} = true ∧ X_{1,0} = true) = 1/2 ≠ 1/4 = P(X_{0,0} = true) · P(X_{1,0} = true)`.

Both concrete theorems connect directly to `DGPType.check` with no `S` parameter.
-/

namespace DGPType.Concrete

/-- Exact numerator of `P(A) = count(A) / 2` on the uniform fair-coin space `Ω = Bool`. -/
def fairCoinCount (A : Bool → Bool) : Nat :=
  (if A false then 1 else 0) + (if A true then 1 else 0)

/-- Concrete broadcast dataset: one coin `ω : Bool` copied to all `G * m` rows. -/
def constBroadcastRows (G m : Nat) (ω : Bool) : Fin (G * m) → Bool :=
  fun _ => ω

/-- Concrete row-exchangeability: every permutation `π` leaves the exact probability
    `P(E) = fairCoinCount(E) / 2` of every event `E` unchanged. -/
def IsRowExchangeable (G m : Nat) (X : Bool → Fin (G * m) → Bool) : Prop :=
  ∀ (π : Fin (G * m) → Fin (G * m)) (E : (Fin (G * m) → Bool) → Bool),
    fairCoinCount (fun ω => E (fun i => X ω (π i))) = fairCoinCount (fun ω => E (X ω))

/-- Concrete cluster independence (necessary condition): cluster 0 row 0 and cluster 1 row 0
    must factorize on `(true, true)`, i.e. `P(A ∧ B) = P(A) · P(B) ⇔ 2 · count(A ∧ B) = count(A) · count(B)`. -/
def IsClusterIndep (G m : Nat) (X : Bool → Fin (G * m) → Bool) : Prop :=
  ∀ (h0 : 0 < G * m) (h1 : m < G * m),
    2 * fairCoinCount (fun ω => X ω ⟨0, h0⟩ && X ω ⟨m, h1⟩) =
      fairCoinCount (fun ω => X ω ⟨0, h0⟩) * fairCoinCount (fun ω => X ω ⟨m, h1⟩)

theorem constCoin_rowExchangeable (G m : Nat) :
    IsRowExchangeable G m (constBroadcastRows G m) := by
  intro π E
  rfl

theorem constCoin_not_clusterIndep (G m : Nat) (hG : G ≥ 2) (hm : m ≥ 1) :
    ¬ IsClusterIndep G m (constBroadcastRows G m) := by
  intro hind
  have h1 : m < G * m := by
    have : 2 * m ≤ G * m := Nat.mul_le_mul_right m hG
    omega
  have h0 : 0 < G * m := Nat.lt_of_le_of_lt (Nat.zero_le m) h1
  have heq := hind h0 h1
  simp [constBroadcastRows, fairCoinCount] at heq

/-- Concrete soundness for `ConstantBroadcast(Bernoulli(1/2))` with NO `S : ProbSemantics` argument. -/
theorem check_constCoin_exchangeable_sound (G m : Nat) :
    check (.constantBroadcast G m (.bernoulli (1 / 2))) .rowExchangeable = .certified →
    IsRowExchangeable G m (constBroadcastRows G m) := by
  intro _
  exact constCoin_rowExchangeable G m

/-- Concrete refutation soundness for `ConstantBroadcast(Bernoulli(1/2))` with NO `S` argument.
With `G < minG` the checker refutes the cluster count instead, which `IsClusterIndep` omits. -/
theorem check_constCoin_clusterIndep_refute_sound (G m minG : Nat) (hG' : minG ≤ G) :
    check (.constantBroadcast G m (.bernoulli (1 / 2))) (.clusterIndep minG) = .refuted →
    ¬ IsClusterIndep G m (constBroadcastRows G m) := by
  intro h
  simp only [check, checkValid, checkAtomic, DGP.valid, DGP.drawDecls, declsConsistent,
    Dist.wellFormed, Dist.nonDegenerate, DGP.tooFewClusters, DGP.clusterCount,
    decide_eq_false (Nat.not_lt.2 hG'), Bool.false_eq_true, ite_false] at h
  by_cases hG : G ≥ 2
  · by_cases hm : m ≥ 1
    · exact constCoin_not_clusterIndep G m hG hm
    · have : m = 0 := by omega
      subst this; simp at h
  · simp [hG] at h
    split at h <;> cases h

end DGPType.Concrete
