import DGPType.Syntax

/-!
# DGPType.Checker

Computable, tactic-free static assumption checker for `DGPType`.
Returns a three-valued `Verdict` (`certified`, `unknown`, `refuted`) across:
1. Conservative interval support & overlap enclosures (exact `Rat` arithmetic)
2. Query-directed moment obligations (`inLp p`) and separate `bounded` ($L^\infty$),
   using independence for products when draw IDs are disjoint and Hölder otherwise
3. Orthogonal symmetry (`rowExchangeable`) and independence (`clusterIndep`) facts
4. Exact named-target estimands (`namedTarget "ols_slope" val`)
-/

namespace DGPType

-- ---------------------------------------------------------------------------
-- Extended rationals & sound interval arithmetic
-- ---------------------------------------------------------------------------

inductive ExtRat where
  | negInf
  | fin (r : Rat)
  | posInf
  deriving Repr, DecidableEq

structure Interval where
  lo : ExtRat
  hi : ExtRat
  deriving Repr, DecidableEq

def ExtRat.le : ExtRat → ExtRat → Bool
  | .negInf, _ => true
  | _, .posInf => true
  | .fin a, .fin b => decide (a ≤ b)
  | _, _ => false

def ExtRat.addLo : ExtRat → ExtRat → ExtRat
  | .fin a, .fin b => .fin (a + b)
  | .negInf, _ => .negInf
  | _, .negInf => .negInf
  | .posInf, _ => .posInf
  | _, .posInf => .posInf

def ExtRat.addHi : ExtRat → ExtRat → ExtRat
  | .fin a, .fin b => .fin (a + b)
  | .posInf, _ => .posInf
  | _, .posInf => .posInf
  | .negInf, _ => .negInf
  | _, .negInf => .negInf

def Interval.allReals : Interval := ⟨.negInf, .posInf⟩

def Interval.add (i1 i2 : Interval) : Interval :=
  ⟨ExtRat.addLo i1.lo i2.lo, ExtRat.addHi i1.hi i2.hi⟩

def Interval.scale (c : Rat) (i : Interval) : Interval :=
  if c == 0 then ⟨.fin 0, .fin 0⟩
  else if c > 0 then
    match i.lo, i.hi with
    | .fin a, .fin b => ⟨.fin (c * a), .fin (c * b)⟩
    | .fin a, .posInf => ⟨.fin (c * a), .posInf⟩
    | .negInf, .fin b => ⟨.negInf, .fin (c * b)⟩
    | _, _ => .allReals
  else
    match i.lo, i.hi with
    | .fin a, .fin b => ⟨.fin (c * b), .fin (c * a)⟩
    | .fin a, .posInf => ⟨.negInf, .fin (c * a)⟩
    | .negInf, .fin b => ⟨.fin (c * b), .posInf⟩
    | _, _ => .allReals

def ratMin4 (a b c d : Rat) : Rat :=
  let m1 := if a ≤ b then a else b
  let m2 := if c ≤ d then c else d
  if m1 ≤ m2 then m1 else m2

def ratMax4 (a b c d : Rat) : Rat :=
  let m1 := if a ≥ b then a else b
  let m2 := if c ≥ d then c else d
  if m1 ≥ m2 then m1 else m2

def Interval.mul (i1 i2 : Interval) : Interval :=
  match i1.lo, i1.hi, i2.lo, i2.hi with
  | .fin a, .fin b, .fin c, .fin d =>
    ⟨.fin (ratMin4 (a * c) (a * d) (b * c) (b * d)),
     .fin (ratMax4 (a * c) (a * d) (b * c) (b * d))⟩
  | _, _, _, _ => .allReals

def Interval.clip (i : Interval) (a b : Rat) : Interval :=
  if a ≤ b then
    let lo' := match i.lo with
      | .fin x => .fin (if x < a then a else if x > b then b else x)
      | .negInf => .fin a
      | .posInf => .fin b
    let hi' := match i.hi with
      | .fin y => .fin (if y < a then a else if y > b then b else y)
      | .negInf => .fin a
      | .posInf => .fin b
    ⟨lo', hi'⟩
  else .allReals

/-- Ceiling of `|r|` as a `Nat`, for simple exact rational bounds on `exp`. -/
def ceilAbs (r : Rat) : Nat :=
  let absR := if r < 0 then -r else r
  let n : Nat := absR.num.natAbs
  let d : Nat := absR.den
  (n + d - 1) / d

/-- Conservative rational lower bound for `sigmoid(x) = 1 / (1 + exp(-x))`.
    Using `exp(t) <= 3^(ceil |t|)` for `t >= 0`:
    for `x <= 0`, `exp(-x) <= 3^(ceil |x|)`, so `sigmoid(x) >= 1 / (1 + 3^(ceil |x|))`;
    for `x >= 0`, `sigmoid(x) >= 1/2`. -/
def sigmoidLo (x : Rat) : Rat :=
  if x ≥ 0 then (1 : Rat) / 2
  else
    let k := ceilAbs x
    let p : Rat := (3 ^ k : Nat)
    1 / (1 + p)

/-- Conservative rational upper bound for `sigmoid(x) = 1 / (1 + exp(-x))`.
    For `x >= 0`, `exp(-x) >= 1 / 3^(ceil x)`, so `sigmoid(x) <= 3^(ceil x) / (1 + 3^(ceil x))`;
    for `x <= 0`, `sigmoid(x) <= 1/2`. -/
def sigmoidHi (x : Rat) : Rat :=
  if x ≤ 0 then (1 : Rat) / 2
  else
    let k := ceilAbs x
    let p : Rat := (3 ^ k : Nat)
    p / (1 + p)

def Interval.logistic (i : Interval) : Interval :=
  match i.lo, i.hi with
  | .fin a, .fin b =>
    if a ≤ b then ⟨.fin (sigmoidLo a), .fin (sigmoidHi b)⟩
    else ⟨.fin 0, .fin 1⟩
  | _, _ => ⟨.fin 0, .fin 1⟩

/-- Conservative rational upper bound for `exp(b)`: `exp(b) ≤ 3^(ceil b)` for `b > 0`. -/
def expHi (b : Rat) : Rat :=
  if b ≤ 0 then 1 else ((3 ^ ceilAbs b : Nat) : Rat)

/-- `exp` is positive and increasing, so only the upper end of the argument matters. -/
def Interval.exp (i : Interval) : Interval :=
  match i.hi with
  | .fin b => ⟨.fin 0, .fin (expHi b)⟩
  | _ => ⟨.fin 0, .posInf⟩

def ratAbs (r : Rat) : Rat := if r < 0 then -r else r

/-- Folded interval enclosure for `|e|`. -/
def Interval.abs (i : Interval) : Interval :=
  match i.lo, i.hi with
  | .fin a, .fin b =>
    if a ≤ b then
      let lo' := if 0 ≤ a then a else if b ≤ 0 then -b else 0
      let hi' := if ratAbs a ≥ ratAbs b then ratAbs a else ratAbs b
      ⟨.fin lo', .fin hi'⟩
    else ⟨.fin 0, .posInf⟩
  | .fin a, .posInf => ⟨.fin (if 0 ≤ a then a else 0), .posInf⟩
  | .negInf, .fin b => ⟨.fin (if b ≤ 0 then -b else 0), .posInf⟩
  | _, _ => ⟨.fin 0, .posInf⟩

/-- Conservative rational lower bound for the standard normal CDF `Φ(x)`.
    For `x ≥ 0`, `Φ(x) ≥ 1/2`. For `x < 0`, using `√(2π) < 3` and
    `∫_{-∞}^{x} φ(t) dt ≥ ∫_{x-1}^{x} φ(t) dt ≥ (1/3) · 3^{-⌈(|x|+1)²/2⌉}`. -/
def ncdfLo (x : Rat) : Rat :=
  if x ≥ 0 then (1 : Rat) / 2
  else
    let t := ratAbs x + 1
    let k := ceilAbs (t * t / 2)
    let p : Rat := (3 ^ k : Nat)
    1 / (3 * p)

/-- Conservative rational upper bound for the standard normal CDF `Φ(x)`.
    Symmetrically, `Φ(x) ≤ 1/2` for `x ≤ 0`, and `Φ(x) ≤ 1 - 1 / (3 · 3^{⌈(x+1)²/2⌉})` for `x > 0`. -/
def ncdfHi (x : Rat) : Rat :=
  if x ≤ 0 then (1 : Rat) / 2
  else
    let t := x + 1
    let k := ceilAbs (t * t / 2)
    let p : Rat := (3 ^ k : Nat)
    1 - 1 / (3 * p)

def Interval.ncdf (i : Interval) : Interval :=
  match i.lo, i.hi with
  | .fin a, .fin b =>
    if a ≤ b then ⟨.fin (ncdfLo a), .fin (ncdfHi b)⟩
    else ⟨.fin 0, .fin 1⟩
  | .fin a, .posInf => ⟨.fin (ncdfLo a), .fin 1⟩
  | .negInf, .fin b => ⟨.fin 0, .fin (ncdfHi b)⟩
  | _, _ => ⟨.fin 0, .fin 1⟩

/-- Conservative interval for `e - E[e]`: if `e ∈ [a, b]` then `E[e] ∈ [a, b]` so `e - E[e] ∈ [a - b, b - a]`. -/
def Interval.center (i : Interval) : Interval :=
  match i.lo, i.hi with
  | .fin a, .fin b => if a ≤ b then ⟨.fin (a - b), .fin (b - a)⟩ else .allReals
  | _, _ => .allReals

def Interval.subsetOf (i : Interval) (lo hi : Rat) : Bool :=
  ExtRat.le (.fin lo) i.lo && ExtRat.le i.hi (.fin hi)

-- ---------------------------------------------------------------------------
-- Categorical laws & finite contextual bandits (exact `Rat` tables)
-- ---------------------------------------------------------------------------

/-- `∑_{i < n} f i` in `Rat`. -/
def ratSumTo (f : Nat → Rat) : Nat → Rat
  | 0 => 0
  | n + 1 => ratSumTo f n + f n

/-- A categorical table `qs` is a probability vector: nonempty, every entry `≥ 0`, total mass `1`. -/
def catWellFormed (qs : List Rat) : Bool :=
  !qs.isEmpty && (List.range qs.length).all (fun i => decide (0 ≤ qs.getD i 0)) &&
    decide (ratSumTo (fun i => qs.getD i 0) qs.length = 1)

/-- Exact mean `∑ i · q_i` of a categorical on `0, …, K - 1`. -/
def catMean (qs : List Rat) : Rat := ratSumTo (fun i => qs.getD i 0 * (i : Rat)) qs.length

/-- Exact second moment `∑ i² · q_i` of a categorical on `0, …, K - 1`. -/
def catSecond (qs : List Rat) : Rat :=
  ratSumTo (fun i => qs.getD i 0 * ((i : Rat) * (i : Rat))) qs.length

/-- Well-formed with at least two atoms of positive mass. -/
def catNonDegenerate (qs : List Rat) : Bool :=
  catWellFormed qs &&
    (List.range qs.length).any (fun i => decide (0 < qs.getD i 0) &&
      (List.range qs.length).any (fun j => decide (i < j) && decide (0 < qs.getD j 0)))

/-- Well-formed with an atom of positive mass at a value outside `[lo, hi]`. -/
def catEscapes (lo hi : Rat) (qs : List Rat) : Bool :=
  catWellFormed qs &&
    (List.range qs.length).any (fun i => decide (0 < qs.getD i 0) &&
      (decide ((i : Rat) < lo) || decide (hi < (i : Rat))))

namespace Bandit

/-- Entry `t[c][a]` of a table (`0` out of range). -/
def entry (t : List (List Rat)) (c a : Nat) : Rat := (t.getD c []).getD a 0

/-- Number of actions `K`: the length of the first logging row. -/
def numActions (mu : List (List Rat)) : Nat := (mu.headD []).length

/-- Draw ID of the action drawn in context `c`. -/
def actId (c : Nat) : String := "bandit.act" ++ Nat.repr c

/-- Draw declarations of a bandit: the context draw and one action draw per context. -/
def decls (q : List Rat) (mu : List (List Rat)) : List (String × Dist) :=
  ("bandit.ctx", .categorical q) ::
    (List.range q.length).map (fun c => (actId c, .categorical (mu.getD c [])))

/-- Validity: `n ≥ 1`, `q` a probability vector, all tables are `C × K` (`C = q.length`),
    rows of `mu` and `pi` are probability vectors. -/
def wf (n : Nat) (q : List Rat) (mu pi m : List (List Rat)) : Bool :=
  decide (n ≥ 1) && catWellFormed q &&
    decide (mu.length = q.length) && decide (pi.length = q.length) &&
    decide (m.length = q.length) &&
    mu.all (fun r => decide (r.length = numActions mu) && catWellFormed r) &&
    pi.all (fun r => decide (r.length = numActions mu) && catWellFormed r) &&
    m.all (fun r => decide (r.length = numActions mu))

/-- Exact target-policy value `∑_c q_c ∑_a pi[c][a] m[c][a]`. -/
def value (q : List Rat) (mu pi m : List (List Rat)) : Rat :=
  ratSumTo (fun c => q.getD c 0 *
    ratSumTo (fun a => entry pi c a * entry m c a) (numActions mu)) q.length

/-- `eta ≤ mu[c][a]` for every supported context `c` (`q_c > 0`) and every action `a`. -/
def overlapGe (q : List Rat) (mu : List (List Rat)) (eta : Rat) : Bool :=
  (List.range q.length).all (fun c => !decide (0 < q.getD c 0) ||
    (List.range (mu.getD c []).length).all (fun a => decide (eta ≤ entry mu c a)))

/-- `mu[c][a] > 0` for every supported context `c` and every action `a`. -/
def posOnSupport (q : List Rat) (mu : List (List Rat)) : Bool :=
  (List.range q.length).all (fun c => !decide (0 < q.getD c 0) ||
    (List.range (mu.getD c []).length).all (fun a => decide (0 < entry mu c a)))

/-- Some supported context has an action with logging probability `0` and target probability `> 0`. -/
def zeroProp (q : List Rat) (mu pi : List (List Rat)) : Bool :=
  (List.range q.length).any (fun c => decide (0 < q.getD c 0) &&
    (List.range (mu.getD c []).length).any (fun a =>
      decide (entry mu c a = 0) && decide (0 < entry pi c a)))

end Bandit

-- ---------------------------------------------------------------------------
-- Well-formedness & primitive properties
-- ---------------------------------------------------------------------------

def Dist.wellFormed : Dist → Bool
  | .normal _ sigma => decide (sigma > 0)
  | .truncNormal _ sigma a b => decide (sigma > 0) && decide (a < b)
  | .studentT nu => decide (nu > 0)
  | .uniform a b => decide (a < b)
  | .bernoulli p => decide (0 ≤ p) && decide (p ≤ 1)
  | .gamma k => decide (k > 0)
  | .categorical qs => catWellFormed qs

def Dist.nonDegenerate : Dist → Bool
  | .normal _ sigma => decide (sigma > 0)
  | .truncNormal _ sigma a b => decide (sigma > 0) && decide (a < b)
  | .studentT nu => decide (nu > 0)
  | .uniform a b => decide (a < b)
  | .bernoulli p => decide (0 < p) && decide (p < 1)
  | .gamma k => decide (k > 0)
  | .categorical qs => catNonDegenerate qs

/-- Exactly known mean of a primitive (`none` when unknown or not integrable). -/
def Dist.mean : Dist → Option Rat
  | .normal mu sigma => if sigma > 0 then some mu else none
  | .truncNormal mu sigma a b =>
    if sigma > 0 && a < b && mu == 0 && a == -b then some 0 else none
  | .studentT nu => if nu > 1 then some 0 else none
  | .uniform a b => if a < b then some ((a + b) / 2) else none
  | .bernoulli p => if 0 ≤ p && p ≤ 1 then some p else none
  | .gamma k => if k > 0 then some k else none
  | .categorical qs => if catWellFormed qs then some (catMean qs) else none

/-- Exactly known second moment `E[X²]` of a primitive (`none` when unknown or infinite). -/
def Dist.secondMoment : Dist → Option Rat
  | .normal mu sigma => if sigma > 0 then some (mu * mu + sigma * sigma) else none
  | .truncNormal _ _ _ _ => none
  | .studentT nu => if nu > 2 then some (nu / (nu - 2)) else none
  | .uniform a b => if a < b then some ((a * a + a * b + b * b) / 3) else none
  | .bernoulli p => if 0 ≤ p && p ≤ 1 then some p else none
  | .gamma k => if k > 0 then some (k * (k + 1)) else none
  | .categorical qs => if catWellFormed qs then some (catSecond qs) else none

/-- Primitives whose law is symmetric about 0 (`X =_d -X`). -/
def Dist.isSymZero : Dist → Bool
  | .normal mu sigma => decide (sigma > 0) && decide (mu == 0)
  | .truncNormal mu sigma a b =>
    decide (sigma > 0) && decide (a < b) && decide (mu == 0) && decide (a == -b)
  | .studentT nu => decide (nu > 0)
  | .uniform a b => decide (a < b) && decide (a == -b)
  | _ => false

def Dist.support : Dist → Interval
  | .normal _ _ => .allReals
  | .truncNormal _ _ a b => if a < b then ⟨.fin a, .fin b⟩ else .allReals
  | .studentT _ => .allReals
  | .uniform a b => if a < b then ⟨.fin a, .fin b⟩ else .allReals
  | .bernoulli _ => ⟨.fin 0, .fin 1⟩
  | .gamma k => if k > 0 then ⟨.fin 0, .posInf⟩ else .allReals
  | .categorical qs => ⟨.fin 0, .fin ((qs.length - 1 : Nat) : Rat)⟩

/-- A well-formed primitive that, for a finite interval `[lo, hi]`, charges a set of positive
    measure outside it: a sufficient condition for `HasSupport(lo, hi)` to fail.
    Continuous laws need a strict overhang of positive length (`Uniform(0,1)` is supported in
    `[0,1]`); `Bernoulli` needs an atom of positive mass outside; `Normal`, `StudentT` and
    `Gamma` have unbounded support, so every finite interval is escaped. -/
def Dist.supportEscapes (lo hi : Rat) : Dist → Bool
  | .normal _ sigma => decide (sigma > 0)
  | .truncNormal _ sigma a b => decide (sigma > 0) && decide (a < b) && (decide (a < lo) || decide (hi < b))
  | .studentT nu => decide (nu > 0)
  | .uniform a b => decide (a < b) && (decide (a < lo) || decide (hi < b))
  | .bernoulli p =>
    decide (0 ≤ p) && decide (p ≤ 1) &&
      ((decide (p < 1) && (decide (0 < lo) || decide (hi < 0))) ||
       (decide (0 < p) && (decide (1 < lo) || decide (hi < 1))))
  | .gamma k => decide (k > 0)
  | .categorical qs => catEscapes lo hi qs

def Expr.wellFormed : Expr → Bool
  | .draw _ d => d.wellFormed
  | .const _ => true
  | .add e1 e2 => e1.wellFormed && e2.wellFormed
  | .scale _ e => e.wellFormed
  | .mul e1 e2 => e1.wellFormed && e2.wellFormed
  | .logistic e => e.wellFormed
  | .clip e a b => e.wellFormed && decide (a ≤ b)
  | .tanh e => e.wellFormed
  | .exp e => e.wellFormed
  | .sqrtScale c e => decide (0 ≤ c) && e.wellFormed
  | .abs e => e.wellFormed
  | .ncdf e => e.wellFormed
  | .sin e => e.wellFormed
  | .ind e _ => e.wellFormed
  | .center e => e.wellFormed

def Expr.support : Expr → Interval
  | .draw _ d => d.support
  | .const c => ⟨.fin c, .fin c⟩
  | .add e1 e2 => Interval.add e1.support e2.support
  | .scale c e => Interval.scale c e.support
  | .mul e1 e2 => Interval.mul e1.support e2.support
  | .logistic e => Interval.logistic e.support
  | .clip e a b => Interval.clip e.support a b
  | .tanh _ => ⟨.fin (-1), .fin 1⟩
  | .exp e => Interval.exp e.support
  | .sqrtScale c e => Interval.mul ⟨.fin 0, .fin (if c ≤ 1 then 1 else c)⟩ e.support
  | .abs e => Interval.abs e.support
  | .ncdf e => Interval.ncdf e.support
  | .sin _ => ⟨.fin (-1), .fin 1⟩
  | .ind _ _ => ⟨.fin 0, .fin 1⟩
  | .center e => Interval.center e.support

/-- Draw IDs of `e` in left-to-right order, consed onto `acc` (linear time, also on left-deep trees). -/
def Expr.drawIdsAcc : Expr → List String → List String
  | .draw id _, acc => id :: acc
  | .const _, acc => acc
  | .add e1 e2, acc => e1.drawIdsAcc (e2.drawIdsAcc acc)
  | .scale _ e, acc => e.drawIdsAcc acc
  | .mul e1 e2, acc => e1.drawIdsAcc (e2.drawIdsAcc acc)
  | .logistic e, acc => e.drawIdsAcc acc
  | .clip e _ _, acc => e.drawIdsAcc acc
  | .tanh e, acc => e.drawIdsAcc acc
  | .exp e, acc => e.drawIdsAcc acc
  | .sqrtScale _ e, acc => e.drawIdsAcc acc
  | .abs e, acc => e.drawIdsAcc acc
  | .ncdf e, acc => e.drawIdsAcc acc
  | .sin e, acc => e.drawIdsAcc acc
  | .ind e _, acc => e.drawIdsAcc acc
  | .center e, acc => e.drawIdsAcc acc

def Expr.drawIds (e : Expr) : List String := e.drawIdsAcc []

def Expr.drawDecls : Expr → List (String × Dist)
  | .draw id d => [(id, d)]
  | .const _ => []
  | .add e1 e2 => e1.drawDecls ++ e2.drawDecls
  | .scale _ e => e.drawDecls
  | .mul e1 e2 => e1.drawDecls ++ e2.drawDecls
  | .logistic e => e.drawDecls
  | .clip e _ _ => e.drawDecls
  | .tanh e => e.drawDecls
  | .exp e => e.drawDecls
  | .sqrtScale _ e => e.drawDecls
  | .abs e => e.drawDecls
  | .ncdf e => e.drawDecls
  | .sin e => e.drawDecls
  | .ind e _ => e.drawDecls
  | .center e => e.drawDecls

/-- Every occurrence of the same draw ID must declare the exact same marginal `Dist`. -/
def declsConsistent : List (String × Dist) → Bool
  | [] => true
  | (id, d) :: rest =>
    rest.all (fun (id', d') => id != id' || d == d') && declsConsistent rest

/-- Marginal of every generated Gaussian p-value draw: standard normal. -/
def pvN01 : Dist := .normal 0 1

/-- Reserved draw ID of the shared factor of block `b` (`gaussianPValues`). -/
def pvFId (b : Nat) : String := "pv.f" ++ toString b

/-- Reserved draw ID of the idiosyncratic draw of hypothesis `i` (`gaussianPValues`). -/
def pvEId (i : Nat) : String := "pv.e" ++ toString i

/-- Draw declarations of a `gaussianPValues` DGP: one factor per block, one draw per hypothesis. -/
def pvDecls (m : Nat) (bs : List Nat) : List (String × Dist) :=
  (List.range bs.length).map (fun b => (pvFId b, pvN01)) ++
    (List.range m).map (fun i => (pvEId i, pvN01))

/-- Well-formedness of a `gaussianPValues` DGP: `m ≥ 1`, `|mu| = m`, positive block sizes
    summing to `m`, `ρ < 1`, and for `ρ < 0` also `ρ > -1` and the block correlation matrices
    are positive semidefinite (`1 + (b - 1) ρ ≥ 0` for every block size `b`). -/
def pvValid (m : Nat) (mu : List Rat) (bs : List Nat) (rho : Rat) : Bool :=
  decide (m ≥ 1) && mu.length == m && bs.all (fun b => decide (b ≥ 1)) && bs.sum == m &&
    decide (rho < 1) &&
    (decide (0 ≤ rho) ||
      (decide (-1 < rho) && bs.all (fun b => decide (0 ≤ 1 + ((b : Rat) - 1) * rho))))

/-- `(block index, first item, size)` of the block containing item `i` (consecutive blocks). -/
def pvBlockAux : List Nat → Nat → Nat → Nat → Nat × Nat × Nat
  | [], _, idx, start => (idx, start, 1)
  | s :: rest, i, idx, start =>
    if i < start + s then (idx, start, s) else pvBlockAux rest i (idx + 1) (start + s)

def pvBlock (bs : List Nat) (i : Nat) : Nat × Nat × Nat := pvBlockAux bs i 0 0

/-- `Σ_j (√A - √B) e_j` over the draws `e_j`, `j ∈ js`, as an expression. -/
def pvBlockSum (A B : Rat) : List Nat → Expr
  | [] => .const 0
  | j :: js =>
    .add (.add (.sqrtScale A (.draw (pvEId j) pvN01))
      (.scale (-1) (.sqrtScale B (.draw (pvEId j) pvN01)))) (pvBlockSum A B js)

/-- The normal score `z_i` of hypothesis `i`. For `ρ ≥ 0`: `μ_i + √ρ f_b + √(1-ρ) e_i`.
    For `ρ < 0` (block size `b`): `μ_i + √(1-ρ) e_i + (√(1+(b-1)ρ) - √(1-ρ)) · mean_{j ∈ block} e_j`. -/
def pvZ (mu : List Rat) (bs : List Nat) (rho : Rat) (i : Nat) : Expr :=
  match pvBlock bs i with
  | (idx, start, b) =>
    if 0 ≤ rho then
      .add (.const (mu.getD i 0))
        (.add (.sqrtScale rho (.draw (pvFId idx) pvN01))
          (.sqrtScale (1 - rho) (.draw (pvEId i) pvN01)))
    else
      .add (.const (mu.getD i 0))
        (.add (.sqrtScale (1 - rho) (.draw (pvEId i) pvN01))
          (.scale (1 / (b : Rat))
            (pvBlockSum (1 + ((b : Rat) - 1) * rho) (1 - rho) (List.range' start b))))

/-- The one-sided p-value `p_i = 1 - Φ(z_i)` of hypothesis `i`. -/
def pvP (mu : List Rat) (bs : List Nat) (rho : Rat) (i : Nat) : Expr :=
  .add (.const 1) (.scale (-1) (.ncdf (pvZ mu bs rho i)))

/-- A null `i < m` (`μ_i = 0`) that shares its block with another hypothesis `j ≠ i`:
    with `ρ < 0` the increasing set `{p_j ≥ 1/2}` then has a strictly decreasing conditional
    probability given `p_i`, so PRDS fails. -/
def prdsNegWitness (m : Nat) (mu : List Rat) (bs : List Nat) : Bool :=
  (List.range m).any fun i =>
    mu[i]? == some 0 && (List.range m).any fun j => i != j && pvBlock bs i == pvBlock bs j
/-- A GLM family is valid when its dispersion (NB2) is positive. -/
def GlmFamily.valid : GlmFamily → Bool
  | .nb2Log theta => decide (theta > 0)
  | _ => true

/-- Well-formedness of a `glmVec` DGP: `n ≥ 1`, at least one regressor, one coefficient per
    regressor, well-formed regressors, and a valid response family. -/
def glmVecValid (n : Nat) (fam : GlmFamily) (xs : List Expr) (beta : List Rat) : Bool :=
  decide (n ≥ 1) && !xs.isEmpty && beta.length == xs.length && xs.all Expr.wellFormed &&
    fam.valid

def DGP.drawDecls : DGP → List (String × Dist)
  | .scalar e => e.drawDecls
  | .iid _ e => e.drawDecls
  | .clustered _ _ _ eC eR => eC.drawDecls ++ eR.drawDecls
  | .constantBroadcast _ _ _ => []
  | .linearClustered _ _ _ _ _ eX eU eE => eX.drawDecls ++ eU.drawDecls ++ eE.drawDecls
  | .propensityModel eX eProp => eX.drawDecls ++ eProp.drawDecls
  | .clusterLinear _ _ _ _ x u => x.drawDecls ++ u.drawDecls
  | .potentialOutcomes _ eX eProp eY0 eY1 =>
    eX.drawDecls ++ eProp.drawDecls ++ eY0.drawDecls ++ eY1.drawDecls
  | .twoSample _ _ e1 e2 => e1.drawDecls ++ e2.drawDecls
  | .glm _ eX eEta _ => eX.drawDecls ++ eEta.drawDecls
  | .banditOPE _ eProp eReward => eProp.drawDecls ++ eReward.drawDecls
  | .bandit _ q mu _ _ => Bandit.decls q mu
  | .gaussianPValues m _ bs _ => pvDecls m bs
  | .iidVec _ es => es.flatMap Expr.drawDecls
  | .linearVec _ xs _ _ u => xs.flatMap Expr.drawDecls ++ u.drawDecls
  | .glmVec _ _ xs _ _ => xs.flatMap Expr.drawDecls
  | .ar1 _ _ eps => eps.drawDecls
  | .survivalCox _ xs _ _ eC => xs.flatMap Expr.drawDecls ++ eC.drawDecls
  | .multinomialLogit _ xs etas => xs.flatMap Expr.drawDecls ++ etas.flatMap Expr.drawDecls
  | .weightedCovShift _ eX eW => eX.drawDecls ++ eW.drawDecls

/-- Reserved draw ID of the event-time noise of a `survivalCox` design (`coxEventTime`). -/
def coxEventId : String := "cox.t"

/-- Draws a design generates without a user-visible declaration: the event-time noise of
    `survivalCox` and the broadcast coin of `constantBroadcast`. A contract that names one of these
    IDs refers to the same variable, so it must declare the same law. -/
def DGP.implicitDecls : DGP → List (String × Dist)
  | .survivalCox _ _ _ _ _ => [(coxEventId, .gamma 1)]
  | .constantBroadcast _ _ d => [("coin", d)]
  | _ => []

/-- Whole-DGP validity check run once before answering any contract:
    all sub-expressions well-formed, sizes positive, and draw IDs consistently typed. -/
def DGP.valid (q : DGP) : Bool :=
  declsConsistent q.drawDecls &&
  match q with
  | .scalar e => e.wellFormed
  | .iid n e => decide (n ≥ 1) && e.wellFormed
  | .clustered G m _ eC eR => decide (G ≥ 1) && decide (m ≥ 1) && eC.wellFormed && eR.wellFormed
  | .constantBroadcast G m d => decide (G ≥ 1) && decide (m ≥ 1) && d.wellFormed
  | .linearClustered G m _ _ _ eX eU eE =>
    decide (G ≥ 1) && decide (m ≥ 1) && eX.wellFormed && eU.wellFormed && eE.wellFormed
  | .propensityModel eX eProp => eX.wellFormed && eProp.wellFormed
  | .clusterLinear sizes _ _ _ x u =>
    !sizes.isEmpty && sizes.all (· ≥ 1) && x.wellFormed && u.wellFormed
  | .potentialOutcomes n eX eProp eY0 eY1 =>
    decide (n ≥ 1) && eX.wellFormed && eProp.wellFormed && eY0.wellFormed && eY1.wellFormed
  | .twoSample n1 n2 e1 e2 =>
    decide (n1 ≥ 1) && decide (n2 ≥ 1) && e1.wellFormed && e2.wellFormed
  | .glm n eX eEta _ =>
    decide (n ≥ 1) && eX.wellFormed && eEta.wellFormed
  | .banditOPE n eProp eReward =>
    decide (n ≥ 1) && eProp.wellFormed && eReward.wellFormed
  | .bandit n q mu pi m => Bandit.wf n q mu pi m
  | .gaussianPValues m mu bs rho => pvValid m mu bs rho
  | .iidVec n es => decide (n ≥ 1) && !es.isEmpty && es.all Expr.wellFormed
  | .linearVec n xs _ b u =>
    decide (n ≥ 1) && !xs.isEmpty && decide (b.length = xs.length) && xs.all Expr.wellFormed &&
      u.wellFormed
  | .glmVec n fam xs _ beta => glmVecValid n fam xs beta
  | .ar1 n _ eps => decide (n ≥ 1) && eps.wellFormed
  | .survivalCox n xs _ beta eC =>
    decide (n ≥ 1) && !xs.isEmpty && decide (beta.length = xs.length) &&
      xs.all Expr.wellFormed && eC.wellFormed &&
      !(eC.drawIds ++ xs.flatMap Expr.drawIds).contains coxEventId
  | .multinomialLogit n xs etas =>
    decide (n ≥ 1) && !etas.isEmpty && xs.all Expr.wellFormed && etas.all Expr.wellFormed
  | .weightedCovShift n eX eW =>
    decide (n ≥ 1) && eX.wellFormed && eW.wellFormed

def listsDisjoint (xs ys : List String) : Bool :=
  xs.all (fun x => !ys.contains x)

/-- Primitive distributions charging both tails `(-∞, -M)` and `(M, +∞)` for every `M`. -/
def Dist.hasFullSupport : Dist → Bool
  | .normal _ sigma => decide (sigma > 0)
  | .studentT nu => decide (nu > 0)
  | _ => false

/-- Expressions charging both tails `(-∞, -M)` and `(M, +∞)` for every `M : ℝ`.
    Propagates through non-zero scaling and independent sums, enabling verbatim
    refutation of multi-covariate Gaussian-logit propensity models. -/
def Expr.hasFullSupport : Expr → Bool
  | .draw _ d => d.hasFullSupport
  | .scale c e => decide (c != 0) && e.hasFullSupport
  | .sqrtScale c e => decide (c > 0) && e.hasFullSupport
  | .add e1 e2 =>
    listsDisjoint e1.drawIds e2.drawIds && (e1.hasFullSupport || e2.hasFullSupport)
  | .center e => e.hasFullSupport
  | _ => false

/-- Expressions `e` whose exponential `exp(t · e)` is integrable for all `t : ℝ`
    (finite MGF everywhere), implying `exp(e) ∈ L^p` for every finite `p ≥ 1`. -/
def Expr.isExpInAllLp : Expr → Bool
  | .const _ => true
  | .draw _ (.normal _ sigma) => decide (sigma > 0)
  | .draw _ (.truncNormal _ sigma a b) => decide (sigma > 0) && decide (a < b)
  | .draw _ (.uniform a b) => decide (a < b)
  | .draw _ (.bernoulli p) => decide (0 ≤ p) && decide (p ≤ 1)
  | .scale _ e => e.isExpInAllLp
  | .sqrtScale c e => decide (c ≥ 0) && e.isExpInAllLp
  | .add e1 e2 => e1.isExpInAllLp && e2.isExpInAllLp
  | .logistic e => e.wellFormed
  | .tanh e => e.wellFormed
  | .clip e a b => e.wellFormed && decide (a ≤ b)
  | .ncdf e => e.wellFormed
  | .sin e => e.wellFormed
  | .ind e _ => e.wellFormed
  | .center e => e.isExpInAllLp
  | .draw _ (.categorical qs) => catWellFormed qs
  | _ => false

/-- Expressions symmetric about 0 (`X =_d -X`). -/
def Expr.isSymZero : Expr → Bool
  | .draw _ d => d.isSymZero
  | .const c => decide (c == 0)
  | .scale _ e => e.isSymZero
  | .sqrtScale c e => decide (c ≥ 0) && e.isSymZero
  | .add e1 e2 => listsDisjoint e1.drawIds e2.drawIds && e1.isSymZero && e2.isSymZero
  | .sin e => e.isSymZero
  | .tanh e => e.isSymZero
  | _ => false

/-- Strict uniform overlap: conservative support lies strictly inside `(0, 1)`. -/
def Expr.hasStrictOverlap (e : Expr) : Bool :=
  match e.support with
  | ⟨.fin lo, .fin hi⟩ => decide (lo > 0) && decide (hi < 1)
  | _ => false

/-- Sufficient condition that `e` violates every strict overlap bound `[η, 1 - η]`. -/
def Expr.refutesStrictOverlap : Expr → Bool
  | .logistic e => e.hasFullSupport
  | _ => false

def Expr.isNonDegenerate : Expr → Bool
  | .draw _ d => d.nonDegenerate
  | .scale c e => decide (c != 0) && e.isNonDegenerate
  | .sqrtScale c e => decide (c > 0) && e.isNonDegenerate
  -- An independent sum is non-degenerate as soon as one summand is.
  | .add e1 e2 =>
    listsDisjoint e1.drawIds e2.drawIds && (e1.isNonDegenerate || e2.isNonDegenerate)
  | .ind e _ => e.hasFullSupport
  | .center e => e.isNonDegenerate
  -- Strictly increasing (injective) maps of a non-degenerate expression.
  | .exp e => e.isNonDegenerate
  | .logistic e => e.isNonDegenerate
  | .tanh e => e.isNonDegenerate
  | .ncdf e => e.isNonDegenerate
  | _ => false

-- ---------------------------------------------------------------------------
-- Query-directed L^p and separate L^\infty (Bounded) checking
-- ---------------------------------------------------------------------------

def checkBoundedExpr : Expr → Verdict
  | .draw _ (.truncNormal _ sigma a b) =>
    if sigma > 0 && a < b then .certified else .unknown
  | .draw _ (.uniform a b) => if a < b then .certified else .unknown
  | .draw _ (.bernoulli p) => if 0 ≤ p && p ≤ 1 then .certified else .unknown
  | .draw _ (.normal _ sigma) => if sigma > 0 then .refuted else .unknown
  | .draw _ (.studentT nu) => if nu > 0 then .refuted else .unknown
  | .draw _ (.gamma k) => if k > 0 then .refuted else .unknown
  | .draw _ (.categorical qs) => if catWellFormed qs then .certified else .unknown
  | .const _ => .certified
  | .add e1 e2 =>
    if checkBoundedExpr e1 == .certified && checkBoundedExpr e2 == .certified
    then .certified
    else if listsDisjoint e1.drawIds e2.drawIds &&
            (checkBoundedExpr e1 == .refuted || checkBoundedExpr e2 == .refuted)
    then .refuted
    else .unknown
  | .scale c e =>
    if c == 0 then .certified
    else match checkBoundedExpr e with
      | .certified => .certified
      | .refuted => .refuted
      | _ => .unknown
  | .mul e1 e2 =>
    if checkBoundedExpr e1 == .certified && checkBoundedExpr e2 == .certified
    then .certified else .unknown
  | .logistic e => if e.wellFormed then .certified else .unknown
  | .clip e a b => if e.wellFormed && a ≤ b then .certified else .unknown
  | .tanh e => if e.wellFormed then .certified else .unknown
  | .exp e =>
    match e.support.hi with
    | .fin _ => if e.wellFormed then .certified else .unknown
    | _ => if e.wellFormed && e.hasFullSupport then .refuted else .unknown
  | .sqrtScale c e =>
    if c < 0 then .unknown
    else if c == 0 then .certified
    else match checkBoundedExpr e with
      | .certified => .certified
      | .refuted => .refuted
      | _ => .unknown
  | .abs e => checkBoundedExpr e
  | .ncdf e => if e.wellFormed then .certified else .unknown
  | .sin e => if e.wellFormed then .certified else .unknown
  | .ind e _ => if e.wellFormed then .certified else .unknown
  | .center e => checkBoundedExpr e

/-- The verdicts of one expression at `p, 2p, 4p, …`, as an eventually constant sequence:
    entry `j` is `head[j]` for `j < head.size` and `tail` afterwards. -/
structure LpTab where
  head : Array Verdict
  tail : Verdict

def LpTab.get (t : LpTab) (j : Nat) : Verdict := t.head.getD j t.tail

def LpTab.const (v : Verdict) : LpTab := ⟨#[], v⟩

/-- `f j` for `j < m`, then `tail`. -/
def LpTab.ofFn (m : Nat) (f : Nat → Verdict) (tail : Verdict) : LpTab :=
  ⟨(Array.range m).map f, tail⟩

/-- Pointwise combination reading both operands at `j` and at `j + 1`; the result is constant
    from the longer head on, so its size never exceeds the larger operand head. -/
def LpTab.comb (g : Verdict → Verdict → Verdict → Verdict → Verdict) (t1 t2 : LpTab) : LpTab :=
  .ofFn (max t1.head.size t2.head.size)
    (fun j => g (t1.get j) (t2.get j) (t1.get (j + 1)) (t2.get (j + 1)))
    (g t1.tail t2.tail t1.tail t2.tail)

/-- Verdict of a product from the verdicts of its factors at `p` (`a1`, `a2`) and at `2p`
    (`b1`, `b2`); `c1`/`c2` say the factor is `L^∞`, `d` that the draw IDs are disjoint,
    `same` that both factors are syntactically identical (`e * e`). -/
def mulInLp (c1 c2 d same : Bool) (a1 a2 b1 b2 : Verdict) : Verdict :=
  if (c1 && a2 == .certified)              -- 1. bounded factor times `L^p` factor
      || (c2 && a1 == .certified)
      || (d && a1 == .certified && a2 == .certified)  -- 2. independent factors
      || (b1 == .certified && b2 == .certified)       -- 3. dependent fallback (Hölder at `2p`)
  then .certified
  else if same && b1 == .refuted then .refuted        -- 4. `e * e ∈ L^p ↔ e ∈ L^{2p}`
  else .unknown

/-- Number of doublings `j` with `p * 2ʲ < nu` (`fuel` bounds the search). -/
def lpDoublings (nu : Rat) : Nat → Rat → Nat
  | 0, _ => 0
  | k + 1, p => if p < nu then lpDoublings nu k (2 * p) + 1 else 0

/-- `inLpLevels e p` lists the `L^p` verdicts of `e` at `p, 2p, 4p, …` (for `p ≥ 1` and `e`
    well-formed). The product rule needs the verdicts of its factors at `p` and `2p`, so the
    sequences are tabulated once per node. Only a `StudentT(ν)` leaf is not constant (certified
    while `2ʲ p < ν`, refuted afterwards), so every table has at most `log₂ ν` explicit entries
    and the whole computation is linear in the size of `e` (up to the `Bounded` and draw-ID
    side conditions of each product). -/
def inLpLevels : Expr → Rat → LpTab
  | .draw _ (.studentT nu), p =>
    .ofFn (lpDoublings nu nu.num.toNat p) (fun _ => .certified) .refuted
  | .draw _ _, _ => .const .certified
  | .const _, _ => .const .certified
  | .add e1 e2, p =>
    let disj := listsDisjoint e1.drawIds e2.drawIds
    .comb (fun a b _ _ =>
      if a == .certified && b == .certified then .certified
      else if disj && (a == .refuted || b == .refuted) then .refuted
      else .unknown)
      (inLpLevels e1 p) (inLpLevels e2 p)
  | .scale c e1, p => if c == 0 then .const .certified else inLpLevels e1 p
  | .mul e1 e2, p =>
    .comb (mulInLp (checkBoundedExpr e1 == .certified) (checkBoundedExpr e2 == .certified)
        (listsDisjoint e1.drawIds e2.drawIds) (e1 == e2))
      (inLpLevels e1 p) (inLpLevels e2 p)
  | .logistic _, _ => .const .certified
  | .clip _ _ _, _ => .const .certified
  | .tanh _, _ => .const .certified
  | .exp e1, _ =>
    if e1.isExpInAllLp then .const .certified
    else match e1.support.hi with
    | .fin _ => .const .certified
    | _ => .const .unknown
  | .sqrtScale c e1, p => if c == 0 then .const .certified else inLpLevels e1 p
  | .abs e1, p => inLpLevels e1 p
  | .ncdf _, _ => .const .certified
  | .sin _, _ => .const .certified
  | .ind _ _, _ => .const .certified
  | .center e1, p => inLpLevels e1 p

def checkInLpExpr (e : Expr) (p : Rat) : Verdict :=
  if !(p ≥ 1) || !e.wellFormed then .unknown
  else (inLpLevels e p).get 0

/-- Combine two `Center` integrability statuses: `.refuted` dominates `.unknown`,
    and `.certified` holds iff both sub-expressions are `.certified`. -/
def combineCenterStatus : Verdict → Verdict → Verdict
  | .refuted, _ => .refuted
  | _, .refuted => .refuted
  | .certified, .certified => .certified
  | _, _ => .unknown

/-- Check that every `Center(e)` sub-expression has a finite first moment (`e ∈ L^1`):
    - `.certified`: every `Center(e)` has `e ∈ L^1` certified;
    - `.refuted`: some `Center(e)` has `e ∉ L^1` refuted (undefined centering → `.invalidInput`);
    - `.unknown`: some `Center(e)` could not be proved in `L^1` (do not certify/refute). -/
def Expr.centersStatus : Expr → Verdict
  | .draw _ _ => .certified
  | .const _ => .certified
  | .add e1 e2 => combineCenterStatus e1.centersStatus e2.centersStatus
  | .scale _ e => e.centersStatus
  | .mul e1 e2 => combineCenterStatus e1.centersStatus e2.centersStatus
  | .logistic e => e.centersStatus
  | .clip e _ _ => e.centersStatus
  | .tanh e => e.centersStatus
  | .exp e => e.centersStatus
  | .sqrtScale _ e => e.centersStatus
  | .abs e => e.centersStatus
  | .ncdf e => e.centersStatus
  | .sin e => e.centersStatus
  | .ind e _ => e.centersStatus
  | .center e => combineCenterStatus e.centersStatus (checkInLpExpr e 1)

def listCentersStatus : List Expr → Verdict
  | [] => .certified
  | e :: rest => combineCenterStatus e.centersStatus (listCentersStatus rest)

/-- Check `Center` finite-mean preconditions across every expression in a `DGP`. -/
def DGP.centersStatus : DGP → Verdict
  | .scalar e => e.centersStatus
  | .iid _ e => e.centersStatus
  | .clustered _ _ _ eC eR => combineCenterStatus eC.centersStatus eR.centersStatus
  | .constantBroadcast _ _ _ => .certified
  | .propensityModel eX eP => combineCenterStatus eX.centersStatus eP.centersStatus
  | .linearClustered _ _ _ _ _ eX eU eE =>
    combineCenterStatus eX.centersStatus (combineCenterStatus eU.centersStatus eE.centersStatus)
  | .clusterLinear _ _ _ _ x u => combineCenterStatus x.centersStatus u.centersStatus
  | .potentialOutcomes _ eX eP eY0 eY1 =>
    combineCenterStatus eX.centersStatus
      (combineCenterStatus eP.centersStatus (combineCenterStatus eY0.centersStatus eY1.centersStatus))
  | .twoSample _ _ e1 e2 => combineCenterStatus e1.centersStatus e2.centersStatus
  | .glm _ eX eEta _ => combineCenterStatus eX.centersStatus eEta.centersStatus
  | .banditOPE _ eP eR => combineCenterStatus eP.centersStatus eR.centersStatus
  | .iidVec _ es => listCentersStatus es
  | .gaussianPValues _ _ _ _ => .certified
  | .bandit _ _ _ _ _ => .certified
  | .linearVec _ xs _ _ u => combineCenterStatus (listCentersStatus xs) u.centersStatus
  | .glmVec _ _ xs _ _ => listCentersStatus xs
  | .ar1 _ _ eps => eps.centersStatus
  | .survivalCox _ xs _ _ eC => combineCenterStatus (listCentersStatus xs) eC.centersStatus
  | .multinomialLogit _ xs etas =>
    combineCenterStatus (listCentersStatus xs) (listCentersStatus etas)
  | .weightedCovShift _ eX eW => combineCenterStatus eX.centersStatus eW.centersStatus

/-- Exactly known mean (`none` when unknown). -/
def Expr.mean : Expr → Option Rat
  | .draw _ d => d.mean
  | .const c => some c
  | .add e1 e2 =>
    match e1.mean, e2.mean with
    | some a, some b => some (a + b)
    | _, _ => none
  | .scale c e => e.mean.map (c * ·)
  | .sqrtScale _ e => if e.mean == some 0 then some 0 else none
  | .mul e1 e2 =>
    if e1 == e2 then
      match e1 with
      | .draw _ d => d.secondMoment
      | _ => none
    else if listsDisjoint e1.drawIds e2.drawIds then
      match e1.mean, e2.mean with
      | some a, some b => some (a * b)
      | _, _ => none
    else none
  | .sin e => if e.wellFormed && e.isSymZero then some 0 else none
  | .tanh e => if e.wellFormed && e.isSymZero then some 0 else none
  | .center e => if checkInLpExpr e 1 == .certified then some 0 else none
  | _ => none

def Expr.isZeroMean (e : Expr) : Bool := e.mean == some 0

-- ---------------------------------------------------------------------------
-- Exogeneity of a composite regression error
-- ---------------------------------------------------------------------------

/-- Summands of a sum, left to right. -/
def Expr.summands : Expr → List Expr
  | .add e1 e2 => e1.summands ++ e2.summands
  | e => [e]

/-- `h * eps` is uncorrelated with a regressor drawing `xIds` when `eps` is mean-zero, in `L^2`,
    and drawn independently of both the regressor and `h` (which is in `L^2`):
    `Cov(x, h eps) = E[x h] E[eps] - E[x] E[h] E[eps] = 0`. -/
def exogPair (xIds : List String) (h eps : Expr) : Bool :=
  eps.isZeroMean && checkInLpExpr eps 2 == .certified && checkInLpExpr h 2 == .certified &&
    listsDisjoint eps.drawIds (xIds ++ h.drawIds)

def exogTerm (xIds : List String) : Expr → Bool
  | .mul h eps => exogPair xIds h eps || exogPair xIds eps h
  | eps => exogPair xIds (.const 1) eps

/-- Every summand of the composite error `u` is uncorrelated with the regressor `x`
    (random intercepts, random slopes `v x`, heteroskedastic noise `s(x) e`). -/
def exogenous (x u : Expr) : Bool :=
  u.summands.all (exogTerm x.drawIds)

/-- Exact mean of `y1 - y0`, supporting additive cancellation `y1 = y0 + delta` even when
    `y0` is nonlinear (e.g. `Exp(Tanh(x))`) as long as `y0 ∈ L^1`. -/
def Expr.diffMean (y1 y0 : Expr) : Option Rat :=
  if y1 == y0 && checkInLpExpr y0 1 == .certified then some 0
  else match y1 with
  | .add a b =>
    if a == y0 && checkInLpExpr y0 1 == .certified then b.mean
    else if b == y0 && checkInLpExpr y0 1 == .certified then a.mean
    else match y1.mean, y0.mean with
      | some m1, some m0 => some (m1 - m0)
      | _, _ => none
  | _ =>
    match y1.mean, y0.mean with
    | some m1, some m0 => some (m1 - m0)
    | _, _ => none

/-- Exactly known centre of symmetry of a primitive law (`X - c =_d c - X`). -/
def Dist.symCenter : Dist → Option Rat
  | .normal mu sigma => if sigma > 0 then some mu else none
  | .truncNormal mu sigma a b =>
    if sigma > 0 && a < b && a + b == 2 * mu then some mu else none
  | .studentT nu => if nu > 0 then some 0 else none
  | .uniform a b => if a < b then some ((a + b) / 2) else none
  | .bernoulli p => if p == 1 / 2 then some (1 / 2) else none
  | .gamma _ => none
  | .categorical _ => none

/-- Exchangeable difference `X_a - X_b` of two distinct draws with the same law (either order). -/
def Expr.isExchDiff : Expr → Expr → Bool
  | .draw a d, .scale c (.draw b d') => decide (c = -1) && a != b && d == d'
  | .scale c (.draw b d'), .draw a d => decide (c = -1) && a != b && d == d'
  | _, _ => false

/-- Exactly known centre of symmetry `c` of `e` (`e - c =_d c - e`), `none` when not derivable:
    symmetric primitives, constants, scaling, independent sums, odd functions of a law
    symmetric about 0, and exchangeable differences. -/
def Expr.symCenter : Expr → Option Rat
  | .draw _ d => d.symCenter
  | .const c => some c
  | .scale k e => e.symCenter.map (fun c => k * c)
  | .sqrtScale _ e => if e.symCenter == some 0 then some 0 else none
  | .add e1 e2 =>
    if Expr.isExchDiff e1 e2 then some 0
    else if listsDisjoint e1.drawIds e2.drawIds then
      match e1.symCenter, e2.symCenter with
      | some a, some b => some (a + b)
      | _, _ => none
    else none
  | .sin e => if e.symCenter == some 0 then some 0 else none
  | .tanh e => if e.symCenter == some 0 then some 0 else none
  | .logistic e => if e.symCenter == some 0 then some (1 / 2) else none
  | .ncdf e => if e.symCenter == some 0 then some (1 / 2) else none
  | .clip e a b => if e.symCenter == some 0 && decide (0 ≤ b) && a == -b then some 0 else none
  | _ => none
-- ---------------------------------------------------------------------------
-- Gaussian / equal-law / equal-scale rules (Tier 1)
-- ---------------------------------------------------------------------------

/-- Affine combinations of independent normal draws (shared draw IDs allowed):
    `const + Σ aₖ Zₖ` with every `Zₖ` a distinct normal coordinate, hence Gaussian, and any
    list of such expressions is jointly Gaussian. -/
def Expr.isAffNormal : Expr → Bool
  | .draw _ (.normal _ sigma) => decide (sigma > 0)
  | .const _ => true
  | .scale _ e => e.isAffNormal
  | .sqrtScale c e => decide (c ≥ 0) && e.isAffNormal
  | .add e1 e2 => e1.isAffNormal && e2.isAffNormal
  | _ => false

/-- Exact variance of an affine normal expression whose summands have pairwise disjoint draw IDs
    (`scale c ↦ c²`, `sqrtScale c ↦ c`, `normal σ ↦ σ²`, `add ↦` sum). -/
def Expr.affVar : Expr → Option Rat
  | .draw _ (.normal _ sigma) => if sigma > 0 then some (sigma * sigma) else none
  | .const _ => some 0
  | .scale c e => e.affVar.map (fun v => c * c * v)
  | .sqrtScale c e => if c ≥ 0 then e.affVar.map (fun v => c * v) else none
  | .add e1 e2 =>
    if listsDisjoint e1.drawIds e2.drawIds then
      match e1.affVar, e2.affVar with
      | some a, some b => some (a + b)
      | _, _ => none
    else none
  | _ => none

/-- Rename every draw ID of `e` through `f` (declared marginals are untouched). -/
def Expr.renameBy (f : String → String) : Expr → Expr
  | .draw id d => .draw (f id) d
  | .const c => .const c
  | .add e1 e2 => .add (e1.renameBy f) (e2.renameBy f)
  | .scale c e => .scale c (e.renameBy f)
  | .mul e1 e2 => .mul (e1.renameBy f) (e2.renameBy f)
  | .logistic e => .logistic (e.renameBy f)
  | .clip e a b => .clip (e.renameBy f) a b
  | .tanh e => .tanh (e.renameBy f)
  | .exp e => .exp (e.renameBy f)
  | .sqrtScale c e => .sqrtScale c (e.renameBy f)
  | .abs e => .abs (e.renameBy f)
  | .ncdf e => .ncdf (e.renameBy f)
  | .sin e => .sin (e.renameBy f)
  | .ind e c => .ind (e.renameBy f) c
  | .center e => .center (e.renameBy f)

/-- Candidate renaming read off by traversing `e1` and `e2` simultaneously: the draw ID of `e2`
    at each draw position of `e1` (first occurrence wins). Only a heuristic: soundness rests on the
    final `renameBy` equality and injectivity check of `Expr.equalLawRename`. -/
def Expr.renamePairs : Expr → Expr → List (String × String) → List (String × String)
  | .draw a _, .draw b _, acc => if acc.any (fun p => p.1 == a) then acc else (a, b) :: acc
  | .add a1 a2, .add b1 b2, acc => Expr.renamePairs a2 b2 (Expr.renamePairs a1 b1 acc)
  | .mul a1 a2, .mul b1 b2, acc => Expr.renamePairs a2 b2 (Expr.renamePairs a1 b1 acc)
  | .scale _ a, .scale _ b, acc => Expr.renamePairs a b acc
  | .logistic a, .logistic b, acc => Expr.renamePairs a b acc
  | .clip a _ _, .clip b _ _, acc => Expr.renamePairs a b acc
  | .tanh a, .tanh b, acc => Expr.renamePairs a b acc
  | .exp a, .exp b, acc => Expr.renamePairs a b acc
  | .sqrtScale _ a, .sqrtScale _ b, acc => Expr.renamePairs a b acc
  | .abs a, .abs b, acc => Expr.renamePairs a b acc
  | .ncdf a, .ncdf b, acc => Expr.renamePairs a b acc
  | .sin a, .sin b, acc => Expr.renamePairs a b acc
  | .ind a _, .ind b _, acc => Expr.renamePairs a b acc
  | .center a, .center b, acc => Expr.renamePairs a b acc
  | _, _, acc => acc

/-- Draw-ID renaming function of an association list (identity off its domain). -/
def renameFn (ρ : List (String × String)) (x : String) : String := (ρ.lookup x).getD x

/-- `f` separates the IDs in `ids`. -/
def injOnIds (f : String → String) (ids : List String) : Bool :=
  ids.all fun x => ids.all fun y => !(f x == f y) || x == y

/-- `e2` is `e1` with its draw IDs renamed through a map injective on the IDs of `e1`
    (each draw keeps its declared `Dist`), so `e1` and `e2` have the same law. -/
def Expr.equalLawRename (e1 e2 : Expr) : Bool :=
  let f := renameFn (Expr.renamePairs e1 e2 [])
  e2 == e1.renameBy f && injOnIds f e1.drawIds

/-- Both means are exactly known and differ. -/
def meansDiffer (e1 e2 : Expr) : Bool :=
  match e1.mean, e2.mean with | some a, some b => a != b | _, _ => false

/-- Both affine-normal variances are exactly known and differ. -/
def varsDiffer (e1 e2 : Expr) : Bool :=
  match e1.affVar, e2.affVar with | some a, some b => a != b | _, _ => false

/-- `equalLaw e1 e2`: certified by a draw-ID renaming; refuted when the exactly known means or the
    exactly known affine-normal variances differ (both are functionals of the law). -/
def checkEqualLaw (e1 e2 : Expr) : Verdict :=
  if e1.equalLawRename e2 then .certified
  else if meansDiffer e1 e2 then .refuted
  else if varsDiffer e1 e2 then .refuted
  else .unknown

/-- `equalScale e1 e2` (equal variance, both in `L²`) from exactly computed variances. -/
def checkEqualScale (e1 e2 : Expr) : Verdict :=
  match e1.affVar, e2.affVar with
  | some a, some b => if a == b then .certified else .refuted
  | _, _ => .unknown

/-- `gaussian e`: certified on affine normals; refuted when `e` is bounded and non-degenerate
    (a Gaussian law is a Dirac mass or has unbounded support). -/
def checkGaussianExpr (e : Expr) : Verdict :=
  if e.isAffNormal then .certified
  else if checkBoundedExpr e == .certified && e.isNonDegenerate then .refuted
  else .unknown

/-- `jointlyGaussian es`: certified when every component is an affine normal; refuted when some
    component is not even marginally Gaussian. -/
def checkJointGaussian (es : List Expr) : Verdict :=
  if es.all Expr.isAffNormal then .certified
  else if es.any (fun e => checkGaussianExpr e == .refuted) then .refuted
  else .unknown

-- ---------------------------------------------------------------------------
-- Vector linear regression (Tier 2): OLS / median / Huber population coefficients
-- ---------------------------------------------------------------------------

/-- `Σ_k cs[k] · xs[k]` (zipped; the shorter list wins). -/
def linComb : List Rat → List Expr → Expr
  | c :: cs, x :: xs => .add (.scale c x) (linComb cs xs)
  | _, _ => .const 0

/-- Response `y = beta0 + Σ_k beta[k] · x_k + u` of a `linearVec` DGP. -/
def linVecY (b0 : Rat) (b : List Rat) (xs : List Expr) (u : Expr) : Expr :=
  .add (.const b0) (.add (linComb b xs) u)

/-- An expression that is everywhere a known constant. -/
def Expr.constVal : Expr → Option Rat
  | .const c => some c
  | .scale c e => if c == 0 then some 0 else e.constVal.map (c * ·)
  | .add e1 e2 =>
    match e1.constVal, e2.constVal with
    | some a, some b => some (a + b)
    | _, _ => none
  | .mul e1 e2 =>
    match e1.constVal, e2.constVal with
    | some a, some b => some (a * b)
    | _, _ => none
  | _ => none

/-- Factors of a product, left to right. -/
def Expr.factors : Expr → List Expr
  | .mul e1 e2 => e1.factors ++ e2.factors
  | e => [e]

/-- `e` is a product of an even number of copies of `b`. -/
def Expr.isEvenPowerOf (e b : Expr) : Bool :=
  e.factors.all (· == b) && e.factors.length % 2 == 0

/-- `e` is a strictly increasing (`up = true`) or strictly decreasing (`up = false`) function of the
    value of `b`: `b` itself, sums, shifts, scalings, odd powers and increasing maps of such. -/
def Expr.monoIn : Expr → Expr → Bool → Bool
  | .add e1 e2, b, up =>
    (up && Expr.add e1 e2 == b) || (e1.monoIn b up && (e2.monoIn b up || e2.constVal.isSome)) ||
      (e1.constVal.isSome && e2.monoIn b up)
  | .scale c e, b, up =>
    (up && Expr.scale c e == b) || (decide (0 < c) && e.monoIn b up) ||
      (decide (c < 0) && e.monoIn b !up)
  | .sqrtScale c e, b, up => (up && Expr.sqrtScale c e == b) || (decide (0 < c) && e.monoIn b up)
  | .mul e1 e2, b, up =>
    (up && Expr.mul e1 e2 == b) ||
      (e2.isEvenPowerOf e1 && e1.monoIn b up) || (e1.isEvenPowerOf e2 && e2.monoIn b up)
  | .logistic e, b, up => (up && Expr.logistic e == b) || e.monoIn b up
  | .tanh e, b, up => (up && Expr.tanh e == b) || e.monoIn b up
  | .exp e, b, up => (up && Expr.exp e == b) || e.monoIn b up
  | .ncdf e, b, up => (up && Expr.ncdf e == b) || e.monoIn b up
  | .center e, b, up => (up && Expr.center e == b) || e.monoIn b up
  | e, b, up => up && e == b

-- ---------------------------------------------------------------------------
-- Endogenous errors: sign of `Cov(x, u)`
-- ---------------------------------------------------------------------------

/-- The error term `t` and some summands of `x` are strictly monotone in one shared draw, in the
    same (`up = true`) or in opposite directions, and the other summands of `x` do not meet `t`. -/
def covTermViaDraw (up : Bool) (x t : Expr) : Bool :=
  match t.drawDecls with
  | [] => false
  | (id, d) :: _ =>
    d.nonDegenerate && [true, false].any fun p =>
      t.monoIn (.draw id d) p && x.summands.any (·.monoIn (.draw id d) (p == up)) &&
        x.summands.all fun s => checkInLpExpr s 2 == .certified &&
          (s.monoIn (.draw id d) (p == up) || listsDisjoint t.drawIds s.drawIds)

/-- `Cov(x, t) > 0` (`up = true`) or `Cov(x, t) < 0` (`up = false`), for a term `t` that is strictly
    monotone in `x` or in a draw of `x`. -/
def covTerm (up : Bool) (x t : Expr) : Bool :=
  checkInLpExpr t 2 == .certified && (t.monoIn x up || covTermViaDraw up x t)

/-- Every summand of `u` is uncorrelated with `x` or has a covariance of the given sign, and not all
    are uncorrelated: `Cov(x, u)` has that sign. -/
def covSignError (up : Bool) (x u : Expr) : Bool :=
  !exogenous x u && u.summands.all fun t => exogTerm x.drawIds t || covTerm up x t

/-- The OLS slope `beta1 + Cov(x, u) / Var(x)` lies strictly on one side of `beta1`, and `val` is
    `beta1` or on the other side. -/
def refutesOlsSlope (x u : Expr) (beta1 val : Rat) : Bool :=
  checkInLpExpr x 2 == .certified && x.isNonDegenerate &&
    ((decide (val ≤ beta1) && covSignError true x u) ||
      (decide (beta1 ≤ val) && covSignError false x u))

/-- The regressor list provably makes the Gram matrix of `(1, x)` singular: some regressor is a
    known constant, or two regressors are syntactically identical. -/
def regSingular (xs : List Expr) : Bool :=
  (List.range xs.length).any fun i =>
    (xs.getD i (.const 0)).constVal.isSome ||
      (List.range i).any fun i' => xs.getD i (.const 0) == xs.getD i' (.const 0)

/-- A point `c` with `P(|e - c| < w) > 0` for every `w > 0` (a point of the support of `e`). -/
def Expr.massCenter : Expr → Option Rat
  | .draw _ (.normal mu sigma) => if sigma > 0 then some mu else none
  | .draw _ (.studentT nu) => if nu > 0 then some 0 else none
  | .draw _ (.uniform a b) => if a < b then some ((a + b) / 2) else none
  | .draw _ (.truncNormal mu sigma a b) =>
    if sigma > 0 && a < b && a + b == 2 * mu then some mu else none
  | .draw _ (.gamma k) => if k > 0 then some 0 else none
  | .draw _ _ => none
  | .const c => some c
  | .scale k e => if k == 0 then some 0 else e.massCenter.map (k * ·)
  | .sqrtScale c e => if c > 0 && e.massCenter == some 0 then some 0 else none
  | .add e1 e2 =>
    if listsDisjoint e1.drawIds e2.drawIds then
      match e1.massCenter, e2.massCenter with
      | some a, some b => some (a + b)
      | _, _ => none
    else none
  | .sin e => if e.massCenter == some 0 then some 0 else none
  | .tanh e => if e.massCenter == some 0 then some 0 else none
  | .logistic e => if e.massCenter == some 0 then some (1 / 2) else none
  | .clip e a b => if e.massCenter == some 0 && decide (a ≤ 0) && decide (0 ≤ b) then some 0 else none
  | _ => none

/-- Non-degeneracy test used by `affIndepCheck` (a sub-test of `isNonDegenerate`, kept free of the
    full-support machinery): draws, non-zero scalings, independent sums, strictly increasing maps
    and the indicator of a full-support draw. -/
def Expr.ndCore : Expr → Bool
  | .draw _ d => d.nonDegenerate
  | .scale c e => decide (c != 0) && e.ndCore
  | .sqrtScale c e => decide (c > 0) && e.ndCore
  | .add e1 e2 => listsDisjoint e1.drawIds e2.drawIds && (e1.ndCore || e2.ndCore)
  | .center e => e.ndCore
  | .exp e => e.ndCore
  | .logistic e => e.ndCore
  | .tanh e => e.ndCore
  | .ncdf e => e.ndCore
  | .ind (.draw _ d) _ => d.hasFullSupport
  | _ => false

/-- Affine combinations (rational coefficients) of independent non-degenerate draws. -/
def Expr.isRatAff : Expr → Bool
  | .draw _ d => d.nonDegenerate
  | .const _ => true
  | .scale _ e => e.isRatAff
  | .add e1 e2 => e1.isRatAff && e2.isRatAff
  | _ => false

/-- Coefficient of the draw key `k` in an affine expression. -/
def Expr.affCoef (k : String × Dist) : Expr → Rat
  | .draw id d => if (id, d) == k then 1 else 0
  | .scale c e => c * e.affCoef k
  | .add e1 e2 => e1.affCoef k + e2.affCoef k
  | _ => 0

/-- `rowOf ks e` lists the coefficients of `e` on the keys `ks`. -/
def rowOf (ks : List (String × Dist)) (e : Expr) : List Rat := ks.map fun k => e.affCoef k

/-- `s - c · r` (missing entries are `0`). -/
def vecSub (s r : List Rat) (c : Rat) : List Rat :=
  (List.range (max s.length r.length)).map fun i => s.getD i 0 - c * r.getD i 0

/-- Index of the first non-zero entry. -/
def firstNZ (r : List Rat) : Option Nat := (List.range r.length).find? fun i => r.getD i 0 != 0

/-- Gaussian-elimination test for linear independence of the rows (exact `Rat`): pivot on the
    first row, eliminate its pivot column from the others, recurse. -/
def rowsIndepAux : Nat → List (List Rat) → Bool
  | 0, rows => rows.isEmpty
  | _ + 1, [] => true
  | f + 1, r :: rs =>
    match firstNZ r with
    | none => false
    | some c => rowsIndepAux f (rs.map fun s => vecSub s r (s.getD c 0 / r.getD c 0))

def rowsIndep (rows : List (List Rat)) : Bool := rowsIndepAux rows.length rows

/-- Group test of `affIndepCheck`: a single non-degenerate expression, or affine combinations of
    independent non-degenerate draws whose coefficient rows are linearly independent. -/
def affGroupOk (xs : List Expr) (idx : List Nat) : Bool :=
  (match idx with
    | [i] => (xs.getD i (.const 0)).ndCore
    | _ => false) ||
  (idx.all (fun i => (xs.getD i (.const 0)).isRatAff) &&
    rowsIndep (idx.map fun i =>
      rowOf (idx.flatMap fun i' => (xs.getD i' (.const 0)).drawDecls) (xs.getD i (.const 0))))

/-- Do components `i` and `j` share a draw ID? -/
def affShare (xs : List Expr) (i j : Nat) : Bool :=
  !listsDisjoint (xs.getD i (.const 0)).drawIds (xs.getD j (.const 0)).drawIds

/-- One round of label propagation (smallest label among the draw-sharing neighbours). -/
def affRelabel (xs : List Expr) (lab : List Nat) : List Nat :=
  (List.range xs.length).map fun i =>
    ((List.range xs.length).filter fun j => affShare xs i j).foldl
      (fun m j => min m (lab.getD j 0)) (lab.getD i 0)

/-- Connected components of the draw-sharing graph (heuristic grouping; only verified below). -/
def affLabels (xs : List Expr) : List Nat :=
  (List.range xs.length).foldl (fun lab _ => affRelabel xs lab) (List.range xs.length)

/-- Sufficient condition that `1, x_1, …, x_K` are affinely independent a.s.: the components split
    into draw-disjoint groups, each a single non-degenerate expression or an affine combination
    of independent non-degenerate draws with linearly independent coefficient rows. -/
def affIndepCheck (xs : List Expr) : Bool :=
  let lab := affLabels xs
  (List.range xs.length).all (fun i => (List.range xs.length).all (fun j =>
    lab.getD i 0 == lab.getD j 0 ||
      listsDisjoint (xs.getD i (.const 0)).drawIds (xs.getD j (.const 0)).drawIds)) &&
  (List.range xs.length).all (fun i =>
    affGroupOk xs ((List.range xs.length).filter fun j => lab.getD j 0 == lab.getD i 0))

/-- `exogenous`, or the error is an `L²` expression drawn independently of `x` (any mean): then
    `cov(x, u) = 0`. -/
def exogenousX (x u : Expr) : Bool :=
  exogenous x u || (listsDisjoint x.drawIds u.drawIds && checkInLpExpr u 2 == .certified)

/-- Shape and moment conditions under which the OLS vector of a `linearVec` DGP is the unique
    solution of the normal equations (`E[x̃_k (y - x̃'b)] = 0`): regressors and error in `L²`,
    each regressor uncorrelated with `u`, and `1, x` affinely independent. -/
def olsIdent (n : Nat) (xs : List Expr) (b : List Rat) (u : Expr) : Bool :=
  decide (n ≥ 1) && decide (b.length = xs.length) && xs.all Expr.wellFormed && u.wellFormed &&
    checkInLpExpr u 2 == .certified &&
    xs.all (fun x => checkInLpExpr x 2 == .certified && exogenousX x u) && affIndepCheck xs

/-- Some expression of the list is provably not in `L^p`. -/
def anyNotInLp (es : List Expr) (p : Rat) : Bool := es.any fun e => checkInLpExpr e p == .refuted

/-- Exactly known coordinate `j` of the OLS vector: `beta0 + E[u]`, resp. `beta_j`. -/
def olsTrue (b0 : Rat) (b : List Rat) (u : Expr) (j : Nat) : Option Rat :=
  if j == 0 then u.mean.map (b0 + ·) else some (b.getD (j - 1) 0)

/-- `namedCoef "ols_coef" j v` on a `linearVec` DGP. -/
def checkOlsCoef (n : Nat) (xs : List Expr) (b0 : Rat) (b : List Rat) (u : Expr) (j : Nat)
    (v : Rat) : Verdict :=
  if xs.length < j then .refuted
  else if olsIdent n xs b u then
    match olsTrue b0 b u j with
    | some t => if t == v then .certified else .refuted
    | none => .unknown
  else if regSingular xs then .refuted
  else if anyNotInLp (u :: xs) 2 then .refuted
  else .unknown

/-- Centre `c` of the error: `u` is symmetric about `c` and `c` is a point of its support. -/
def mestCentre (u : Expr) : Option Rat :=
  match u.symCenter, u.massCenter with
  | some c, some c' => if c == c' then some c else none
  | _, _ => none

/-- Conditions under which the score equations of an odd, monotone, bounded `ψ` have the unique
    root `(beta0 + c, beta)`: regressors in `L¹`, `u` drawn independently of every regressor,
    `1, x` affinely independent, and `u` symmetric about `c` with mass near `c`. -/
def mestIdent (n : Nat) (xs : List Expr) (b : List Rat) (u : Expr) : Bool :=
  decide (n ≥ 1) && decide (b.length = xs.length) && xs.all Expr.wellFormed && u.wellFormed &&
    xs.all (fun x => checkInLpExpr x 1 == .certified && listsDisjoint u.drawIds x.drawIds) &&
    affIndepCheck xs

/-- Coordinate `j` of the M-estimation root: `beta0 + c`, resp. `beta_j`. -/
def mestTrue (b0 : Rat) (b : List Rat) (c : Rat) (j : Nat) : Rat :=
  if j == 0 then b0 + c else b.getD (j - 1) 0

/-- `namedCoef "median_coef" j v` / `huberCoef k j v` on a `linearVec` DGP. -/
def checkMestCoef (n : Nat) (xs : List Expr) (b0 : Rat) (b : List Rat) (u : Expr) (j : Nat)
    (v : Rat) : Verdict :=
  if xs.length < j then .refuted
  else if mestIdent n xs b u then
    match mestCentre u with
    | some c => if mestTrue b0 b c j == v then .certified else .refuted
    | none => .unknown
  else if regSingular xs then .refuted
  else if anyNotInLp xs 1 then .refuted
  else .unknown

/-- Contract-level validity: the Huber threshold is positive. -/
def Contract.valid : Contract → Bool
  | .conj c1 c2 => c1.valid && c2.valid
  | .component _ c => c.valid
  | .huberCoef k _ _ => decide (0 < k)
  | .condIndep as bs cs => (as ++ bs ++ cs).all Expr.wellFormed
  | .meanIndep e cs _ => (e :: cs).all Expr.wellFormed
  | .clusterCondIndep cs => cs.all Expr.wellFormed
  | .correlated a b => a.wellFormed && b.wellFormed
  | .lipschitz e xs _ => (e :: xs).all Expr.wellFormed
  | .dependent as bs cs => (as ++ bs ++ cs).all Expr.wellFormed
  | _ => true

/-- Draw declarations of the expressions a contract mentions (checked for consistency with the
    DGP's declarations, so an ID denotes one variable across the query). -/
def Contract.drawDecls : Contract → List (String × Dist)
  | .conj c1 c2 => c1.drawDecls ++ c2.drawDecls
  | .component _ c => c.drawDecls
  | .condIndep as bs cs => (as ++ bs ++ cs).flatMap Expr.drawDecls
  | .meanIndep e cs _ => (e :: cs).flatMap Expr.drawDecls
  | .clusterCondIndep cs => cs.flatMap Expr.drawDecls
  | .correlated a b => a.drawDecls ++ b.drawDecls
  | .lipschitz e xs _ => (e :: xs).flatMap Expr.drawDecls
  | .dependent as bs cs => (as ++ bs ++ cs).flatMap Expr.drawDecls
  | _ => []

/-- Expressions a contract mentions. -/
def Contract.exprs : Contract → List Expr
  | .conj c1 c2 => c1.exprs ++ c2.exprs
  | .component _ c => c.exprs
  | .condIndep as bs cs => as ++ bs ++ cs
  | .meanIndep e cs _ => e :: cs
  | .clusterCondIndep cs => cs
  | .correlated a b => [a, b]
  | .lipschitz e xs _ => e :: xs
  | .dependent as bs cs => as ++ bs ++ cs
  | _ => []

/-- Draws of `e` outside every occurrence of a conditioning expression of `cs`: the draws `e`
    reads once each occurrence of some `c ∈ cs` is replaced by the value of `c`. -/
def Expr.residDecls (cs : List Expr) : Expr → List (String × Dist)
  | e@(.draw id d) => if e ∈ cs then [] else [(id, d)]
  | .const _ => []
  | e@(.add e1 e2) => if e ∈ cs then [] else e1.residDecls cs ++ e2.residDecls cs
  | e@(.scale _ e1) => if e ∈ cs then [] else e1.residDecls cs
  | e@(.mul e1 e2) => if e ∈ cs then [] else e1.residDecls cs ++ e2.residDecls cs
  | e@(.logistic e1) => if e ∈ cs then [] else e1.residDecls cs
  | e@(.clip e1 _ _) => if e ∈ cs then [] else e1.residDecls cs
  | e@(.tanh e1) => if e ∈ cs then [] else e1.residDecls cs
  | e@(.exp e1) => if e ∈ cs then [] else e1.residDecls cs
  | e@(.sqrtScale _ e1) => if e ∈ cs then [] else e1.residDecls cs
  | e@(.abs e1) => if e ∈ cs then [] else e1.residDecls cs
  | e@(.ncdf e1) => if e ∈ cs then [] else e1.residDecls cs
  | e@(.sin e1) => if e ∈ cs then [] else e1.residDecls cs
  | e@(.ind e1 _) => if e ∈ cs then [] else e1.residDecls cs
  | e@(.center e1) => if e ∈ cs then [] else e1.residDecls cs

/-- Sufficient condition for `A ⊥ B | C`: every `a ∈ as` is a function of the values of `cs` and
    of residual draws, likewise every `b ∈ bs`, and the residual draws of `as`, those of `bs`,
    and the draws of `cs` are pairwise disjoint. -/
def condIndepSplit (as bs cs : List Expr) : Bool :=
  let ra := as.flatMap fun a => (a.residDecls cs).map Prod.fst
  let rb := bs.flatMap fun b => (b.residDecls cs).map Prod.fst
  let rc := cs.flatMap Expr.drawIds
  listsDisjoint ra rb && listsDisjoint ra rc && listsDisjoint rb rc

/-- `e` reads no draw of the conditioning expressions `cs` (hence is independent of their values). -/
def Expr.indepOfCs (cs : List Expr) (e : Expr) : Bool :=
  listsDisjoint e.drawIds (cs.flatMap Expr.drawIds)

/-- Refutation of `A ⊥ B | C`: some non-degenerate expression occurs in both `as` and `bs` and is
    independent of `C`; it would be conditionally independent of itself, hence constant. -/
def condIndepRefute (as bs cs : List Expr) : Bool :=
  as.any fun a => bs.contains a && a.indepOfCs cs && a.isNonDegenerate

/-- `h · u` with `h` a function of the values of `cs` (no residual draws) and `u` integrable,
    independent of `cs`, with mean `0`: then `E[h u | C] = h E[u] = 0`. -/
def mulMeanZero (cs : List Expr) (h u : Expr) : Bool :=
  (h.residDecls cs).isEmpty && u.indepOfCs cs && u.mean == some 0 &&
    checkInLpExpr h 1 == .certified && checkInLpExpr u 1 == .certified

/-- The mean of `e` when `e` is independent of `cs` (then `E[e | C] = E[e]`). -/
def meanIndepBase (cs : List Expr) (e : Expr) : Option Rat :=
  if e.indepOfCs cs then e.mean else none

/-- `some m` when the rules show `E[e | C] = m` a.s. for the values `C` of `cs`. -/
def meanGiven (cs : List Expr) : Expr → Option Rat
  | e@(.add e1 e2) =>
    if e.indepOfCs cs then e.mean else
      match meanGiven cs e1, meanGiven cs e2 with
      | some a, some b => some (a + b)
      | _, _ => none
  | e@(.scale c e1) =>
    if e.indepOfCs cs then e.mean else
      match meanGiven cs e1 with
      | some a => some (c * a)
      | none => none
  | e@(.mul h u) =>
    if e.indepOfCs cs then e.mean else
      if mulMeanZero cs h u || mulMeanZero cs u h then some 0 else none
  | e => meanIndepBase cs e

/-- Split `e = h + x` into a part `h` that is a function of the values of `cs` (no residual draws)
    and a part `x` that reads no draw of `cs`. -/
def splitAdd (cs : List Expr) : Expr → Option (Expr × Expr)
  | e@(.add e1 e2) =>
    if (e.residDecls cs).isEmpty then some (e, .const 0)
    else if e.indepOfCs cs then some (.const 0, e)
    else match splitAdd cs e1, splitAdd cs e2 with
      | some (h1, x1), some (h2, x2) => some (.add h1 h2, .add x1 x2)
      | _, _ => none
  | e =>
    if (e.residDecls cs).isEmpty then some (e, .const 0)
    else if e.indepOfCs cs then some (.const 0, e)
    else none

/-- The coefficient products `a_k b_k` of two affine expressions over the keys `ks` are all `≥ 0`
    with one `> 0`, or all `≤ 0` with one `< 0`; then `Cov = Σ_k a_k b_k Var_k ≠ 0`. -/
def covSignWitness (ks : List (String × Dist)) (x y : Expr) : Bool :=
  let ps := ks.map fun k => x.affCoef k * y.affCoef k
  (ps.all (fun p => decide (0 ≤ p)) && ps.any (fun p => decide (0 < p))) ||
    (ps.all (fun p => decide (p ≤ 0)) && ps.any (fun p => decide (p < 0)))

/-- Covariance witness against `a ⊥ b | C`: the parts of `a` and `b` independent of `C` are affine
    in non-degenerate draws with finite variance and have non-zero covariance. -/
def covRefutePair (cs : List Expr) (a b : Expr) : Bool :=
  match splitAdd cs a, splitAdd cs b with
  | some (_, x), some (_, y) =>
    x.isRatAff && y.isRatAff &&
      (x.drawDecls ++ y.drawDecls).all (fun k => k.2.secondMoment.isSome) &&
      covSignWitness (x.drawDecls ++ y.drawDecls) x y
  | _, _ => false

def covRefute (as bs cs : List Expr) : Bool :=
  as.any fun a => bs.any fun b => covRefutePair cs a b

-- ---------------------------------------------------------------------------
-- Top-level DGP contract checker
-- ---------------------------------------------------------------------------

def DGP.primaryExpr : DGP → Option Expr
  | .scalar e => some e
  | .iid _ e => some e
  | .propensityModel _ eProp => some eProp
  | .potentialOutcomes _ _ eProp _ _ => some eProp
  | .glm _ _ eEta _ => some eEta
  | .banditOPE _ eProp _ => some eProp
  | .ar1 _ _ eps => some eps
  | .weightedCovShift _ _ eW => some eW
  | _ => none

/-- Linear predictor `beta0 + Σ_k beta[k] * xs[k]` as an `Expr`. -/
def linPredExpr (beta0 : Rat) : List Rat → List Expr → Expr
  | b :: bs, x :: xs => .add (.scale b x) (linPredExpr beta0 bs xs)
  | _, _ => .const beta0

/-- Event time of a `survivalCox` design, `T = E · exp(-η)` with `E ~ Exp(1)` drawn under the
    reserved ID `coxEventId`, so `T | X ~ Exp(exp η)`. -/
def coxEventTime (beta0 : Rat) (beta : List Rat) (xs : List Expr) : Expr :=
  .mul (.draw coxEventId (.gamma 1)) (.exp (.scale (-1) (linPredExpr beta0 beta xs)))

namespace Model

/-- Row structure of a DGP: cluster sizes, the draw IDs shared by all rows (`globalIds`) or by
the rows of one cluster (`clusterIds`), and the row observables `(x, y)`. -/
structure Design where
  sizes : List Nat
  globalIds : List String
  clusterIds : List String
  x : Expr
  y : Expr

/-- Row design of each DGP constructor (`none` for single-observation DGPs). -/
def _root_.DGPType.DGP.design : DGP → Option Design
  | .scalar _ => none
  | .iid n e => some ⟨List.replicate n 1, [], [], e, .const 0⟩
  | .clustered G m _ eC eR => some ⟨List.replicate G m, [], eC.drawIds, .add eC eR, .const 0⟩
  | .constantBroadcast G m d =>
    some ⟨List.replicate G m, ["coin"], [], .draw "coin" d, .const 0⟩
  | .linearClustered G m xl b0 b1 eX eU eE =>
    some ⟨List.replicate G m, [], (if xl = .cluster then eX.drawIds else []) ++ eU.drawIds, eX,
      .add (.const b0) (.add (.scale b1 eX) (.add eU eE))⟩
  | .propensityModel _ _ => none
  | .clusterLinear sizes cids b0 b1 x u =>
    some ⟨sizes, [], cids, x, .add (.const b0) (.add (.scale b1 x) u)⟩
  | .potentialOutcomes n eX _ eY0 eY1 =>
    some ⟨List.replicate n 1, [], [], eX, .add eY1 (.scale (-1) eY0)⟩
  | .twoSample n1 n2 e1 e2 =>
    if e1 == e2 then some ⟨List.replicate (n1 + n2) 1, [], [], e1, e1⟩ else none
  | .glm n eX eEta _ =>
    some ⟨List.replicate n 1, [], [], eX, eEta⟩
  | .banditOPE n eProp eReward =>
    some ⟨List.replicate n 1, [], [], eProp, eReward⟩
  | .bandit .. => none
  | .gaussianPValues _ _ _ _ => none
  | .iidVec _ _ => none
  | .linearVec .. => none
  | .glmVec .. => none
  | .ar1 .. => none
  | .survivalCox n xs beta0 beta eC =>
    some ⟨List.replicate n 1, [], [], linPredExpr beta0 beta xs, eC⟩
  | .multinomialLogit n _ etas =>
    some ⟨List.replicate n 1, [], [], etas.headD (.const 0), .const 0⟩
  | .weightedCovShift .. => none

end Model

/-- Rows of a cluster are mutually conditionally independent given the values of `cs` when `cs`
    reads only draws shared within a cluster (global or cluster-level IDs) and every draw of the
    row observables outside the holes of `cs` is row-level. -/
def clusterCondIndepSplit (q : DGP) (cs : List Expr) : Bool :=
  match q.design with
  | none => false
  | some D =>
    let shared := D.globalIds ++ D.clusterIds
    (cs.flatMap Expr.drawIds).all (fun i => shared.contains i) &&
      (D.x.residDecls cs ++ D.y.residDecls cs).all fun k => !shared.contains k.1

/-- Primitive laws with a density (no atoms). -/
def Dist.isContinuous : Dist → Bool
  | .normal _ s => decide (s > 0)
  | .truncNormal _ s a b => decide (s > 0) && decide (a < b)
  | .studentT nu => decide (nu > 0)
  | .uniform a b => decide (a < b)
  | .gamma k => decide (k > 0)
  | _ => false

/-- Primitive laws with finitely many values. -/
def Dist.isFiniteValued : Dist → Bool
  | .bernoulli _ => true
  | .categorical _ => true
  | _ => false

/-- Expressions with finitely many values: all draws are finitely valued (constants and indicators
    always are). -/
def Expr.isFiniteValued : Expr → Bool
  | .draw _ d => d.isFiniteValued
  | .const _ => true
  | .ind _ _ => true
  | .add e1 e2 => e1.isFiniteValued && e2.isFiniteValued
  | .mul e1 e2 => e1.isFiniteValued && e2.isFiniteValued
  | .scale _ e => e.isFiniteValued
  | .sqrtScale _ e => e.isFiniteValued
  | .logistic e => e.isFiniteValued
  | .clip e _ _ => e.isFiniteValued
  | .tanh e => e.isFiniteValued
  | .exp e => e.isFiniteValued
  | .abs e => e.isFiniteValued
  | .ncdf e => e.isFiniteValued
  | .sin e => e.isFiniteValued
  | .center e => e.isFiniteValued

/-- Laws without atoms: continuous draws, non-zero scaling, independent sums with an atomless
    summand, independent products of atomless factors, injective maps, and `abs`. -/
def Expr.isAtomless : Expr → Bool
  | .draw _ d => d.isContinuous
  | .scale c e => decide (c ≠ 0) && e.isAtomless
  | .sqrtScale c e => decide (c > 0) && e.isAtomless
  | .add e1 e2 => listsDisjoint e1.drawIds e2.drawIds && (e1.isAtomless || e2.isAtomless)
  | .mul e1 e2 => listsDisjoint e1.drawIds e2.drawIds && e1.isAtomless && e2.isAtomless
  | .logistic e => e.isAtomless
  | .tanh e => e.isAtomless
  | .exp e => e.isAtomless
  | .abs e => e.isAtomless
  | .ncdf e => e.isAtomless
  | .center e => e.isAtomless
  | _ => false

/-- Hoeffding's variance proxy `(b - a)² / 4` of a well-formed expression with support `[a, b]`. -/
def Expr.hoeffding (e : Expr) : Option Rat :=
  if e.wellFormed then
    match e.support with
    | ⟨.fin a, .fin b⟩ => some ((b - a) * (b - a) / 4)
    | _ => none
  else none

/-- A variance proxy `c` such that `e - E e` is sub-Gaussian: `σ²` for a normal draw, `k² c` under
    scaling, `c₁ + c₂` for independent sums, and Hoeffding's proxy for any bounded expression. -/
def Expr.subGProxy : Expr → Option Rat
  | .const _ => some 0
  | e@(.draw _ d) =>
    match d with
    | .normal _ s => if s > 0 then some (s * s) else e.hoeffding
    | _ => e.hoeffding
  | e@(.scale k e1) =>
    match e1.subGProxy with
    | some c => some (k * k * c)
    | none => e.hoeffding
  | e@(.add e1 e2) =>
    if listsDisjoint e1.drawIds e2.drawIds then
      match e1.subGProxy, e2.subGProxy with
      | some c1, some c2 => some (c1 + c2)
      | _, _ => e.hoeffding
    else e.hoeffding
  | e => e.hoeffding

/-- `e` is not sub-Gaussian with proxy `c`: `e ∉ L^p` for some `p = 2^k` (`k ≤ 10`), since a
    sub-Gaussian variable has all moments; or a normal draw with `c < σ²`. -/
def subGRefuted (e : Expr) (c : Rat) : Bool :=
  (List.range 11).any (fun k => checkInLpExpr e ((2 : Rat) ^ k) == .refuted) ||
    match e with
    | .draw _ (.normal _ s) => decide (s > 0) && decide (c < s * s)
    | _ => false

/-- Covariance witness between two affine expressions with finite-variance draws. -/
def correlatedWitness (a b : Expr) : Bool :=
  a.isRatAff && b.isRatAff && (a.drawDecls ++ b.drawDecls).all (fun k => k.2.secondMoment.isSome) &&
    covSignWitness (a.drawDecls ++ b.drawDecls) a b

/-- Regressors of a vector-regression design. -/
def DGP.regressors : DGP → Option (List Expr)
  | .linearVec _ xs _ _ _ => some xs
  | .glmVec _ _ xs _ _ => some xs
  | _ => none

/-- Lipschitz constant (sup norm) of `e` as a function of the values of `xs`: `1` at an occurrence of
    an expression of `xs`, `0` for constants, `l₁ + l₂` for sums, `|c| l` under scaling, `l / 4`
    for `σ`, `l` for `tanh`, `sin`, `abs`, `clip` and centring, `max(1, c) l` for `√c ·`; `none`
    for draws outside `xs` and for `exp`, `ncdf`, products and indicators. -/
def Expr.lipConst (xs : List Expr) : Expr → Option Rat
  | e@(.draw _ _) => if e ∈ xs then some 1 else none
  | e@(.const _) => if e ∈ xs then some 1 else some 0
  | e@(.add e1 e2) =>
    if e ∈ xs then some 1 else
      match e1.lipConst xs, e2.lipConst xs with
      | some l1, some l2 => some (l1 + l2)
      | _, _ => none
  | e@(.scale c e1) =>
    if e ∈ xs then some 1 else (e1.lipConst xs).map fun l => (if c < 0 then -c else c) * l
  | e@(.mul _ _) => if e ∈ xs then some 1 else none
  | e@(.logistic e1) => if e ∈ xs then some 1 else (e1.lipConst xs).map (· / 4)
  | e@(.clip e1 _ _) => if e ∈ xs then some 1 else e1.lipConst xs
  | e@(.tanh e1) => if e ∈ xs then some 1 else e1.lipConst xs
  | e@(.exp _) => if e ∈ xs then some 1 else none
  | e@(.sqrtScale c e1) =>
    if e ∈ xs then some 1 else (e1.lipConst xs).map fun l => (if c ≤ 1 then 1 else c) * l
  | e@(.abs e1) => if e ∈ xs then some 1 else e1.lipConst xs
  | e@(.ncdf _) => if e ∈ xs then some 1 else none
  | e@(.sin e1) => if e ∈ xs then some 1 else e1.lipConst xs
  | e@(.ind _ _) => if e ∈ xs then some 1 else none
  | e@(.center e1) => if e ∈ xs then some 1 else e1.lipConst xs

/-- Conservative rational range `(A, B)` containing `0` and every `eta.support` when all
    `etas` have finite intervals; `none` if any `eta` has an infinite endpoint. -/
def etasFiniteRange : List Expr → Option (Rat × Rat)
  | [] => some (0, 0)
  | e :: rest =>
    match e.support, etasFiniteRange rest with
    | ⟨.fin a, .fin b⟩, some (lo, hi) =>
      if a ≤ b then some (if a < lo then a else lo, if b > hi then b else hi)
      else none
    | _, _ => none

/-- Conservative rational lower bound on `softmax(0 :: etas)_k`:
    if every `η_j ∈ [A, B]` (including `η_0 = 0`), then `p_k ≥ 1 / (K · 3^(ceil(B - A)))`. -/
def multinomialOverlapLo (etas : List Expr) : Option Rat :=
  match etasFiniteRange etas with
  | some (lo, hi) =>
    let K : Rat := (etas.length + 1 : Nat)
    let p : Rat := (3 ^ ceilAbs (hi - lo) : Nat)
    some (1 / (K * p))
  | none => none

/-- Sufficient condition that `e > 0` a.s. -/
def Expr.isStrictlyPositive : Expr → Bool
  | .exp e => e.wellFormed
  | e =>
    match e.support.lo with
    | .fin a => e.wellFormed && decide (0 < a)
    | _ => false

/-- Sufficient condition that `e ≥ 0` a.s. -/
def Expr.isNonnegSupport (e : Expr) : Bool :=
  match e.support.lo with
  | .fin a => e.wellFormed && decide (0 ≤ a)
  | _ => false

/-- Number of independent clusters (rows, for designs with i.i.d. rows) of a DGP. -/
def DGP.clusterCount : DGP → Option Nat
  | .iid n _ | .potentialOutcomes n .. | .glm n .. | .banditOPE n .. | .iidVec n _
  | .linearVec n .. | .survivalCox n .. | .multinomialLogit n .. => some n
  | .clustered G .. | .constantBroadcast G .. | .linearClustered G .. => some G
  | .clusterLinear sizes .. => some sizes.length
  | .twoSample n1 n2 _ _ => some (n1 + n2)
  | _ => none

/-- The DGP has fewer than `minG` clusters. -/
def DGP.tooFewClusters (q : DGP) (minG : Nat) : Bool :=
  match q.clusterCount with
  | some G => decide (G < minG)
  | none => false

/-- Verdict on a claimed value of an estimand whose exact value is `computed` (`none` when the
    checker cannot compute it). -/
def valueVerdict (computed : Option Rat) (claimed : Rat) : Verdict :=
  match computed with
  | some t => if t == claimed then .certified else .refuted
  | none => .unknown

def checkAtomic (q : DGP) (c : Contract) : Verdict :=
  match c with
  | .hasSupport lo hi =>
    if !(lo ≤ hi) then .unknown
    else match q.primaryExpr with
    | some e =>
      if !e.wellFormed then .unknown
      else if e.support.subsetOf lo hi then .certified
      else match e with
      | .logistic e1 =>
        -- Any expression charging both tails through logistic has support (0, 1):
        -- fails any strict [lo, hi] ⊂ (0, 1).
        if e1.hasFullSupport && (lo > 0 || hi < 1) then .refuted else .unknown
      | .draw _ d => if d.supportEscapes lo hi then .refuted else .unknown
      | _ => .unknown
    | none => .unknown
  | .inLp p =>
    match q.primaryExpr with
    | some e => checkInLpExpr e p
    | none => .unknown
  | .bounded =>
    match q.primaryExpr with
    | some e => checkBoundedExpr e
    | none => .unknown
  | .rowExchangeable =>
    match q with
    | .iid n e => if n ≥ 1 && e.wellFormed then .certified else .unknown
    | .constantBroadcast G m d => if G ≥ 1 && m ≥ 1 && d.wellFormed then .certified else .unknown
    | .potentialOutcomes n eX eProp eY0 eY1 =>
      if n ≥ 1 && eX.wellFormed && eProp.wellFormed && eY0.wellFormed && eY1.wellFormed
      then .certified else .unknown
    | .twoSample n1 n2 e1 e2 =>
      if n1 ≥ 1 && n2 ≥ 1 && e1 == e2 && e1.wellFormed then .certified
      else if n1 ≥ 1 && n2 ≥ 1 && e1.wellFormed && e2.wellFormed &&
          checkEqualLaw e1 e2 == .certified then .certified
      else if n1 ≥ 1 && n2 ≥ 1 && checkEqualLaw e1 e2 == .refuted then .refuted
      else .unknown
    | .glm n eX eEta _ =>
      if n ≥ 1 && eX.wellFormed && eEta.wellFormed then .certified else .unknown
    | .banditOPE n eProp eReward =>
      if n ≥ 1 && eProp.wellFormed && eReward.wellFormed then .certified else .unknown
    | .iidVec n es => if n ≥ 1 && es.all Expr.wellFormed then .certified else .unknown
    | .linearVec n xs _ _ u =>
      if n ≥ 1 && xs.all Expr.wellFormed && u.wellFormed then .certified else .unknown
    | .survivalCox n xs _ beta eC =>
      if n ≥ 1 && !xs.isEmpty && beta.length == xs.length &&
         xs.all Expr.wellFormed && eC.wellFormed then .certified else .unknown
    | .multinomialLogit n xs etas =>
      if n ≥ 1 && !etas.isEmpty && xs.all Expr.wellFormed && etas.all Expr.wellFormed
      then .certified else .unknown
    | _ => .unknown
  | .clusterIndep minG =>
    if q.tooFewClusters minG then .refuted
    else match q with
    | .iid n e => if n ≥ minG && e.wellFormed then .certified else .unknown
    | .clustered G m _ eC eR =>
      if G ≥ minG && m ≥ 1 && eC.wellFormed && eR.wellFormed then .certified else .unknown
    | .linearClustered G m _ _ _ eX eU eE =>
      if G ≥ minG && m ≥ 1 && eX.wellFormed && eU.wellFormed && eE.wellFormed
      then .certified else .unknown
    | .constantBroadcast G m d =>
      -- Negative test #1: constant broadcast of a non-degenerate draw is exchangeable
      -- but perfectly dependent across clusters when G >= 2!
      if G ≥ 2 && m ≥ 1 && d.nonDegenerate then .refuted else .unknown
    | .clusterLinear sizes _ _ _ x u =>
      if sizes.length ≥ minG && x.wellFormed && u.wellFormed then .certified else .unknown
    | .potentialOutcomes n eX eProp eY0 eY1 =>
      if n ≥ minG && eX.wellFormed && eProp.wellFormed && eY0.wellFormed && eY1.wellFormed
      then .certified else .unknown
    | .twoSample n1 n2 e1 e2 =>
      if n1 ≥ 1 && n2 ≥ 1 && e1 == e2 && n1 + n2 ≥ minG && e1.wellFormed
      then .certified
      else if n1 ≥ 1 && n2 ≥ 1 && n1 + n2 ≥ minG && e1.wellFormed && e2.wellFormed
      then .certified
      else .unknown
    | .glm n eX eEta _ =>
      if n ≥ minG && eX.wellFormed && eEta.wellFormed then .certified else .unknown
    | .banditOPE n eProp eReward =>
      if n ≥ minG && eProp.wellFormed && eReward.wellFormed then .certified else .unknown
    | .iidVec n es => if n ≥ minG && es.all Expr.wellFormed then .certified else .unknown
    | .linearVec n xs _ _ u =>
      if n ≥ minG && xs.all Expr.wellFormed && u.wellFormed then .certified else .unknown
    | .survivalCox n xs _ beta eC =>
      if n ≥ minG && !xs.isEmpty && beta.length == xs.length &&
         xs.all Expr.wellFormed && eC.wellFormed then .certified else .unknown
    | .multinomialLogit n xs etas =>
      if n ≥ minG && !etas.isEmpty && xs.all Expr.wellFormed && etas.all Expr.wellFormed
      then .certified else .unknown
    | _ => .unknown
  | .namedTarget name val =>
    match q with
    | .iid n e =>
      if name == "mean" && n ≥ 1 && e.wellFormed then valueVerdict e.mean val else .unknown
    | .linearClustered G m .cluster _ beta1 eX eU eE =>
      if name == "ols_slope" && G ≥ 2 && m ≥ 1 &&
         eX.wellFormed && eU.wellFormed && eE.wellFormed &&
         checkInLpExpr eX 2 == .certified && eX.isNonDegenerate &&
         checkInLpExpr eU 2 == .certified && eU.isZeroMean &&
         checkInLpExpr eE 2 == .certified && eE.isZeroMean &&
         listsDisjoint eX.drawIds eU.drawIds &&
         listsDisjoint eX.drawIds eE.drawIds
      then valueVerdict (some beta1) val
      else if name == "ols_slope" && refutesOlsSlope eX (.add eU eE) beta1 val then .refuted
      else .unknown
    | .clusterLinear _ _ _ beta1 x u =>
      if name == "ols_slope" && x.wellFormed && u.wellFormed &&
         checkInLpExpr x 2 == .certified && x.isNonDegenerate && exogenous x u
      then valueVerdict (some beta1) val
      else if name == "ols_slope" && refutesOlsSlope x u beta1 val then .refuted
      else .unknown
    | .potentialOutcomes n eX eProp eY0 eY1 =>
      if name == "ate" && n ≥ 1 &&
         eX.wellFormed && eProp.wellFormed && eY0.wellFormed && eY1.wellFormed then
        if eProp.refutesStrictOverlap then .refuted
        else if eProp.hasStrictOverlap then valueVerdict (Expr.diffMean eY1 eY0) val
        else .unknown
      else .unknown
    | .twoSample n1 n2 e1 e2 =>
      if name == "mean_diff" && n1 ≥ 1 && n2 ≥ 1 &&
         e1.wellFormed && e2.wellFormed
      then valueVerdict (Expr.diffMean e1 e2) val else .unknown
    | .glm n eX eEta beta1 =>
      if name == "glm_slope" && n ≥ 1 && eX.wellFormed && eEta.wellFormed then
        match checkBoundedExpr eEta with
        | .certified => valueVerdict (some beta1) val
        | .refuted => .refuted
        | _ => .unknown
      else .unknown
    | .banditOPE n eProp eReward =>
      if name == "policy_value" && n ≥ 1 &&
         eProp.wellFormed && eReward.wellFormed then
        if eProp.refutesStrictOverlap then .refuted
        else if eProp.hasStrictOverlap then valueVerdict eReward.mean val
        else .unknown
      else .unknown
    | .bandit n qs mu pi m =>
      -- Tabular IPW identity `E[π(A|C)/μ(A|C) · m(C,A)] = ∑_c q_c ∑_a π(a|c) m(c,a)` needs
      -- `μ(a|c) > 0` on the support; a supported zero propensity violates overlap.
      if name == "policy_value" && Bandit.wf n qs mu pi m then
        if Bandit.posOnSupport qs mu then
          (if val == Bandit.value qs mu pi m then .certified else .refuted)
        else if Bandit.zeroProp qs mu pi then .refuted else .unknown
      else .unknown
    | _ => .unknown
  | .component _ _ => .unknown
  | .gaussian =>
    match q.primaryExpr with
    | some e => checkGaussianExpr e
    | none => .unknown
  | .jointlyGaussian =>
    match q with
    | .iidVec _ es => checkJointGaussian es
    | _ => .unknown
  | .equalLaw =>
    match q with
    | .twoSample _ _ e1 e2 => checkEqualLaw e1 e2
    | _ => .unknown
  | .equalScale =>
    match q with
    | .twoSample _ _ e1 e2 => checkEqualScale e1 e2
    | _ => .unknown
  | .namedCoef name j v =>
    match q with
    | .linearVec n xs b0 b u =>
      if name == "ols_coef" then checkOlsCoef n xs b0 b u j v
      else if name == "median_coef" then checkMestCoef n xs b0 b u j v
      else .unknown
    | .glmVec n fam xs beta0 beta =>
      -- Canonical-link / NB2 score identification: bounded regressors (all score integrals
      -- exist), affinely independent design, coefficients read off the DGP.
      if name == "glm_coef" && glmVecValid n fam xs beta &&
         xs.all (fun e => checkBoundedExpr e == .certified) && affIndepCheck xs then
        match (beta0 :: beta)[j]? with
        | some b => if b == v then .certified else .refuted
        | none => .unknown
      else .unknown
    | _ => .unknown
  | .huberCoef k j v =>
    match q with
    | .linearVec n xs b0 b u =>
      if decide (0 < k) then checkMestCoef n xs b0 b u j v else .unknown
    | _ => .unknown
  | .conj _ _ => .unknown
  | .designInLp p =>
    match q with
    | .clusterLinear _ _ _ _ x u =>
      match checkInLpExpr x p, checkInLpExpr u p with
      | .certified, .certified => .certified
      | .refuted, _ => .refuted
      | _, .refuted => .refuted
      | _, _ => .unknown
    | _ => .unknown
  | .overlap eta =>
    match q with
    | .bandit n qs mu pi m =>
      if Bandit.wf n qs mu pi m then
        (if decide (0 < eta) && Bandit.overlapGe qs mu eta then .certified else .refuted)
      else .unknown
    | .multinomialLogit n xs etas =>
      if n ≥ 1 && !etas.isEmpty && xs.all Expr.wellFormed && etas.all Expr.wellFormed then
        if !(0 < eta) then .refuted
        else match multinomialOverlapLo etas with
        | some lo => if eta ≤ lo then .certified else .unknown
        | none =>
          match etas with
          | [e1] => if e1.hasFullSupport then .refuted else .unknown
          | _ => .unknown
      else .unknown
    | _ => .unknown
  | .symmetric c =>
    match q.primaryExpr with
    | some e =>
      match e.symCenter with
      | some c' => if c' == c then .certified else .refuted
      | none => .unknown
    | none => .unknown
  | .nullsUniform =>
    match q with
    | .gaussianPValues m mu bs rho => if pvValid m mu bs rho then .certified else .unknown
    | _ => .unknown
  | .prds =>
    match q with
    | .gaussianPValues m mu bs rho =>
      if pvValid m mu bs rho && decide (0 ≤ rho) then .certified
      else if pvValid m mu bs rho && decide (rho < 0) && prdsNegWitness m mu bs then .refuted
      else .unknown
    | _ => .unknown
  | .stationary =>
    match q with
    | .ar1 n phi eps =>
      if n ≥ 1 && eps.wellFormed then
        if decide (-1 < phi) && decide (phi < 1) then
          match checkInLpExpr eps 2 with
          | .certified => .certified
          | .refuted => .refuted
          | _ => .unknown
        else .refuted
      else .unknown
    | _ => .unknown
  | .indepCensoring =>
    match q with
    | .survivalCox n xs beta0 beta eC =>
      if n ≥ 1 && !xs.isEmpty && beta.length == xs.length &&
         xs.all Expr.wellFormed && eC.wellFormed then
        let eta := linPredExpr beta0 beta xs
        match checkBoundedExpr eta with
        | .certified =>
          if condIndepSplit [eC] [coxEventTime beta0 beta xs] xs && eC.isNonnegSupport
          then .certified else .unknown
        | .refuted => .refuted
        | _ => .unknown
      else .unknown
    | _ => .unknown
  | .weightedExchangeable =>
    match q with
    | .weightedCovShift n eX eW =>
      if n ≥ 1 && eX.wellFormed && eW.wellFormed then
        match checkInLpExpr eW 1 with
        | .certified => if eW.isStrictlyPositive then .certified else .unknown
        | .refuted => .refuted
        | _ => .unknown
      else .unknown
    | _ => .unknown
  | .condIndep as bs cs =>
    if condIndepSplit as bs cs then .certified
    else if condIndepRefute as bs cs || covRefute as bs cs then .refuted
    else .unknown
  | .meanIndep e cs m =>
    match meanGiven cs e with
    | some m' => if m' == m then .certified else .refuted
    | none => .unknown
  | .clusterCondIndep cs => if clusterCondIndepSplit q cs then .certified else .unknown
  | .nonDegenerate =>
    match q.primaryExpr with
    | some e =>
      if e.isNonDegenerate then .certified else if e.drawIds.isEmpty then .refuted else .unknown
    | none => .unknown
  | .correlated a b =>
    if correlatedWitness a b then .certified
    else if listsDisjoint a.drawIds b.drawIds then .refuted else .unknown
  | .fullRankDesign =>
    match q.regressors with
    | some xs => if affIndepCheck xs then .certified else if regSingular xs then .refuted else .unknown
    | none => .unknown
  | .subGaussian c =>
    match q.primaryExpr with
    | some e =>
      match e.subGProxy with
      | some p => if p ≤ c then .certified else if subGRefuted e c then .refuted else .unknown
      | none => if subGRefuted e c then .refuted else .unknown
    | none => .unknown
  | .noAtoms =>
    match q.primaryExpr with
    | some e => if e.isAtomless then .certified else if e.isFiniteValued then .refuted else .unknown
    | none => .unknown
  | .lipschitz e xs L =>
    match e.lipConst xs with
    | some l => if l ≤ L then .certified else .unknown
    | none => .unknown
  | .dependent as bs cs =>
    if condIndepRefute as bs cs || covRefute as bs cs then .certified
    else if condIndepSplit as bs cs then .refuted else .unknown

def checkValid (q : DGP) : Contract → Verdict
  | .conj c1 c2 =>
    match checkValid q c1, checkValid q c2 with
    | .certified, .certified => .certified
    | .refuted, _ => .refuted
    | _, .refuted => .refuted
    | _, _ => .unknown
  | .component j c =>
    match q with
    | .iidVec n es =>
      match es[j]? with
      | some e => checkValid (.iid n e) c
      | none => .unknown
    | _ => .unknown
  | c => checkAtomic q c

/-- Top-level executable checker: validates the entire query first, DGP and contract
    expressions alike (returning `.invalidInput` on malformed ASTs, conflicting draw-ID
    declarations, including the draws a design generates implicitly, or `Center(e)`
    sub-expressions proved non-integrable, and `.unknown` if a `Center(e)` sub-expression's
    `L^1` integrability cannot be established). -/
def check (q : DGP) (c : Contract) : Verdict :=
  if !q.valid || !c.valid ||
      !declsConsistent (q.drawDecls ++ q.implicitDecls ++ c.drawDecls) then .invalidInput
  else match combineCenterStatus q.centersStatus (listCentersStatus c.exprs) with
    | .refuted | .invalidInput => .invalidInput
    | .unknown => .unknown
    | .certified => checkValid q c

end DGPType
