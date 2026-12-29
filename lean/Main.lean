import Lean.Data.Json
import DGPType.Sampling

open Lean (Json)
open DGPType

/-!
# dgptype-check CLI

Reads a canonical JSON request `{"dgp": ..., "contract": ...}` from stdin,
runs the Lean-verified executable checker `DGPType.check`, and prints a JSON
response `{"verdict": "CERTIFIED" | "UNKNOWN" | "REFUTED" | "INVALID_INPUT"}` to stdout.
-/

private def parseRat (j : Json) : Except String Rat := do
  match j with
  | Json.num n =>
    -- In Lean's JsonNumber, value = mantissa * 10^(-exponent) where exponent : Nat
    let d : Nat := 10 ^ n.exponent
    pure ((n.mantissa : Rat) / (d : Rat))
  | Json.obj _ =>
    let num ← (← j.getObjVal? "num").getInt?
    let den ← (← j.getObjVal? "den").getNat?
    if den == 0 then throw "rational denominator cannot be 0"
    pure ((num : Rat) / (den : Rat))
  | _ => throw s!"expected rational number or object with num/den, got {j.compress}"

private def parseRatList (j : Json) : Except String (List Rat) := do
  (← j.getArr?).toList.mapM parseRat

private def parseRatTable (j : Json) : Except String (List (List Rat)) := do
  (← j.getArr?).toList.mapM parseRatList

private def parseDist (j : Json) : Except String Dist := do
  let kind ← (← j.getObjVal? "kind").getStr?
  match kind with
  | "normal" =>
    pure (.normal (← parseRat (← j.getObjVal? "mu")) (← parseRat (← j.getObjVal? "sigma")))
  | "trunc_normal" =>
    pure (.truncNormal
      (← parseRat (← j.getObjVal? "mu"))
      (← parseRat (← j.getObjVal? "sigma"))
      (← parseRat (← j.getObjVal? "a"))
      (← parseRat (← j.getObjVal? "b")))
  | "student_t" =>
    pure (.studentT (← parseRat (← j.getObjVal? "nu")))
  | "uniform" =>
    pure (.uniform (← parseRat (← j.getObjVal? "a")) (← parseRat (← j.getObjVal? "b")))
  | "bernoulli" =>
    pure (.bernoulli (← parseRat (← j.getObjVal? "p")))
  | "gamma" =>
    pure (.gamma (← parseRat (← j.getObjVal? "k")))
  | "categorical" =>
    pure (.categorical (← parseRatList (← j.getObjVal? "probs")))
  | other => throw s!"unknown dist kind: {other}"

private partial def parseExpr (j : Json) : Except String Expr := do
  let kind ← (← j.getObjVal? "kind").getStr?
  match kind with
  | "draw" =>
    pure (.draw (← (← j.getObjVal? "id").getStr?) (← parseDist (← j.getObjVal? "dist")))
  | "const" =>
    pure (.const (← parseRat (← j.getObjVal? "c")))
  | "add" =>
    pure (.add (← parseExpr (← j.getObjVal? "e1")) (← parseExpr (← j.getObjVal? "e2")))
  | "scale" =>
    pure (.scale (← parseRat (← j.getObjVal? "c")) (← parseExpr (← j.getObjVal? "e")))
  | "mul" =>
    pure (.mul (← parseExpr (← j.getObjVal? "e1")) (← parseExpr (← j.getObjVal? "e2")))
  | "logistic" =>
    pure (.logistic (← parseExpr (← j.getObjVal? "e")))
  | "clip" =>
    pure (.clip (← parseExpr (← j.getObjVal? "e"))
      (← parseRat (← j.getObjVal? "a")) (← parseRat (← j.getObjVal? "b")))
  | "tanh" =>
    pure (.tanh (← parseExpr (← j.getObjVal? "e")))
  | "exp" =>
    pure (.exp (← parseExpr (← j.getObjVal? "e")))
  | "sqrt_scale" =>
    pure (.sqrtScale (← parseRat (← j.getObjVal? "c")) (← parseExpr (← j.getObjVal? "e")))
  | "abs" =>
    pure (.abs (← parseExpr (← j.getObjVal? "e")))
  | "ncdf" =>
    pure (.ncdf (← parseExpr (← j.getObjVal? "e")))
  | "sin" =>
    pure (.sin (← parseExpr (← j.getObjVal? "e")))
  | "ind" =>
    pure (.ind (← parseExpr (← j.getObjVal? "e")) (← parseRat (← j.getObjVal? "c")))
  | "center" =>
    pure (.center (← parseExpr (← j.getObjVal? "e")))
  | other => throw s!"unknown expr kind: {other}"

private def parseXLevel (j : Json) : Except String XLevel := do
  match ← j.getStr? with
  | "cluster" => pure .cluster
  | "within_cluster" => pure .withinCluster
  | other => throw s!"unknown x_level: {other}"

private def parseGlmFamily (j : Json) : Except String GlmFamily := do
  let kind ← (← j.getObjVal? "kind").getStr?
  match kind with
  | "binomial_logit" => pure .binomialLogit
  | "poisson_log" => pure .poissonLog
  | "nb2_log" => pure (.nb2Log (← parseRat (← j.getObjVal? "theta")))
  | other => throw s!"unknown glm family: {other}"

private def parseDGP (j : Json) : Except String DGP := do
  let kind ← (← j.getObjVal? "kind").getStr?
  match kind with
  | "scalar" => pure (.scalar (← parseExpr (← j.getObjVal? "expr")))
  | "iid" =>
    pure (.iid (← (← j.getObjVal? "n").getNat?) (← parseExpr (← j.getObjVal? "expr")))
  | "clustered" =>
    pure (.clustered
      (← (← j.getObjVal? "G").getNat?)
      (← (← j.getObjVal? "m").getNat?)
      (← parseXLevel (← j.getObjVal? "x_level"))
      (← parseExpr (← j.getObjVal? "e_cluster"))
      (← parseExpr (← j.getObjVal? "e_row")))
  | "constant_broadcast" =>
    pure (.constantBroadcast
      (← (← j.getObjVal? "G").getNat?)
      (← (← j.getObjVal? "m").getNat?)
      (← parseDist (← j.getObjVal? "dist")))
  | "linear_clustered" =>
    pure (.linearClustered
      (← (← j.getObjVal? "G").getNat?)
      (← (← j.getObjVal? "m").getNat?)
      (← parseXLevel (← j.getObjVal? "x_level"))
      (← parseRat (← j.getObjVal? "beta0"))
      (← parseRat (← j.getObjVal? "beta1"))
      (← parseExpr (← j.getObjVal? "e_x"))
      (← parseExpr (← j.getObjVal? "e_u"))
      (← parseExpr (← j.getObjVal? "e_e")))
  | "propensity_model" =>
    pure (.propensityModel
      (← parseExpr (← j.getObjVal? "e_x"))
      (← parseExpr (← j.getObjVal? "e_prop")))
  | "cluster_linear" =>
    let sizes ← (← (← j.getObjVal? "sizes").getArr?).toList.mapM (·.getNat?)
    let ids ← (← (← j.getObjVal? "cluster_ids").getArr?).toList.mapM (·.getStr?)
    pure (.clusterLinear sizes ids
      (← parseRat (← j.getObjVal? "beta0"))
      (← parseRat (← j.getObjVal? "beta1"))
      (← parseExpr (← j.getObjVal? "x"))
      (← parseExpr (← j.getObjVal? "u")))
  | "potential_outcomes" =>
    pure (.potentialOutcomes
      (← (← j.getObjVal? "n").getNat?)
      (← parseExpr (← j.getObjVal? "e_x"))
      (← parseExpr (← j.getObjVal? "e_prop"))
      (← parseExpr (← j.getObjVal? "e_y0"))
      (← parseExpr (← j.getObjVal? "e_y1")))
  | "two_sample" =>
    pure (.twoSample
      (← (← j.getObjVal? "n1").getNat?)
      (← (← j.getObjVal? "n2").getNat?)
      (← parseExpr (← j.getObjVal? "e1"))
      (← parseExpr (← j.getObjVal? "e2")))
  | "glm" =>
    pure (.glm
      (← (← j.getObjVal? "n").getNat?)
      (← parseExpr (← j.getObjVal? "e_x"))
      (← parseExpr (← j.getObjVal? "e_eta"))
      (← parseRat (← j.getObjVal? "beta1")))
  | "bandit_ope" =>
    pure (.banditOPE
      (← (← j.getObjVal? "n").getNat?)
      (← parseExpr (← j.getObjVal? "e_prop"))
      (← parseExpr (← j.getObjVal? "e_reward")))
  | "bandit" =>
    pure (.bandit
      (← (← j.getObjVal? "n").getNat?)
      (← parseRatList (← j.getObjVal? "context_probs"))
      (← parseRatTable (← j.getObjVal? "logging"))
      (← parseRatTable (← j.getObjVal? "target"))
      (← parseRatTable (← j.getObjVal? "reward_means")))
  | "gaussian_pvalues" =>
    let mu ← (← (← j.getObjVal? "mu").getArr?).toList.mapM parseRat
    let sizes ← (← (← j.getObjVal? "block_sizes").getArr?).toList.mapM (·.getNat?)
    pure (.gaussianPValues
      (← (← j.getObjVal? "m").getNat?) mu sizes
      (← parseRat (← j.getObjVal? "rho")))
  | "iid_vec" =>
    pure (.iidVec
      (← (← j.getObjVal? "n").getNat?)
      (← (← (← j.getObjVal? "exprs").getArr?).toList.mapM parseExpr))
  | "linear_vec" =>
    pure (.linearVec
      (← (← j.getObjVal? "n").getNat?)
      (← (← (← j.getObjVal? "xs").getArr?).toList.mapM parseExpr)
      (← parseRat (← j.getObjVal? "beta0"))
      (← parseRatList (← j.getObjVal? "beta"))
      (← parseExpr (← j.getObjVal? "u")))
  | "glm_vec" =>
    pure (.glmVec
      (← (← j.getObjVal? "n").getNat?)
      (← parseGlmFamily (← j.getObjVal? "family"))
      (← (← (← j.getObjVal? "xs").getArr?).toList.mapM parseExpr)
      (← parseRat (← j.getObjVal? "beta0"))
      (← (← (← j.getObjVal? "beta").getArr?).toList.mapM parseRat))
  | "ar1" =>
    pure (.ar1
      (← (← j.getObjVal? "n").getNat?)
      (← parseRat (← j.getObjVal? "phi"))
      (← parseExpr (← j.getObjVal? "eps")))
  | "survival_cox" =>
    pure (.survivalCox
      (← (← j.getObjVal? "n").getNat?)
      (← (← (← j.getObjVal? "xs").getArr?).toList.mapM parseExpr)
      (← parseRat (← j.getObjVal? "beta0"))
      (← parseRatList (← j.getObjVal? "beta"))
      (← parseExpr (← j.getObjVal? "e_censor")))
  | "multinomial_logit" =>
    pure (.multinomialLogit
      (← (← j.getObjVal? "n").getNat?)
      (← (← (← j.getObjVal? "xs").getArr?).toList.mapM parseExpr)
      (← (← (← j.getObjVal? "etas").getArr?).toList.mapM parseExpr))
  | "weighted_cov_shift" =>
    pure (.weightedCovShift
      (← (← j.getObjVal? "n").getNat?)
      (← parseExpr (← j.getObjVal? "e_x"))
      (← parseExpr (← j.getObjVal? "e_w")))
  | other => throw s!"unknown dgp kind: {other}"

private partial def parseContract (j : Json) : Except String Contract := do
  let kind ← (← j.getObjVal? "kind").getStr?
  match kind with
  | "has_support" =>
    pure (.hasSupport (← parseRat (← j.getObjVal? "lo")) (← parseRat (← j.getObjVal? "hi")))
  | "in_lp" =>
    pure (.inLp (← parseRat (← j.getObjVal? "p")))
  | "bounded" => pure .bounded
  | "row_exchangeable" => pure .rowExchangeable
  | "cluster_indep" => pure (.clusterIndep (← (← j.getObjVal? "min_G").getNat?))
  | "named_target" =>
    pure (.namedTarget (← (← j.getObjVal? "name").getStr?) (← parseRat (← j.getObjVal? "val")))
  | "conj" =>
    pure (.conj (← parseContract (← j.getObjVal? "c1")) (← parseContract (← j.getObjVal? "c2")))
  | "design_in_lp" =>
    pure (.designInLp (← parseRat (← j.getObjVal? "p")))
  | "overlap" =>
    pure (.overlap (← parseRat (← j.getObjVal? "eta")))
  | "symmetric" => pure (.symmetric (← parseRat (← j.getObjVal? "center")))
  | "nulls_uniform" => pure .nullsUniform
  | "prds" => pure .prds
  | "component" =>
    pure (.component (← (← j.getObjVal? "j").getNat?) (← parseContract (← j.getObjVal? "contract")))
  | "gaussian" => pure .gaussian
  | "jointly_gaussian" => pure .jointlyGaussian
  | "equal_law" => pure .equalLaw
  | "equal_scale" => pure .equalScale
  | "named_coef" =>
    pure (.namedCoef (← (← j.getObjVal? "name").getStr?) (← (← j.getObjVal? "j").getNat?)
      (← parseRat (← j.getObjVal? "val")))
  | "huber_coef" =>
    pure (.huberCoef (← parseRat (← j.getObjVal? "k")) (← (← j.getObjVal? "j").getNat?)
      (← parseRat (← j.getObjVal? "val")))
  | "stationary" => pure .stationary
  | "indep_censoring" => pure .indepCensoring
  | "weighted_exchangeable" => pure .weightedExchangeable
  | "cond_indep" =>
    let exprs (key : String) : Except String (List Expr) := do
      (← (← j.getObjVal? key).getArr?).toList.mapM parseExpr
    pure (.condIndep (← exprs "as") (← exprs "bs") (← exprs "cs"))
  | "mean_indep" =>
    pure (.meanIndep (← parseExpr (← j.getObjVal? "e"))
      (← (← (← j.getObjVal? "cs").getArr?).toList.mapM parseExpr) (← parseRat (← j.getObjVal? "m")))
  | "cluster_cond_indep" =>
    pure (.clusterCondIndep (← (← (← j.getObjVal? "cs").getArr?).toList.mapM parseExpr))
  | "non_degenerate" => pure .nonDegenerate
  | "correlated" => pure (.correlated (← parseExpr (← j.getObjVal? "a")) (← parseExpr (← j.getObjVal? "b")))
  | "full_rank_design" => pure .fullRankDesign
  | "sub_gaussian" => pure (.subGaussian (← parseRat (← j.getObjVal? "c")))
  | "no_atoms" => pure .noAtoms
  | "lipschitz" =>
    pure (.lipschitz (← parseExpr (← j.getObjVal? "e"))
      (← (← (← j.getObjVal? "xs").getArr?).toList.mapM parseExpr) (← parseRat (← j.getObjVal? "L")))
  | "dependent" =>
    let exprs (key : String) : Except String (List Expr) := do
      (← (← j.getObjVal? key).getArr?).toList.mapM parseExpr
    pure (.dependent (← exprs "as") (← exprs "bs") (← exprs "cs"))
  | other => throw s!"unknown contract kind: {other}"

private def verdictToStr : Verdict → String
  | .certified => "CERTIFIED"
  | .unknown => "UNKNOWN"
  | .refuted => "REFUTED"
  | .invalidInput => "INVALID_INPUT"

private def parseRequest (input : String) : Except String (DGP × Contract) := do
  let j ← Json.parse input
  let dgp ← parseDGP (← j.getObjVal? "dgp")
  let contract ← parseContract (← j.getObjVal? "contract")
  pure (dgp, contract)

/-- Single request on stdin (default mode). -/
private def runSingle : IO UInt32 := do
  let stdin ← IO.getStdin
  let input ← stdin.readToEnd
  match parseRequest input with
  | .error err =>
    let out := Json.mkObj [("error", Json.str err)]
    IO.println out.compress
    pure 1
  | .ok (dgp, contract) =>
    let v := check dgp contract
    let out := Json.mkObj [("verdict", Json.str (verdictToStr v))]
    IO.println out.compress
    pure 0

/-- `--batch`: one request per stdin line; one JSON line per request with the verdict and
    monotonic-clock timings of parsing (JSON + AST construction) and of `check` alone.
    Each pure computation is run inside `IO.lazyPure` between the two timestamps and its result
    is consumed (matched) before the next timestamp, so it cannot be hoisted or deferred. -/
private partial def runBatch : IO UInt32 := do
  let stdin ← IO.getStdin
  let stdout ← IO.getStdout
  let mut failures : UInt32 := 0
  repeat
    let line ← stdin.getLine
    if line.isEmpty then break
    let line := line.trimAscii.toString
    if line.isEmpty then continue
    let t0 ← IO.monoNanosNow
    let parsed ← IO.lazyPure fun _ => parseRequest line
    match parsed with
    | .error err =>
      stdout.putStrLn (Json.mkObj [("error", Json.str err)]).compress
      failures := failures + 1
    | .ok (dgp, contract) =>
      let t1 ← IO.monoNanosNow
      let v ← IO.lazyPure fun _ => check dgp contract
      let vs := verdictToStr v
      let t2 ← IO.monoNanosNow
      let out := Json.mkObj
        [("verdict", Json.str vs),
         ("parse_ns", Json.num (t1 - t0)),
         ("check_ns", Json.num (t2 - t1))]
      stdout.putStrLn out.compress
  stdout.flush
  pure (if failures == 0 then 0 else 1)

-- The sampling wire format uses positional constructors and exact rational strings.
private def rat (x : Rat) : Json := .str s!"{x.num}/{x.den}"

private def distJson : Dist → Json
  | .normal m s => .arr #[.str "normal", rat m, rat s]
  | .truncNormal m s a b => .arr #[.str "trunc_normal", rat m, rat s, rat a, rat b]
  | .studentT n => .arr #[.str "student_t", rat n]
  | .uniform a b => .arr #[.str "uniform", rat a, rat b]
  | .bernoulli p => .arr #[.str "bernoulli", rat p]
  | .gamma k => .arr #[.str "gamma", rat k]
  | .categorical ps => .arr #[.str "categorical", .arr (ps.map rat).toArray]

private def exprJson : Expr → Json
  | .draw id _ => .arr #[.str "draw", .str id]
  | .const c => .arr #[.str "const", rat c]
  | .add a b => .arr #[.str "add", exprJson a, exprJson b]
  | .scale c e => .arr #[.str "scale", rat c, exprJson e]
  | .mul a b => .arr #[.str "mul", exprJson a, exprJson b]
  | .logistic e => .arr #[.str "logistic", exprJson e]
  | .clip e a b => .arr #[.str "clip", exprJson e, rat a, rat b]
  | .tanh e => .arr #[.str "tanh", exprJson e]
  | .exp e => .arr #[.str "exp", exprJson e]
  | .sqrtScale c e => .arr #[.str "sqrt_scale", rat c, exprJson e]
  | .abs e => .arr #[.str "abs", exprJson e]
  | .ncdf e => .arr #[.str "ncdf", exprJson e]
  | .sin e => .arr #[.str "sin", exprJson e]
  | .ind e c => .arr #[.str "ind", exprJson e, rat c]
  | .center e => .arr #[.str "center", exprJson e]

private def samplePlan (input : String) : Except String Json := do
  let q ← parseDGP (← Json.parse input)
  unless q.valid do throw "invalid sampling design or draw declarations"
  let some d := q.design | throw "no row design"
  let p := Sampling.compile d
  let draws := p.draws.map fun k =>
    let op := match p.access k with
      | .broadcast => "broadcast"
      | .gather => "gather"
      | .direct => "direct"
    Json.arr #[.str k.1, distJson k.2, .str op]
  -- Don't send one integer per row for IID and balanced designs.
  let sizes := if p.sizes.all (· == p.sizes.headD 0) then
    [p.sizes.headD 0] else p.sizes
  return Json.mkObj [("groups", Lean.toJson p.sizes.length), ("sizes", Lean.toJson sizes),
    ("draws", .arr draws.toArray), ("x", exprJson p.x), ("y", exprJson p.y)]

def main (args : List String) : IO UInt32 :=
  match args with
  | [] => runSingle
  | ["--batch"] => runBatch
  | ["--sample-plan"] => do
    match samplePlan (← (← IO.getStdin).readToEnd) with
    | .ok plan => IO.println plan.compress; pure 0
    | .error err => IO.eprintln err; pure 1
  | _ => do
    IO.eprintln "usage: dgptype-check [--batch | --sample-plan]"
    pure 2
