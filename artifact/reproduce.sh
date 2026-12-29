#!/usr/bin/env bash
# Reproduce the checks and measurements of the paper. Runs in the container (/artifact) or on a
# host that has elan and uv, when invoked from a checkout (artifact/reproduce.sh).
# Exit status is non-zero if any step fails.
set -euo pipefail

HERE="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
if [ -d "$HERE/lean" ]; then ROOT="$HERE"; else ROOT="$(cd "$HERE/.." && pwd)"; fi
LEAN="$ROOT/lean"
PY="$ROOT/python"
EVAL="$ROOT/eval"
export PATH="${ELAN_HOME:-$HOME/.elan}/bin:$HOME/.elan/bin:$PATH"

T0=$SECONDS
STEP=""
begin() { STEP="$1"; STEP_T=$SECONDS; printf '\n==== [%s] ====\n' "$1"; }
end()   { printf -- '---- [%s] OK (%ds)\n' "$STEP" $((SECONDS - STEP_T)); }
trap 'rc=$?; [ $rc -ne 0 ] && printf "\n!!!! FAILED in step: %s (exit %d)\n" "$STEP" "$rc" >&2' EXIT

# ---------------------------------------------------------------------------------------------
begin "1/5 lake build (all proofs + dgptype-check)"
(cd "$LEAN" && lake build)
[ -x "$LEAN/.lake/build/bin/dgptype-check" ] || { echo "dgptype-check binary missing"; exit 1; }
end

# ---------------------------------------------------------------------------------------------
begin "2/5 axiom audit (AxiomAudit.lean)"
AUDIT="$(mktemp)"
(cd "$LEAN" && lake env lean AxiomAudit.lean) | tee "$AUDIT"
expected=$(grep -c '^#print axioms' "$LEAN/AxiomAudit.lean")
seen=$(grep -Ec "depends on axioms|does not depend on any axioms" "$AUDIT" || true)
[ "$expected" -gt 0 ] && [ "$seen" -eq "$expected" ] \
  || { echo "audit output has $seen axiom reports, expected $expected"; exit 1; }
if grep -q 'sorryAx' "$AUDIT"; then echo "sorryAx found in axiom audit"; exit 1; fi
# every line must be a clean report whose axioms are within the standard three
if grep -Ev "depends on axioms: \[|does not depend on any axioms" "$AUDIT" | grep -q .; then
  echo "unexpected output from the axiom audit (error or warning)"; exit 1
fi
bad=$(grep -o 'axioms: \[.*\]' "$AUDIT" | sed 's/^axioms: \[//; s/\]$//' | tr ',' '\n' \
        | sed 's/^ *//; s/ *$//' | grep -v '^$' | grep -Evx 'propext|Classical\.choice|Quot\.sound' || true)
[ -z "$bad" ] || { echo "non-standard axioms: $bad"; exit 1; }
printf '%s theorems audited; only propext, Classical.choice, Quot.sound used.\n' "$expected"
rm -f "$AUDIT"
end

# ---------------------------------------------------------------------------------------------
begin "3/5 no sorry / admit / native_decide in DGPType/ (comments and strings ignored)"
(cd "$PY" && uv run python - "$LEAN" <<'PYEOF'
import pathlib, re, sys

def strip(src: str) -> str:
    """Remove Lean comments (nested /- -/, line --) and string literals."""
    out, i, n, depth = [], 0, len(src), 0
    while i < n:
        two = src[i:i + 2]
        if depth:
            if two == "/-": depth += 1; i += 2
            elif two == "-/": depth -= 1; i += 2
            else: i += 1
        elif two == "/-": depth = 1; i += 2
        elif two == "--":
            while i < n and src[i] != "\n": i += 1
        elif src[i] == '"':
            i += 1
            while i < n and src[i] != '"': i += 2 if src[i] == "\\" else 1
            i += 1
        else: out.append(src[i]); i += 1
    return "".join(out)

pat = re.compile(r"\b(sorry|sorryAx|admit|native_decide)\b")
root = pathlib.Path(sys.argv[1])
files = sorted((root / "DGPType").rglob("*.lean")) + [root / "DGPType.lean", root / "Main.lean"]
bad = []
for f in files:
    for no, line in enumerate(strip(f.read_text()).splitlines(), 1):
        if pat.search(line): bad.append(f"{f.relative_to(root)}:{no}: {line.strip()}")
print(f"scanned {len(files)} Lean files")
if bad:
    print("\n".join(bad)); sys.exit(1)
PYEOF
)
end

# ---------------------------------------------------------------------------------------------
begin "4/5 tests: dgptype package"
(cd "$PY" && uv run pytest -q)
end

# ---------------------------------------------------------------------------------------------
begin "5/5 evaluation scripts (RQ1-RQ3, motivating example, case study)"
run_eval() {  # name, working dir, script
  [ -f "$3" ] || { echo "-- $1: $3 not found"; exit 1; }
  echo "-- $1"; (cd "$2" && uv run python "$3")
}
run_eval "RQ1/RQ2 (soundness + expressiveness)"          "$PY" "$EVAL/rq1_rq2.py"
run_eval "RQ3 (checker latency)"                         "$PY" "$EVAL/rq3_latency.py"
run_eval "Motivating example (coverage, Section 3)"      "$PY" "$EVAL/mistarget.py"
run_eval "Sampling plan latency and seeded outputs"     "$PY" "$EVAL/sampling.py"
run_eval "Case study (ten published simulation designs)" "$PY" "$EVAL/rq5_literature.py"
end

echo
echo "All steps passed in $((SECONDS - T0))s."
echo "Results (JSON + LaTeX table fragments): $EVAL/results/"
ls -1 "$EVAL/results" 2>/dev/null || echo "(no results directory yet)"
