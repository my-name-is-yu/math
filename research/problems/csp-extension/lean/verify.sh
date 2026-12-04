#!/bin/sh
# Rebuild the extension into an empty directory and audit the trusted axioms.
set -eu
if [ "$#" -ne 1 ]; then
  echo "usage: $0 /path/to/formal-math/eth" >&2
  exit 2
fi
ext=$(CDPATH='' cd -- "$(dirname -- "$0")" && pwd -P)
eth=$(CDPATH='' cd -- "$1" && pwd -P)
rev=16a5ce41304fcdaea4e0be7c132e1c361dc26da5
if [ "$(git -C "$eth" rev-parse HEAD)" != "$rev" ] ||
   [ -n "$(git -C "$eth" status --porcelain --untracked-files=normal)" ]; then
  echo "Expected the clean, pinned formal-math checkout $rev" >&2
  exit 1
fi
out=$(mktemp -d "${TMPDIR:-/tmp}/r3-extension.XXXXXX")
trap 'rm -rf -- "$out"' EXIT
cd "$eth"
lake env sh -eu -c '
  out=$1
  cd "$2"
  export LEAN_PATH="$out:$LEAN_PATH"
  for mod in Upstream WeightedCSP Blocks Wires Input Access Reader Correct Counted Rate Envelope Prepare Compile Serial Encode Factors Raw Normalize Main Ordinary Corollary Theorem PermanentStatement PermanentInversions PermanentMinor PermanentRing PermanentLabels PermanentLayer PermanentChains PermanentShape PermanentPacking PermanentCalls PermanentResidues PermanentReduction PermanentScalar PermanentBorder PermanentHostArithmetic PermanentHostMatrix PermanentJobs PermanentLayout PermanentBatch PermanentProgram PermanentProgramCorrect PermanentProgramTable PermanentProgramPoly PermanentPrefix PermanentExecution PermanentFinish PermanentBudget PermanentRate PermanentCounter PermanentTimeArithmetic PermanentFinite Permanent GraphHomStatement GraphHomValue GraphHomEncode GraphHomRate GraphHom GraphHomGraphs GraphHomExamples UniformStatement UniformReindex UniformJobs UniformMux UniformDirect UniformDirectMachine UniformDirectTime UniformWire UniformSmall UniformPacked UniformPorts UniformWirePoly UniformValid UniformCells UniformWireBudget UniformPackedJobs UniformRaw UniformWireTime UniformDecode UniformIncidence UniformRate UniformBijection UniformRouting UniformScalar UniformFactors UniformTerms PermanentUniform HafnianStatement HafnianExpansion HafnianExamples HafnianMatchings HafnianComplement HafnianLaplace HafnianWick HafnianJacobi HafnianSigns HafnianHost HafnianPivots HafnianInterpolate HafnianTransport HafnianShapes HafnianTables HafnianNumeric HafnianNumericPoly HafnianCalls HafnianAdvice HafnianProgram HafnianProgramPoly HafnianProgramCorrect HafnianRun HafnianCounter HafnianBudget Hafnian; do
    echo "Checking $mod" >&2
    lean -DwarningAsError=true -o "$out/$mod.olean" "$mod.lean" >&2
  done
  for mod in Audit AuditExtension AuditPermanent AuditGraphHom AuditUniform AuditHafnian; do
    lean -DwarningAsError=true "$mod.lean" > "$out/$mod.log"
    cat "$out/$mod.log"
  done
' verify "$out" "$ext"
python3 - "$out" "$ext" <<'PY'
import pathlib, re, sys
out, ext = map(pathlib.Path, sys.argv[1:])
allowed = {"propext", "Classical.choice", "Quot.sound"}
for mod in ("Audit", "AuditExtension", "AuditPermanent", "AuditGraphHom", "AuditUniform", "AuditHafnian"):
    expected = re.findall(r"^#print axioms (\S+)$", (ext / f"{mod}.lean").read_text(), re.M)
    data = (out / f"{mod}.log").read_text()
    rows = re.findall(r"'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)", data)
    if [name for name, _ in rows] != expected:
        sys.exit(f"{mod}: missing or unexpected audit entry")
    for name, ax in rows:
        actual = {s.strip() for s in ax.split(",") if s.strip()}
        if actual - allowed or (mod == "Audit" and actual != allowed):
            sys.exit(f"{name}: unexpected axioms {actual}")
    print(f"{mod}: {len(rows)} declarations passed", file=sys.stderr)
PY
python3 "$ext/check/permanent.py"
