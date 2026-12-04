#!/bin/sh
# Rebuild the finite certificates and the quantified bar-to-matrix reduction in a fresh directory.
set -eu
src=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
project=$(CDPATH='' cd "$src/../../../.." && pwd -P)
deps=${MATHLIB_LEAN_PATH:-}
if [ -z "$deps" ]; then
  cd "$project"
  deps=$(lake env printenv LEAN_PATH)
fi
# Lake 4.19 can return paths relative to the project, before the cd below.
deps=$(python3 -c 'import os, sys; print(os.pathsep.join(os.path.abspath(p) for p in sys.argv[1].split(os.pathsep) if p))' "$deps")
build=$(mktemp -d)
trap 'rm -rf "$build"' EXIT
export LEAN_PATH="$build:$deps"
cd "$src"
for module in Classes39 ClassesWire39 ClassesSpiral39 \
  SignLayers QTaylor19 QDual19 EvenPair37 EvenSwitch37 Order38 OrderStair38 \
  ClassesEvent40 ClassesRails40 ClassesOrder40 ClassesMatrix40 ClassesCount40 ClassesBars40 \
  ClassesPad40 ClassesCounting40 ClassesTwist40 ClassesGeometry40 ClassesSpiralMatrix40 \
  ClassesFinal40 ClassesSize40 ClassesDrawing40 ClassesFrame41 ClassesTransport41 ClassesSign41 ClassesSeeds41 ClassesStretch41 ClassesWindow41 ClassesInverse41 \
  ClassesLanes41 ClassesAxes41 ClassesBoard41 ClassesLocal41 ClassesColors41 ClassesSharp41 ClassesTall41 \
  ClassesHeightPlan41 ClassesSpWindow41 ClassesTile41 ClassesReduction41 ClassesCorner41 \
  ClassesRead41 ClassesSimple41 ClassesInflate41 ClassesCert441 ClassesCert541 ClassesCert641 ClassesCert741 ClassesCert841 ClassesCert941 ClassesTarget41 \
  ClassesBox39 ClassesLocal42 ClassesTemplate42 ClassesWalk42 ClassesOrders42 ClassesGeometry42 ClassesMatching42 \
  ClassesBounds42 ClassesEven42 ClassesGood42 ClassesBad42 ClassesReduction42 ClassesHeight42 ClassesIndex42 \
  ClassesCatalog42_0 ClassesCatalog42_1 ClassesCatalog42_2 ClassesCatalog42_3 ClassesCatalog42_4 \
  ClassesCatalog42_5 ClassesCatalog42_6 ClassesCatalog42_7 ClassesBook42 \
  ClassesRoots42_0 ClassesRoots42_1 ClassesRoots42_2 ClassesRoots42_3 ClassesCover42 ClassesFinal42
do
  echo "Checking $module"
  lean -o "$build/$module.olean" "$module.lean"
done
cat > "$build/Audit.lean" <<'LEAN'
import ClassesFinal42
#print axioms PermanentMod.Cycle42.split_span
#print axioms PermanentMod.Cycle42.local_span
#print axioms PermanentMod.Cycle42.dichotomy
#print axioms PermanentMod.Cycle42.compiled_template
#print axioms PermanentMod.Cycle42.Library.cover
#print axioms PermanentMod.Cycle42.hard_reduction
LEAN
lean "$build/Audit.lean" > "$build/axioms.txt"
cat "$build/axioms.txt"
python3 - "$build/axioms.txt" <<'PYTHON'
from pathlib import Path
import re, sys
actual = dict(re.findall(r"'PermanentMod.Cycle42\.([^']+)' depends on axioms: \[([^\]]*)\]", Path(sys.argv[1]).read_text()))
assert set(actual) == {"split_span","local_span","dichotomy","compiled_template","Library.cover","hard_reduction"}, actual
for name, axioms in actual.items():
    assert set(axioms.split(", ")) <= {"propext","Classical.choice","Quot.sound"}, (name, axioms)
PYTHON
