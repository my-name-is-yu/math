#!/bin/sh
set -eu
src=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
cd "$src/../../../.."
deps=${MATHLIB_LEAN_PATH:-$(lake env printenv LEAN_PATH)}
deps=$(python3 -c 'import os,sys; print(os.pathsep.join(os.path.abspath(x) for x in sys.argv[1].split(os.pathsep) if x))' "$deps")
build=$(mktemp -d)
trap 'rm -rf "$build"' EXIT
cd "$src"
export LEAN_PATH="$build:$deps"
python3 - > "$build/modules" <<'PY'
from pathlib import Path
seen=set()
def emit(name):
    if name in seen: return
    path=Path(name+'.lean')
    if not path.exists(): return
    seen.add(name)
    for line in path.read_text().splitlines():
        if line.startswith('import '):
            for dep in line.split()[1:]: emit(dep)
    print(name)
emit('PairsReduction43')
PY
while read -r name; do
  lean -o "$build/$name.olean" "$name.lean" >> "$build/log"
done < "$build/modules"
python3 - "$build/log" <<'PY'
from pathlib import Path
import re,sys
log=Path(sys.argv[1]).read_text()
found=dict(re.findall(r"'(PermanentMod\.Pairs43\.[^']*)' depends on axioms: \[([^\]]*)\]",log))
for name,axioms in found.items():
    assert set(axioms.split(', ')) <= {'propext','Classical.choice','Quot.sound'},(name,axioms)
    print(name,axioms)
assert all('PermanentMod.Pairs43.'+name in found for name in ('sandwich','template_sandwich','spiral_sandwich','Fold.sandwich','pair_reduction','drawing_reduction'))
PY
