#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
lake build FiveQuantitative
out="$(mktemp)"
trap 'rm -f "$out"' EXIT
lake env lean Audit.lean | tee "$out"
python3 - "$out" <<'PY'
from pathlib import Path
import re
import sys
expected = {
    'FiveBlock.quantitative_gap',
    'FiveBlock.semantic_power_lower',
    'FiveBlock.flat_power_lower',
    'FiveBlock.power_achieves_seven',
    'SemanticChart.unrestricted_witness',
}
reports = re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", Path(sys.argv[1]).read_text())
if {name for name, _ in reports} != expected or len(reports) != len(expected):
    raise SystemExit('Missing or repeated axiom report')
for name, report in reports:
    unexpected = {x.strip() for x in report.split(',')} - {'propext', 'Classical.choice', 'Quot.sound'}
    if unexpected:
        raise SystemExit(f'{name} uses {sorted(unexpected)}')
PY
