#!/usr/bin/env python3
"""Compare every kernel axiom report with the literal reviewed manifest.

Line wrapping is ignored. The exact declaration names and axiom order are
compared. The input is Lean's output, not the source text of a theorem.
"""
from pathlib import Path
import re
import sys


def reports(path):
    return [(decl, [axiom.strip() for axiom in axioms.split(',')])
            for decl, axioms in re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", path.read_text())]


if __name__ == '__main__':
    output, manifest = map(Path, sys.argv[1:])
    expected = reports(manifest)
    if not expected or reports(output) != expected:
        raise SystemExit('Kernel declarations or axiom lists differ from the reviewed manifest')
    print(f'{len(expected)} axiom reports matched.')
