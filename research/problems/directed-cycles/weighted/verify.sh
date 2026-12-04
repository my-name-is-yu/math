#!/bin/sh
# Build all local proofs from source. Only Mathlib and its toolchain are prerequisites.
set -eu
here=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
core="$here/../../proofs"
lake=${LAKE:-lake}
lean=$(cd "$core" && "$lake" env which lean)
paths=$(cd "$core" && "$lake" env python3 -c 'import os; print(os.pathsep.join(map(os.path.abspath, os.environ["LEAN_PATH"].split(os.pathsep))))')
build=$(mktemp -d)
trap 'rm -rf "$build"' EXIT HUP INT TERM
export LEAN_PATH="$build:$paths"
mkdir "$build/Core"
(cd "$core" && "$lean" -DwarningAsError=true -o "$build/Core/PointExtraction.olean" Core/PointExtraction.lean)
cd "$here"
if [ "$#" -eq 0 ]; then
  set -- CubeDet Coefficient Covariance LowDegree Relative Affine Basis Pruning General Laplacian Decision ErrorBound Padding Evaluation Matched Ternary Sieve Hamiltonicity ZeroLocus Audit
fi
for module do
  "$lean" -DwarningAsError=true -o "$build/$module.olean" "$module.lean"
done
