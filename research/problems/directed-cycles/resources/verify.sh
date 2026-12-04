#!/bin/sh
set -eu
here=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
core="$here/../../proofs"
lake=${LAKE:-lake}
lean=$(cd "$core" && "$lake" env which lean)
paths=$(cd "$core" && "$lake" env python3 -c 'import os; print(os.pathsep.join(map(os.path.abspath, os.environ["LEAN_PATH"].split(os.pathsep))))')
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
export LEAN_PATH="$out:$paths"
cd "$here"
for src in Counter FieldCost Schedule Resources; do
    "$lean" -DwarningAsError=true -o "$out/$src.olean" "$src.lean"
done
"$lean" -DwarningAsError=true Audit.lean
