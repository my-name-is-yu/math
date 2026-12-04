import Hamiltonicity
import ZeroLocus
import Relative
import General
import Affine
import Lean

open Lean Elab Command

-- Reject unexpected axioms even in private theorems and generated lemmas.
run_cmd do
  let env ← getEnv
  let modules := #[`CubeDet, `Coefficient, `Covariance, `LowDegree, `Relative, `General, `Affine, `Basis, `Pruning,
    `Laplacian, `Decision, `ErrorBound, `Padding, `Evaluation, `Matched, `Ternary,
    `Sieve, `Hamiltonicity, `ZeroLocus]
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let mut theoremCount := 0
  let mut checkedModules := 0
  for mod in env.header.moduleNames, data in env.header.moduleData do
    unless modules.contains mod do continue
    checkedModules := checkedModules + 1
    for name in data.constNames, ci in data.constants do
      if ci matches .axiomInfo _ then throwError "Local axiom declaration {name}"
      unless ci matches .thmInfo _ do continue
      for ax in ← collectAxioms name do
        unless allowed.contains ax do throwError "Unexpected axiom {ax} in {name}"
      theoremCount := theoremCount + 1
  unless checkedModules == modules.size do throwError "Audit missing modules: {checkedModules}/{modules.size}"
  logInfo m!"Audit passed for {checkedModules} modules and {theoremCount} theorem declarations (including generated lemmas). No local axioms."
