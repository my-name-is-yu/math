# Selected Lean proofs

This directory pins Lean 4.33.1 and Mathlib. Run lake exe cache get and lake build here. The entry point [Selected.lean](Selected.lean) imports the mod-four lower bound, grid evaluation, weighted pattern reductions and coefficient extraction. The directed-cycle scripts reuse this project’s dependency environment. The single-pattern reduction uses the repository root’s Lean 4.19.0 project.
