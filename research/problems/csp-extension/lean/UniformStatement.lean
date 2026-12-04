import PermanentStatement

namespace PermanentMod.Uniform
open WeightedCSP Groundwork Turing

def input {N : ℕ} (k : ℕ) (A : Matrix (Fin N) (Fin N) ℤ) : List Bool :=
  Serial.header k (PermanentMod.input k A)

def TimeBound (f : ℕ → ℕ) : Prop :=
  ∃ (machine : TM2ComputableAux Bool Bool) (C C' : ℕ),
    (∀ s, Finite (machine.tm.Γ s)) ∧ ∀ (k N : ℕ) (A : Matrix (Fin N) (Fin N) ℤ),
      ∃ t : ℕ, Wrap.Outputs machine (input k A) (PermanentMod.output k A) t ∧
        (t:ℝ) ≤ (f k:ℝ)*((max 2 N:ℕ):ℝ)^((C:ℝ)*k/Real.sqrt (Real.logb 2 (2*(max 1 k:ℕ)))+C')

def Target : Prop := ∃ c : ℕ, TimeBound fun k => (k+2)^(c*k)

end PermanentMod.Uniform
