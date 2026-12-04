import Theorem
import Mathlib.LinearAlgebra.Matrix.Permanent

namespace PermanentMod
open WeightedCSP Groundwork Turing

/-- Row-major array of already reduced entries, each in exactly k bits.
N is given in a self-delimiting unary field; k is known to the machine. -/
def input {N : ℕ} (k : ℕ) (A : Matrix (Fin N) (Fin N) ℤ) : List Bool :=
  Serial.header N ((List.ofFn (Encode.paired fun i j =>
    toWord k ((A i j) % (2:ℤ)^k).toNat)).flatten)

def output {N : ℕ} (k : ℕ) (A : Matrix (Fin N) (Fin N) ℤ) : List Bool :=
  toWord k (A.permanent % (2:ℤ)^k).toNat

def TimeClaim : Prop :=
  ∃ (f : ℕ → ℕ) (C C' : ℕ), ∀ k : ℕ, ∃ machine : TM2ComputableAux Bool Bool,
    (∀ s, Finite (machine.tm.Γ s)) ∧ ∀ (N : ℕ) (A : Matrix (Fin N) (Fin N) ℤ),
      ∃ t : ℕ, Nonempty (TM2OutputsInTime machine.tm ((input k A).map machine.inputAlphabet.invFun)
        (some ((output k A).map machine.outputAlphabet.invFun)) t) ∧
        (t:ℝ) ≤ (f k:ℝ)*((max 2 N:ℕ):ℝ)^((C:ℝ)*k/Real.sqrt (Real.logb 2 (2*(max 1 k:ℕ)))+C')

end PermanentMod
