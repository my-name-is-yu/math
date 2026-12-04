import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

namespace SwapBound
open Finset Matrix
abbrev Pair (q : ℕ) := Fin q × Fin q
abbrev Tensor (q : ℕ) := Fin q → Fin q → Fin q → Fin q → ℚ

def swap (q : ℕ) : Tensor q := fun x y u v => if x = v ∧ y = u then 1 else 0
def flip {q} (A : Tensor q) : Tensor q := fun x y u v => A x u y v
def row {q} (A : Tensor q) : Matrix (Pair q) (Pair q) ℚ :=
  fun i j => A i.1 i.2 j.1 j.2
def col {q} (A : Tensor q) := row (flip A)
def third {q} (A : Tensor q) : Matrix (Pair q) (Pair q) ℚ :=
  fun i j => A i.1 j.1 j.2 i.2

noncomputable def cost {q m} (A : Fin m → Tensor q) : ℝ :=
  ∑ j, Real.sqrt (((row (A j)).rank : ℝ) * (col (A j)).rank)

def Represents {q m} (A : Fin m → Tensor q) : Prop :=
  ∀ x y u v, ∑ j, A j x y u v = swap q x y u v

noncomputable def Phi (q : ℕ) : ℝ :=
  sInf {z | ∃ (m : ℕ) (A : Fin m → Tensor q), Represents A ∧ cost A = z}

/-- Sum over d = 1,...,q-1, written with a zero-based summation index. -/
def harmonic (q : ℕ) : ℚ :=
  q * (1 + 2 * ∑ i ∈ range (q-1), 1 / (2*(i:ℚ)+3))

end SwapBound
