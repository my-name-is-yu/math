import PermanentStatement
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset

namespace HafnianMod
open Finset WeightedCSP Groundwork Turing
abbrev Vertex (N : ℕ) := Fin N
abbrev Edge (N : ℕ) := Vertex N × Vertex N
variable {N : ℕ}
def upper (S : Finset (Vertex N)) := (S ×ˢ S).filter (fun e => e.1<e.2)
def inc (v : Vertex N) (e : Edge N) := e.1=v ∨ e.2=v
instance (v : Vertex N) (e : Edge N) : Decidable (inc v e) := inferInstanceAs (Decidable (_ ∨ _))
def covers (S : Finset (Vertex N)) (M : Finset (Edge N)) : Prop :=
  ∀ v ∈ S,(M.filter (inc v)).card=1
instance (S : Finset (Vertex N)) (M : Finset (Edge N)) : Decidable (covers S M) :=
  inferInstanceAs (Decidable (∀ v ∈ S,_))
/-- A partition of S into unordered pairs, written once with the smaller endpoint first. -/
def matchings (S : Finset (Vertex N)) := (upper S).powerset.filter (covers S)
theorem matching_iff (S : Finset (Vertex N)) (M : Finset (Edge N)) :
    M ∈ matchings S ↔ M⊆upper S ∧ covers S M := by simp [matchings]

variable {R : Type*} [CommSemiring R]
def mass (A : Matrix (Vertex N) (Vertex N) R) (M : Finset (Edge N)) := ∏ e ∈ M,A e.1 e.2
def hafOn (A : Matrix (Vertex N) (Vertex N) R) (S : Finset (Vertex N)) :=
  ∑ M ∈ matchings S,mass A M
def haf (A : Matrix (Vertex N) (Vertex N) R) := hafOn A univ
def output (k : ℕ) (A : Matrix (Vertex N) (Vertex N) ℤ) := toWord k (haf A%(2:ℤ)^k).toNat

/-- Precision is fixed for the machine. N is the matrix dimension, including odd N.
The encoding contains the full matrix of residues. -/
def TimeClaim : Prop :=
  ∃ (f : ℕ→ℕ) (C C' : ℕ),∀ k : ℕ,∃ M : TM2ComputableAux Bool Bool,
    (∀ i,Finite (M.tm.Γ i)) ∧ ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℤ),A.IsSymm →
      ∃ t : ℕ,Wrap.Outputs M (PermanentMod.input k A) (output k A) t ∧
        (t:ℝ)≤(f k:ℝ)*((max 2 n:ℕ):ℝ)^((C:ℝ)*k/Real.sqrt (Real.logb 2 (2*(max 1 k:ℕ)))+C')

end HafnianMod
