import Core.GridCycleWitness
import Core.GridEdgeSplit
import Core.GridCycleVisits

namespace CyclicGrid
open Equiv Finset AvoidanceClasses GridCycleWalls
noncomputable section
open Classical
universe u

/-- Simple cycle in the row-column incidence graph, in cyclic order. -/
structure Cycle {a b : ℕ} (M : Fin a → Fin b → Option Bool) where
  k : ℕ
  two : 2 ≤ k
  rows : Fin k ↪ Fin a
  cols : Fin k ↪ Fin b
  cell : ∀ i,(M (rows i) (cols i)).isSome
  nextCell : ∀ i,(M (rows (finRotate k i)) (cols i)).isSome

/-- Uniform port labels. The choice of labels and the board order occurs
before the coefficient ring and the input entries. -/
inductive Entry (n : ℕ)
  | zero | unit (neg : Bool) | var (neg : Bool) (i j : Fin n)
def Entry.eval {R : Type*} [CommRing R] {n : ℕ} (A : Matrix (Fin n) (Fin n) R) :
    Entry n → R
  | .zero => 0
  | .unit s => if s then -1 else 1
  | .var s i j => if s then -A i j else A i j

def Target {a b : ℕ} (M : Fin a → Fin b → Option Bool) (n : ℕ) : Prop :=
  ∃ d ≤ 5000*(a+b+1)*(n+1)^14,
  ∃ B D : Matrix (Fin d) (Fin d) (Entry n),
    ∀ (R : Type u) [CommRing R] (A : Matrix (Fin n) (Fin n) R),
      perC (grid M d) (B.map (Entry.eval A))=A.permanent ∧
      detC (grid M d) (D.map (Entry.eval A))=A.permanent

theorem entries_ternary {n : ℕ} {R : Type*} [CommRing R] (A : Matrix (Fin n) (Fin n) R)
    (bits : ∀ i j,A i j=0 ∨ A i j=1) (e : Entry n) :
    e.eval A∈({0,1,-1} : Set R) := by
  cases e with
  | zero => simp [Entry.eval]
  | unit s => cases s <;> simp [Entry.eval]
  | var s i j => rcases bits i j with h|h <;> cases s <;> simp [Entry.eval,h]

/-- All occupied cells of the source survive in the target, in order on both axes. -/
theorem grid_inclusion {a b a' b' n : ℕ}
    {M : Fin a → Fin b → Option Bool} {M' : Fin a' → Fin b' → Option Bool}
    (r : Fin a ↪o Fin a') (c : Fin b ↪o Fin b')
    (keep : ∀ i j s,M i j=some s → M' (r i) (c j)=some s) :
    grid M n ⊆ grid M' n := by
  intro p hp; obtain ⟨x,y,mx,my,fit⟩ := (mem_filter.mp hp).2
  refine mem_filter.mpr ⟨mem_univ _,r ∘ x,c ∘ y,r.monotone.comp mx,c.monotone.comp my,?_⟩
  intro i j hx hy
  obtain ⟨s,hs,ord⟩ := fit i j (r.injective hx) (c.injective hy)
  exact ⟨s,keep _ _ _ hs,ord⟩

end
end CyclicGrid
