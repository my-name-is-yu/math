import Order38
namespace PermanentMod.Order38
variable {n : ℕ}
def reversedPair (p : Equiv.Perm (Fin n)) (x y : Fin n) : Prop :=
  (x < y ∧ p y < p x) ∨ (y < x ∧ p x < p y)

def free321 (p : Equiv.Perm (Fin n)) : Prop :=
  ¬ ∃ i j k, i<j ∧ j<k ∧ p k<p j ∧ p j<p i

private theorem triple (p : Equiv.Perm (Fin n)) {x y z : Fin n}
    (xy : reversedPair p x y) (yz : reversedPair p y z) (xz : reversedPair p x z) :
    ¬free321 p := by
  intro h
  rcases xy with hxy|hxy <;> rcases yz with hyz|hyz <;> rcases xz with hxz|hxz
  all_goals first
    | exact h ⟨x,y,z,by omega,by omega,by omega,by omega⟩
    | exact h ⟨x,z,y,by omega,by omega,by omega,by omega⟩
    | exact h ⟨y,x,z,by omega,by omega,by omega,by omega⟩
    | exact h ⟨y,z,x,by omega,by omega,by omega,by omega⟩
    | exact h ⟨z,x,y,by omega,by omega,by omega,by omega⟩
    | exact h ⟨z,y,x,by omega,by omega,by omega,by omega⟩

/-- Inversions are confined to adjacent cells. Every internal inversion has
a guard forming a decreasing triangle with its two endpoints. -/
theorem staircase_iff (p : Equiv.Perm (Fin n)) (cell : Fin n → ℕ)
    (near : ∀ x y, reversedPair p x y →
      cell x ≤ cell y + 1 ∧ cell y ≤ cell x + 1)
    (guard : ∀ x y, cell x = cell y → reversedPair p x y →
      ∃ z, reversedPair p x z ∧ reversedPair p y z) :
    free321 p ↔ ∀ x y, cell x = cell y → ¬ reversedPair p x y := by
  constructor
  · intro ok x y same xy
    obtain ⟨z,xz,yz⟩ := guard x y same xy
    exact triple p xy yz xz ok
  · intro inside ⟨i,j,k,hij,hjk,hkj,hji⟩
    have ij : reversedPair p i j := Or.inl ⟨hij,hji⟩
    have jk : reversedPair p j k := Or.inl ⟨hjk,hkj⟩
    have ik : reversedPair p i k := Or.inl ⟨lt_trans hij hjk,lt_trans hkj hji⟩
    have a := near i j ij
    have b := near j k jk
    have c := near i k ik
    by_cases u : cell i = cell j
    · exact inside i j u ij
    by_cases v : cell j = cell k
    · exact inside j k v jk
    exact inside i k (by omega) ik

#print axioms staircase_iff
end PermanentMod.Order38
