import ClassesCover42
namespace PermanentMod.Cycle42
open Equiv Event40 Frame41
noncomputable section
open scoped Classical

theorem hard_reduction {k : ℕ} (τ : Perm (Fin k)) (hk : 3 ≤ k) (he : ¬ easy τ)
    {X : Type*} [LinearOrder X] {v e : ℕ} (d : Drawing X v e) :
    ∃ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℤ),
      n ≤ (2*k+1)*budget v e + k + 2 ∧ SparseBinary A ∧
      perAvoid (Avoid τ) A = (d.count : ℤ) ∧ detAvoid (Avoid τ) A = (d.count : ℤ) := by
  by_cases known : Classified τ
  · exact Frame41.hard_reduction τ known d
  have hi : k ≤ 9 := le_of_not_gt (fun h => known (Or.inl h))
  have no : ¬HasDescent τ 4 ∧ ¬HasDescent (flip τ) 4 :=
    ⟨fun h => known (Or.inr (Or.inl h)), fun h => known (Or.inr (Or.inr (Or.inl h)))⟩
  have k3 : k ≠ 3 := by
    rintro rfl
    have all3 : (List.range 3).permutations' ⊆ easyWords ++ [[2,1,0],[0,1,2]] := by decide
    rcases List.mem_append.mp (all3 (List.mem_permutations'.mpr (Frame41.Cert.word_perm τ))) with a|b
    · exact he a
    · exact known (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,b⟩))))
  have k4 : k ≠ 4 := fun h => known (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
  have k5 : k ≠ 5 := fun h => known (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
  let b := d.compressed
  let d' : Drawing (Fin d.coords.card) v e :=
    ⟨b.left,b.right,b.span,b.x,b.lo,b.hi,b.ordered,b.touches,b.clear⟩
  exact finish hk (Library.book.interval Library.cover τ (by omega) hi no) d'
#print axioms hard_reduction
end
end PermanentMod.Cycle42
