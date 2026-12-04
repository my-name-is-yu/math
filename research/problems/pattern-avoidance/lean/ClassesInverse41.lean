import ClassesWindow41
namespace PermanentMod.Frame41
open Equiv Event40 Finset
noncomputable section
open scoped Classical
variable {n k : ℕ}
theorem inverse_occ_aux {τ : Perm (Fin k)} {p : Perm (Fin n)} (h : Occ τ p) :
    Occ τ.symm p.symm := by
  obtain ⟨u,mu,ord⟩ := h
  refine ⟨fun i => p (u (τ.symm i)),?_,?_⟩
  · intro i j ij; exact (ord _ _).mp (by simpa using ij)
  · intro i j; simpa only [Equiv.symm_apply_apply,mu.lt_iff_lt]

theorem inverse_occ (τ : Perm (Fin k)) (p : Perm (Fin n)) :
    Occ τ.symm p.symm ↔ Occ τ p := ⟨inverse_occ_aux, inverse_occ_aux⟩

theorem transpose_transfer (τ : Perm (Fin k)) (A : Matrix (Fin n) (Fin n) ℤ) :
    perAvoid (Avoid τ.symm) A.transpose=perAvoid (Avoid τ) A ∧
    detAvoid (Avoid τ.symm) A.transpose=detAvoid (Avoid τ) A := by
  let e := Equiv.inv (Perm (Fin n))
  have ev (p) : e p=p.symm := rfl
  have prod (p : Perm (Fin n)) : (∏ i,A.transpose i (p.symm i))=∏ i,A i (p i) := by
    rw [←Equiv.prod_comp p]; simp [Matrix.transpose_apply]
  have good (p : Perm (Fin n)) : Avoid τ.symm p.symm ↔ Avoid τ p := not_congr (inverse_occ ..)
  constructor
  all_goals
    first | unfold perAvoid | unfold detAvoid
    rw [←Equiv.sum_comp e]; apply sum_congr rfl; intro p _
    by_cases h : Avoid τ p <;> simp [ev,good,h,prod] <;> exact prod p
theorem transpose_sparse (A : Matrix (Fin n) (Fin n) ℤ) (h : SparseBinary A) :
    SparseBinary A.transpose := ⟨fun i j => h.1 j i,h.2.2,h.2.1⟩

end
end PermanentMod.Frame41
