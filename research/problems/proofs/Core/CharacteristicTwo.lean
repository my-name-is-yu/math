import Mathlib
namespace PerCharacter
open Finset Matrix
theorem per_eq_det_two {n : ℕ} (A : Matrix (Fin n) (Fin n) (ZMod 2)) :
    A.permanent=A.det := by
  rw [Matrix.det_apply',Matrix.permanent]
  apply sum_congr rfl; intro σ _
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h|h
  · simp [h]
  · have neg : (-1 : ZMod 2)=1 := by decide
    simp [h,neg]
theorem per_mul_two {n : ℕ} (A B : Matrix (Fin n) (Fin n) (ZMod 2)) :
    (A*B).permanent=A.permanent*B.permanent := by simp [per_eq_det_two,Matrix.det_mul]

#print axioms per_mul_two
end PerCharacter
