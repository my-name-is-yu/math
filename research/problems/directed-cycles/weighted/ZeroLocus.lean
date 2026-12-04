import Evaluation

open Matrix MvPolynomial
open scoped BigOperators

namespace B5.ZeroLocus

variable {F : Type*} [Field F] {n : ℕ}

def minor (A : Matrix (Fin (n+1)) (Fin (n+1)) F) (r : Fin (n+1))
    (x : Fin (n+1) → F) : Matrix (Fin n) (Fin n) F :=
  (Matrix.diagonal (A.mulVec x) - A * Matrix.diagonal x).submatrix r.succAbove r.succAbove

theorem eval_zero_iff (A : Matrix (Fin (n+1)) (Fin (n+1)) F) (r : Fin (n+1))
    (x : Fin (n+1) → F) :
    eval x (Laplacian.cofactorPolynomial A r) = 0 ↔
      (A.mulVec x) r = 0 ∨ ∃ h : Fin n → F, h ≠ 0 ∧ (minor A r x).mulVec h = 0 := by
  rw [Evaluation.eval_cofactor, mul_eq_zero, Matrix.exists_mulVec_eq_zero_iff]
  rfl

theorem row_action (A : Matrix (Fin (n+1)) (Fin (n+1)) F) (r : Fin (n+1))
    (x h : Fin (n+1) → F) (hr : h r = 0) (i : Fin n) :
    (minor A r x).mulVec (h ∘ r.succAbove) i =
      ∑ j, A (r.succAbove i) j * (h (r.succAbove i) - h j) * x j := by
  classical
  simp only [minor, Matrix.mulVec, dotProduct, Matrix.submatrix_apply, Matrix.sub_apply,
    Matrix.mul_diagonal, Function.comp_apply, sub_mul, Finset.sum_sub_distrib]
  have diag : (∑ j : Fin n, diagonal (A *ᵥ x) (r.succAbove i) (r.succAbove j) *
        h (r.succAbove j)) = (A *ᵥ x) (r.succAbove i) * h (r.succAbove i) := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj
      simp [Matrix.diagonal, Ne.symm hj]
    · simp
  simp only [Matrix.mulVec, dotProduct] at diag
  rw [diag, Finset.sum_mul]
  simp only [mul_sub, sub_mul, Finset.sum_sub_distrib]
  congr 1
  · apply Finset.sum_congr rfl
    intro j _
    ring
  · rw [Fin.sum_univ_succAbove _ r]
    simp only [hr, mul_zero, zero_mul, zero_add]
    apply Finset.sum_congr rfl
    intro j _
    ring

end B5.ZeroLocus

namespace B5.ZeroLocus

open Matrix MvPolynomial
open scoped BigOperators
variable {F : Type*} [Field F] {n : ℕ}

theorem root_coordinate_zero [NeZero n]
    (A : Matrix (Fin (n+1)) (Fin (n+1)) F) (r : Fin (n+1))
    (x : Fin (n+1) → F) (hx : x r = 0) :
    eval x (Laplacian.cofactorPolynomial A r) = 0 := by
  apply (eval_zero_iff A r x).2
  right
  let h : Fin (n+1) → F := fun j => if j = r then 0 else 1
  refine ⟨h ∘ r.succAbove, ?_, ?_⟩
  · intro he
    have hz := congrFun he (0 : Fin n)
    simp [h, Fin.succAbove_ne] at hz
  · funext i
    rw [row_action A r x h (by simp [h])]
    apply Finset.sum_eq_zero
    intro j _
    by_cases hj : j = r
    · simp [hj, hx]
    · simp [h, Fin.succAbove_ne, hj]

end B5.ZeroLocus

#print axioms B5.ZeroLocus.eval_zero_iff
#print axioms B5.ZeroLocus.row_action
#print axioms B5.ZeroLocus.root_coordinate_zero
