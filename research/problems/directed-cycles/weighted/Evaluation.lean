import Covariance
import Pruning
import Laplacian

open scoped BigOperators
open Matrix MvPolynomial

namespace B5.Evaluation

variable {R : Type*} [CommRing R]

/-- The vector at which the cofactor polynomial is evaluated. -/
def point {n : ℕ} (P : Matrix (Fin n) (Fin n) R) (z : Pruning.Cube n) :
    Fin n → R := P.mulVec (fun j => boolValue R (z j))

theorem eval_outLinear {n : ℕ} (A : Matrix (Fin n) (Fin n) R) (x : Fin n → R)
    (i : Fin n) : eval x (Laplacian.outLinear A i) = (A.mulVec x) i := by
  simp [Laplacian.outLinear, Matrix.mulVec, dotProduct]

theorem eval_cofactor {n : ℕ} (A : Matrix (Fin (n+1)) (Fin (n+1)) R)
    (r : Fin (n+1)) (x : Fin (n+1) → R) :
    eval x (Laplacian.cofactorPolynomial A r) =
      (A.mulVec x) r * ((Matrix.diagonal (A.mulVec x) - A * Matrix.diagonal x).submatrix
        r.succAbove r.succAbove).det := by
  rw [Laplacian.cofactorPolynomial, map_mul, eval_outLinear, RingHom.map_det]
  congr 2
  ext i j
  change eval x (Laplacian.laplacian A (r.succAbove i) (r.succAbove j)) = _
  by_cases h : r.succAbove i = r.succAbove j <;>
    simp [Matrix.submatrix_apply, Matrix.mul_diagonal,
      Laplacian.laplacian, h, eval_outLinear]

/-- This vanishing is a consequence of the actual cofactor matrix: the column
of (i) has a factor (x_i) off the diagonal and entry ((Ax)_i-A_{ii}x_i) on it. -/
theorem eval_zero_of_pair {n : ℕ} (A : Matrix (Fin (n+1)) (Fin (n+1)) R)
    (r i : Fin (n+1)) (x : Fin (n+1) → R) (hi : i ≠ r)
    (hx : x i = 0) (hy : (A.mulVec x) i = 0) :
    eval x (Laplacian.cofactorPolynomial A r) = 0 := by
  rw [eval_cofactor]
  obtain ⟨j, hj⟩ := Fin.exists_succAbove_eq hi
  suffices hd : ((Matrix.diagonal (A.mulVec x) - A * Matrix.diagonal x).submatrix
        r.succAbove r.succAbove).det = 0 by rw [hd, mul_zero]
  apply Matrix.det_eq_zero_of_column_eq_zero j
  intro k
  by_cases hk : r.succAbove k = i <;>
    simp [Matrix.submatrix_apply, Matrix.sub_apply, Matrix.mul_diagonal,
      hj, hk, hx, hy]

variable [CharP R 2]

theorem cube_eq_weightedHC {n : ℕ} (A P : Matrix (Fin (n+1)) (Fin (n+1)) R)
    (r : Fin (n+1)) :
    (∑ z : Pruning.Cube (n+1), eval (point P z) (Laplacian.cofactorPolynomial A r)) =
      Laplacian.weightedHC A r * P.det := by
  have hexp : allOnes (Fin (n+1)) = Laplacian.squarefreeDegree := by
    ext i
    rw [allOnes_apply, Laplacian.degree_id_apply]
  change (∑ z : Pruning.Cube (n+1), eval (fun i => ∑ j, P i j * boolValue R (z j))
    (Laplacian.cofactorPolynomial A r)) = _
  simpa only [hexp, Laplacian.cofactor_coeff_eq_weightedHC] using
    homogeneous_covariance P (Laplacian.cofactorPolynomial A r) (Laplacian.cofactor_homogeneous A r)

/-- For each block, the two local forms vanish at one declared non-root
vertex when that block is zero. The entire discarded set then contributes zero. -/
theorem pruned_eq_weightedHC {n s d : ℕ} (b : Fin s → ℕ)
    (e : Pruning.Cube (n+1) ≃ Pruning.Blocks b d)
    (A P : Matrix (Fin (n+1)) (Fin (n+1)) R) (r : Fin (n+1))
    (tail : Fin s → Fin (n+1)) (hne : ∀ j, tail j ≠ r)
    (forms : ∀ z j, (e z).2 j = (fun _ => false) →
      point P z (tail j) = 0 ∧ (A.mulVec (point P z)) (tail j) = 0) :
    (∑ x : {x : Pruning.Blocks b d // Pruning.Allowed b x},
      eval (point P (e.symm x.val)) (Laplacian.cofactorPolynomial A r)) =
      Laplacian.weightedHC A r * P.det := by
  classical
  let g (z : Pruning.Cube (n+1)) := eval (point P z) (Laplacian.cofactorPolynomial A r)
  have vanish (z : Pruning.Cube (n+1)) (j : Fin s)
      (hz : (e z).2 j = (fun _ => false)) : g z = 0 := by
    obtain ⟨hx, hy⟩ := forms z j hz
    exact eval_zero_of_pair A r (tail j) (point P z) (hne j) hx hy
  exact (Pruning.restrict_sum b e g vanish).symm.trans (cube_eq_weightedHC A P r)


private def triangle : Matrix (Fin 3) (Fin 3) (ZMod 2) :=
  !![0,1,0; 0,0,1; 1,0,0]

private theorem triangle_eval (x : Fin 3 → ZMod 2) :
    eval x (Laplacian.cofactorPolynomial triangle 0) = x 0 * x 1 * x 2 := by
  have h0 : (triangle.mulVec x) 0 = x 1 := by
    simp [triangle, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have i0 : (0 : Fin 3).succAbove (0 : Fin 2) = 1 := by decide
  have i1 : (0 : Fin 3).succAbove (1 : Fin 2) = 2 := by decide
  rw [eval_cofactor, Matrix.det_fin_two]
  simp only [Matrix.submatrix_apply, Matrix.sub_apply, Matrix.mul_diagonal, i0, i1, h0]
  simp [triangle]
  change x 1 * (x 2 * x 0) = x 0 * x 1 * x 2
  ring

private def triangleLayout : Pruning.Cube 3 ≃ Pruning.Blocks (fun _ : Fin 1 => 2) 1 where
  toFun z := (fun _ => z 0, fun _ j => z j.succ)
  invFun x := Fin.cases (x.1 0) (x.2 0)
  left_inv z := by funext i; fin_cases i <;> rfl
  right_inv x := by
    apply Prod.ext
    · funext i
      fin_cases i
      rfl
    · funext i j
      fin_cases i
      fin_cases j <;> rfl

/-- Compute the triangle's six allowed evaluations directly over `ZMod 2`.
This check does not invoke the Hamilton-cycle coefficient or covariance theorem. -/
theorem triangle_pruned_value :
    (∑ x : {x : Pruning.Blocks (fun _ : Fin 1 => 2) 1 // Pruning.Allowed _ x},
      eval (point 1 (triangleLayout.symm x.val)) (Laplacian.cofactorPolynomial triangle 0)) = 1 := by
  simp only [triangle_eval, point, Matrix.one_mulVec]
  decide

end B5.Evaluation

#print axioms B5.Evaluation.eval_zero_of_pair
#print axioms B5.Evaluation.cube_eq_weightedHC
#print axioms B5.Evaluation.pruned_eq_weightedHC
#print axioms B5.Evaluation.triangle_pruned_value
