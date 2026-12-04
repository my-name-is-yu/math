import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

namespace RectangleIdentities
open Matrix

variable {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]

/-- Right normalization of a rectangular update, with an explicit inverse. -/
theorem det_rectangle (A U P Q : Matrix n n R) (h : U * A = 1) (c : R) :
    (A - c • (P * A * Q)).det = A.det * (1 - c • (P * (A * Q * U))).det := by
  have e : (1 - c • (P * (A * Q * U))) * A = A - c • (P * A * Q) := by
    simp [sub_mul, Matrix.mul_assoc, h]
  rw [← e, Matrix.det_mul, mul_comm]

/-- The transported coordinate projectors multiply by intersection. -/
theorem projectors_mul (A U : Matrix n n R) (h : U * A = 1) (s t : Finset n) :
    (A * diagonal (fun i => if i ∈ s then (1:R) else 0) * U) *
      (A * diagonal (fun i => if i ∈ t then (1:R) else 0) * U) =
    A * diagonal (fun i => if i ∈ s ∩ t then (1:R) else 0) * U := by
  have D : diagonal (fun i => if i ∈ s then (1:R) else 0) *
      diagonal (fun i => if i ∈ t then (1:R) else 0) =
      diagonal (fun i => if i ∈ s ∩ t then (1:R) else 0) := by
    rw [Matrix.diagonal_mul_diagonal]
    congr 1
    funext i
    by_cases hs : i ∈ s <;> by_cases ht : i ∈ t <;> simp [hs, ht]
  calc
    _ = A * ((diagonal (fun i => if i ∈ s then (1:R) else 0) *
        (U * A)) * diagonal (fun i => if i ∈ t then (1:R) else 0)) * U := by
          simp only [Matrix.mul_assoc]
    _ = _ := by rw [h, mul_one, D]

/-- Independently choose one of the allowed states in every column. -/
theorem det_sum_cols {k : Type*} [Fintype k] (W : n → n → k → R) :
    (Matrix.of fun i j => ∑ b, W i j b).det =
      ∑ f : n → k, (Matrix.of fun i j => W i j (f j)).det := by
  classical
  simp only [Matrix.det_apply', Matrix.of_apply, Finset.prod_univ_sum,
    Fintype.piFinset_univ, Finset.mul_sum]
  rw [Finset.sum_comm]

theorem det_sum_rows {k : Type*} [Fintype k] (W : n → n → k → R) :
    (Matrix.of fun i j => ∑ b, W i j b).det =
      ∑ f : n → k, (Matrix.of fun i j => W i j (f i)).det := by
  calc
    _ = (Matrix.of fun i j => ∑ b, W j i b).det :=
      (Matrix.det_transpose _).symm
    _ = _ := by
      rw [det_sum_cols]
      exact Finset.sum_congr rfl fun f _ => Matrix.det_transpose _

/-- Sum over two independent masks with any local interaction, including a sign flip. -/
theorem det_local_states {k l : Type*} [Fintype k] [Fintype l]
    (W : n → n → k → l → R) :
    (Matrix.of fun i j => ∑ a, ∑ b, W i j a b).det =
      ∑ f : n → k, ∑ g : n → l, (Matrix.of fun i j => W i j (f i) (g j)).det := by
  rw [det_sum_rows]
  exact Finset.sum_congr rfl fun f _ => det_sum_cols _

/-- The row/column mask generating function for one rectangular sign change. -/
theorem mask_generating (A : Matrix n n R) (x y : n → R) :
    (Matrix.of fun i j => A i j * (1 + x i + y j - x i * y j)).det =
      ∑ f : n → Bool, ∑ g : n → Bool,
        (∏ i, if f i then x i else 1) * (∏ j, if g j then y j else 1) *
        (Matrix.of fun i j => if f i && g j then -(A i j) else A i j).det := by
  let W (i j : n) (a b : Bool) : R :=
    (if a then x i else 1) * (if a && b then -(A i j) else A i j) *
      (if b then y j else 1)
  have local_sum (i j : n) : A i j * (1 + x i + y j - x i * y j) =
      ∑ a : Bool, ∑ b : Bool, W i j a b := by
    simp [W]
    ring
  simp_rw [local_sum]
  rw [det_local_states W]
  refine Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun g _ => ?_
  let D : Matrix n n R := Matrix.of fun i j => if f i && g j then -(A i j) else A i j
  have e : (Matrix.of fun i j => W i j (f i) (g j)) =
      diagonal (fun i => if f i then x i else 1) * D *
        diagonal (fun j => if g j then y j else 1) := by
    ext i j
    simp [W, D]
  rw [e, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_diagonal]
  ring

/-- Inverse-transpose duality for a single rectangle (symmetric selectors). -/
theorem inverse_transpose_rectangle (A U P Q : Matrix n n R)
    (hu : U * A = 1) (ha : A * U = 1) (hp : P.transpose = P) (hq : Q.transpose = Q)
    (c : R) :
    (A - c • (P * A * Q)).det =
      A.det^2 * (U.transpose - c • (P * U.transpose * Q)).det := by
  have du : A.det * U.det = 1 := by rw [← det_mul, ha, det_one]
  have tr : (U.transpose - c • (P * U.transpose * Q)).det =
      (U - c • (Q * U * P)).det := by
    rw [← det_transpose (U.transpose - c • (P * U.transpose * Q))]
    simp [hp, hq, Matrix.mul_assoc]
  rw [det_rectangle A U P Q hu, tr, det_rectangle U A Q P ha]
  have cycle := Matrix.det_one_sub_mul_comm (c • (P * A)) (Q * U)
  simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc] at cycle
  simp only [Matrix.mul_assoc]
  rw [cycle]
  linear_combination -A.det * (1 - c • (Q * (U * (P * A)))).det * du

def masked4 (A : Matrix n n (ZMod 4)) (e : n → n → ℕ) : Matrix n n (ZMod 4) :=
  Matrix.of fun i j => A i j * (-1)^(e i j)

/-- In characteristic four the determinant change is additive in the mask. -/
theorem mask_add_mod_four (A : Matrix n n (ZMod 4)) (e f : n → n → ℕ) :
    (masked4 A (e+f)).det - A.det =
      ((masked4 A e).det - A.det) + ((masked4 A f).det - A.det) := by
  classical
  have signs (a b : ℕ) : (-1 : ZMod 4)^(a+b) - 1 =
      ((-1 : ZMod 4)^a - 1) + ((-1 : ZMod 4)^b - 1) := by
    rw [pow_add]
    rcases neg_one_pow_eq_or (ZMod 4) a with h | h <;>
      rcases neg_one_pow_eq_or (ZMod 4) b with g | g <;> rw [h, g] <;> decide
  simp only [Matrix.det_apply', ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro σ _
  simp only [masked4, of_apply, Pi.add_apply, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, Finset.sum_add_distrib]
  linear_combination (↑(Equiv.Perm.sign σ : ℤ) * ∏ i, A (σ i) i) *
    signs (∑ i, e (σ i) i) (∑ i, f (σ i) i)

theorem mask_sum_mod_four {k : Type*} (A : Matrix n n (ZMod 4))
    (s : Finset k) (e : k → n → n → ℕ) :
    (masked4 A (∑ i ∈ s, e i)).det - A.det =
      ∑ i ∈ s, ((masked4 A (e i)).det - A.det) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      have zeroMask : masked4 A 0 = A := by ext; simp [masked4]
      simp [zeroMask]
  | insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.sum_insert hi, mask_add_mod_four, ih]

end RectangleIdentities

#print axioms RectangleIdentities.det_rectangle
#print axioms RectangleIdentities.projectors_mul
#print axioms RectangleIdentities.det_sum_cols
#print axioms RectangleIdentities.det_sum_rows
#print axioms RectangleIdentities.det_local_states
#print axioms RectangleIdentities.mask_generating
#print axioms RectangleIdentities.inverse_transpose_rectangle
#print axioms RectangleIdentities.mask_add_mod_four
#print axioms RectangleIdentities.mask_sum_mod_four
