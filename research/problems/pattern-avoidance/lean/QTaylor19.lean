import SignLayers
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

namespace PermanentMod
open Finset Polynomial
variable {N : ℕ} {R : Type*} [CommRing R]

/-- The inversion enumerator, with the matrix product as each permutation's weight. -/
noncomputable def inversionPolynomial (B : Matrix (Fin N) (Fin N) R) : R[X] :=
  ∑ σ : Equiv.Perm (Fin N), monomial (inversionSet σ).card (∏ i, B i (σ i))

private theorem cast_sign_eq_invPow (σ : Equiv.Perm (Fin N)) :
    ((σ.sign : ℤ) : R) = (-1 : R) ^ (inversionSet σ).card := by
  rw [mathlib_sign_inversions, Units.val_pow_eq_pow_val, Int.cast_pow]
  simp

private theorem negOne_choose (m t : ℕ) :
    (-1 : R) ^ (m - t) * (m.choose t : R) =
      (-1 : R)^t * (-1 : R)^m * (m.choose t : R) := by
  by_cases h : t ≤ m
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [Nat.add_sub_cancel_left, pow_add, ← mul_assoc, ← mul_pow]
    simp
  · simp [Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge h)]

/-- Every signed layer is a Taylor coefficient at minus one, up to its order's sign. -/
theorem inversionPolynomial_shift_coeff (B : Matrix (Fin N) (Fin N) R) (t : ℕ) :
    ((inversionPolynomial B).comp (X - 1)).coeff t = (-1 : R)^t * signedLayer B t := by
  classical
  rw [show (X - 1 : R[X]) = X + C (-1 : R) by simp [sub_eq_add_neg]]
  simp only [inversionPolynomial, Polynomial.sum_comp, monomial_comp, finset_sum_coeff,
    coeff_C_mul, coeff_X_add_C_pow, negOne_choose, signedLayer, Finset.mul_sum,
    Finset.card_powersetCard, Units.smul_def, zsmul_eq_mul, cast_sign_eq_invPow]
  exact Finset.sum_congr rfl (fun _ _ => by ring)

/-- At one the inversion weights disappear. -/
theorem inversionPolynomial_eval_one (B : Matrix (Fin N) (Fin N) R) :
    (inversionPolynomial B).eval 1 = B.permanent := by
  rw [← Matrix.permanent_transpose B, Matrix.permanent]
  simp [inversionPolynomial, eval_finset_sum, eval_monomial]

/-- At minus one the inversion weights supply the determinant signs. -/
theorem inversionPolynomial_eval_neg_one (B : Matrix (Fin N) (Fin N) R) :
    (inversionPolynomial B).eval (-1) = B.det := by
  rw [← Matrix.det_transpose B, Matrix.det_apply]
  simp only [inversionPolynomial, eval_finset_sum, eval_monomial, Matrix.transpose_apply,
    Units.smul_def, zsmul_eq_mul, cast_sign_eq_invPow]
  exact Finset.sum_congr rfl (fun _ _ => mul_comm _ _)

end PermanentMod

#print axioms PermanentMod.inversionPolynomial_shift_coeff
#print axioms PermanentMod.inversionPolynomial_eval_one
#print axioms PermanentMod.inversionPolynomial_eval_neg_one
