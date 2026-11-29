import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

open scoped BigOperators

namespace WTensor

variable {F : Type*} [Field F]

/-- Finitely many nonzero polynomials have a common nonvanishing point over
    an infinite field. This will include the cleared diagonal determinants
    and all denominators. -/
theorem commonNonzeroEvaluation [Infinite F] {σ J : Type*} [Fintype J]
    (p : J → MvPolynomial σ F) (hp : ∀ j, p j ≠ 0) :
    ∃ t : σ → F, ∀ j, MvPolynomial.eval t (p j) ≠ 0 := by
  classical
  let P : MvPolynomial σ F := ∏ j, p j
  have hP : P ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun j _ => hp j)
  have ht : ∃ t : σ → F, MvPolynomial.eval t P ≠ 0 := by
    by_contra! hz
    apply hP
    apply MvPolynomial.funext
    intro t
    simpa only [map_zero] using hz t
  obtain ⟨t, ht⟩ := ht
  refine ⟨t, ?_⟩
  simpa only [P, map_prod, Finset.prod_ne_zero_iff, Finset.mem_univ, true_implies] using ht

theorem det_ne_zero_of_eval {σ I : Type*} [Fintype I] [DecidableEq I]
    (A : Matrix I I (MvPolynomial σ F)) (t : σ → F)
    (h : (A.map (MvPolynomial.eval t)).det ≠ 0) : A.det ≠ 0 := by
  intro he
  apply h
  change ((MvPolynomial.eval t).mapMatrix A).det = 0
  rw [← (MvPolynomial.eval t).map_det, he, map_zero]

variable {σ Atom I : Type*} [Fintype Atom] [DecidableEq Atom]

noncomputable def clearPoleDenominators (p : Atom → MvPolynomial σ F)
    (A : Atom → Matrix I I (MvPolynomial σ F)) : Matrix I I (MvPolynomial σ F) :=
  ∑ a, (∏ b ∈ Finset.univ.erase a, p b) • A a

theorem eval_clearPoleDenominators (p : Atom → MvPolynomial σ F)
    (A : Atom → Matrix I I (MvPolynomial σ F)) (t : σ → F)
    (hp : ∀ a, MvPolynomial.eval t (p a) ≠ 0) :
    (clearPoleDenominators p A).map (MvPolynomial.eval t) =
      (∏ b, MvPolynomial.eval t (p b)) •
        ∑ a, (MvPolynomial.eval t (p a))⁻¹ • (A a).map (MvPolynomial.eval t) := by
  ext i j
  simp only [clearPoleDenominators, Matrix.map_apply, Matrix.sum_apply, Matrix.smul_apply,
    smul_eq_mul, map_sum, map_mul, map_prod, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a ha
  rw [← Finset.prod_erase_mul _ _ ha, mul_assoc, ← mul_assoc ((MvPolynomial.eval t) (p a)),
    mul_inv_cancel₀ (hp a), one_mul]

#print axioms commonNonzeroEvaluation
#print axioms det_ne_zero_of_eval
#print axioms eval_clearPoleDenominators

end WTensor
