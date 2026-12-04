import Coefficient
import CubeDet

open scoped BigOperators
open MvPolynomial Finset

namespace B5
variable {R : Type*} [CommRing R] [CharP R 2]

private theorem repeated_of_ne_allOnes {n : ℕ} (d : Fin n →₀ ℕ)
    (hdegree : (∑ i, d i) = n) (hne : d ≠ allOnes (Fin n)) :
    ∃ i, 2 ≤ d i := by
  classical
  by_contra hn
  push Not at hn
  have upper (i : Fin n) : d i ≤ 1 := by have := hn i; omega
  have some_lt : ∃ i : Fin n, d i < 1 := by
    by_contra h
    push Not at h
    apply hne
    ext i
    simp only [allOnes_apply]
    have := upper i
    have := h i
    omega
  obtain ⟨i,hi⟩ := some_lt
  have hs : (∑ i : Fin n, d i) < ∑ _i : Fin n, (1 : ℕ) :=
    Finset.sum_lt_sum (fun i _ => upper i) ⟨i,Finset.mem_univ i,hi⟩
  simp at hs
  omega

end B5

namespace B5
variable {R : Type*} [CommRing R] [CharP R 2]

theorem homogeneous_covariance {n : ℕ} (A : Matrix (Fin n) (Fin n) R)
    (p : MvPolynomial (Fin n) R) (hp : p.IsHomogeneous n) :
    (∑ b : Fin n → Bool,
      eval (fun i => ∑ j, A i j * boolValue R (b j)) p) =
      coeff (allOnes (Fin n)) p * A.det := by
  classical
  let top := allOnes (Fin n)
  let x (b : Fin n → Bool) (i : Fin n) := ∑ j, A i j * boolValue R (b j)
  have decomp : (∑ b : Fin n → Bool, eval (x b) p) =
      ∑ d ∈ p.support, ∑ b : Fin n → Bool, eval (x b) (monomial d (coeff d p)) := by
    calc
      _ = ∑ b : Fin n → Bool, ∑ d ∈ p.support, eval (x b) (monomial d (coeff d p)) := by
        apply Finset.sum_congr rfl
        intro b _
        rw [← eval_sum]
        exact congrArg (eval (x b)) p.as_sum
      _ = _ := Finset.sum_comm
  rw [show (∑ b : Fin n → Bool, eval (x b) p) = _ from decomp]
  have discard (d : Fin n →₀ ℕ) (hd : d ∈ p.support) (hne : d ≠ top) :
      (∑ b : Fin n → Bool, eval (x b) (monomial d (coeff d p))) = 0 := by
    have degree : (∑ i, d i) = n := by
      have h := hp.degree_eq_sum_deg_support hd
      simpa [← Finsupp.sum_fintype d (fun _ v => v) (fun _ => rfl), Finsupp.sum] using h.symm
    exact sum_eval_bool_linear_monomial_eq_zero A d (coeff d p) (by simpa using degree.le)
      (repeated_of_ne_allOnes d degree hne)
  have evaltop (b : Fin n → Bool) : eval (x b) (monomial top (coeff top p)) =
      coeff top p * ∏ i, x b i := by
    simp [eval_monomial, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), top]
  by_cases ht : top ∈ p.support
  · rw [Finset.sum_eq_single top]
    · simp_rw [evaltop, ← Finset.mul_sum]
      rw [show (∑ b : Fin n → Bool, ∏ i, x b i) = A.det by
        simpa [x, boolValue] using CubeDet.cube_det A]
    · intro d hd hne
      exact discard d hd hne
    · intro h; exact (h ht).elim
  · rw [Finset.sum_eq_zero (fun d hd => discard d hd (by intro h; subst d; exact ht hd))]
    have hc : coeff top p = 0 := by
      by_contra hc
      exact ht (MvPolynomial.mem_support_iff.mpr hc)
    change 0 = coeff top p * A.det
    rw [hc, zero_mul]

end B5

namespace B5
variable {R : Type*} [CommRing R] [CharP R 2]

theorem homogeneous_change_basis {n : ℕ} (A : Matrix (Fin n) (Fin n) R)
    (p : MvPolynomial (Fin n) R) (hp : p.IsHomogeneous n) :
    coeff (allOnes (Fin n)) (eval₂ C (fun i => linearForm (A i)) p) =
      coeff (allOnes (Fin n)) p * A.det := by
  classical
  let q := eval₂ C (fun i => linearForm (A i)) p
  have hq : q.IsHomogeneous n := by
    have hl (i : Fin n) : (linearForm (A i)).IsHomogeneous 1 := by
      unfold linearForm
      exact IsHomogeneous.sum _ _ _ (fun j _ => (isHomogeneous_X (R := R) j).C_mul (A i j))
    simpa [q] using hp.eval₂ C (fun i => linearForm (A i)) (fun a => isHomogeneous_C _ a) hl
  rw [← sum_eval_bool_eq_coeff q (by simpa using hq.totalDegree_le)]
  have point (b : Fin n → Bool) : eval (fun i => boolValue R (b i)) q =
      eval (fun i => ∑ j, A i j * boolValue R (b j)) p := by
    simp only [q, eval_eval₂, eval_linearForm]
    have hcomp : (eval (fun i => boolValue R (b i))).comp C = RingHom.id R := by
      ext a; simp
    rw [hcomp, eval₂_id]
  simp_rw [point]
  exact homogeneous_covariance A p hp

end B5

/-- The shear (x₀, x₁) ↦ (x₀+x₁, x₁) has determinant one in F₂. -/
example :
    (∑ b : Fin 2 → Bool,
      ∏ i : Fin 2, ∑ j : Fin 2,
        (![![1, 1], ![0, 1]] : Matrix (Fin 2) (Fin 2) (ZMod 2)) i j *
          B5.boolValue (ZMod 2) (b j)) = 1 := by
  decide

#print axioms B5.homogeneous_change_basis
