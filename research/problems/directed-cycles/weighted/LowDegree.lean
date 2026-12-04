import Covariance

open scoped BigOperators
open MvPolynomial

namespace B5

variable {R : Type*} [CommRing R]

private theorem homogeneous_linear_eval₂ {n d : ℕ} (A : Matrix (Fin n) (Fin n) R)
    (p : MvPolynomial (Fin n) R) (hp : p.IsHomogeneous d) :
    (eval₂ C (fun i ↦ linearForm (A i)) p).IsHomogeneous d := by
  have hlinear (i : Fin n) : (linearForm (A i)).IsHomogeneous 1 := by
    unfold linearForm
    exact IsHomogeneous.sum _ _ _ (fun j _ ↦
      (isHomogeneous_X (R := R) j).C_mul (A i j))
  simpa using hp.eval₂ C (fun i ↦ linearForm (A i))
    (fun a ↦ isHomogeneous_C _ a) hlinear

private theorem eval_linear_eval₂ {n : ℕ} (A : Matrix (Fin n) (Fin n) R)
    (x : Fin n → R) (p : MvPolynomial (Fin n) R) :
    eval x (eval₂ C (fun i ↦ linearForm (A i)) p) =
      eval (fun i ↦ ∑ j, A i j * x j) p := by
  rw [eval_eval₂]
  have hc : (eval x).comp C = RingHom.id R := by
    ext a
    simp
  simp only [hc, eval₂_id, eval_linearForm]

private theorem allOnes_degree (n : ℕ) : (allOnes (Fin n)).degree = n := by
  simp [Finsupp.degree_eq_sum]

variable [CharP R 2]

/-- Homogeneous components below the top degree vanish in the cube sum after
any linear substitution. -/
theorem sum_eval_bool_linear_eq_zero_of_homogeneous_lt {n d : ℕ}
    (A : Matrix (Fin n) (Fin n) R) (p : MvPolynomial (Fin n) R)
    (hp : p.IsHomogeneous d) (hd : d < n) :
    (∑ b : Fin n → Bool, eval (fun i ↦ ∑ j, A i j * boolValue R (b j)) p) = 0 := by
  let q := eval₂ C (fun i ↦ linearForm (A i)) p
  have hq : q.IsHomogeneous d := homogeneous_linear_eval₂ A p hp
  have hdegree : q.totalDegree ≤ Fintype.card (Fin n) := by
    simpa using hq.totalDegree_le.trans hd.le
  have hpoint (b : Fin n → Bool) :
      eval (fun i ↦ ∑ j, A i j * boolValue R (b j)) p =
        eval (fun j ↦ boolValue R (b j)) q :=
    (eval_linear_eval₂ A (fun j ↦ boolValue R (b j)) p).symm
  simp_rw [hpoint]
  rw [sum_eval_bool_eq_coeff q hdegree]
  exact hq.coeff_eq_zero (by rw [allOnes_degree]; omega)

omit [CharP R 2] in
private theorem sum_components_of_degree_le {n : ℕ} (p : MvPolynomial (Fin n) R)
    (hp : p.totalDegree ≤ n) :
    (∑ d ∈ Finset.range (n + 1), homogeneousComponent d p) = p := by
  calc
    _ = ∑ d ∈ Finset.range (p.totalDegree + 1), homogeneousComponent d p := by
      symm
      apply Finset.sum_subset (Finset.range_mono (by omega))
      intro d _ h
      apply homogeneousComponent_eq_zero
      simp only [Finset.mem_range] at h
      omega
    _ = p := sum_homogeneousComponent p

/-- The Boolean cube sum after linear substitution is the all-ones
coefficient multiplied by the determinant, for all bounded-degree inputs
and all matrices, including singular matrices. -/
theorem linear_covariance {n : ℕ} (A : Matrix (Fin n) (Fin n) R)
    (p : MvPolynomial (Fin n) R) (hp : p.totalDegree ≤ n) :
    (∑ b : Fin n → Bool, eval (fun i ↦ ∑ j, A i j * boolValue R (b j)) p) =
      coeff (allOnes (Fin n)) p * A.det := by
  let x (b : Fin n → Bool) (i : Fin n) := ∑ j, A i j * boolValue R (b j)
  change (∑ b : Fin n → Bool, eval (x b) p) = _
  calc
    _ = ∑ b : Fin n → Bool, ∑ d ∈ Finset.range (n + 1),
        eval (x b) (homogeneousComponent d p) := by
      apply Finset.sum_congr rfl
      intro b _
      rw [← eval_sum, sum_components_of_degree_le p hp]
    _ = ∑ d ∈ Finset.range (n + 1), ∑ b : Fin n → Bool,
        eval (x b) (homogeneousComponent d p) := Finset.sum_comm
    _ = ∑ b : Fin n → Bool, eval (x b) (homogeneousComponent n p) := by
      rw [Finset.sum_range_succ, Finset.sum_eq_zero, zero_add]
      intro d hd
      exact sum_eval_bool_linear_eq_zero_of_homogeneous_lt A _
        (homogeneousComponent_isHomogeneous d p) (Finset.mem_range.mp hd)
    _ = _ := by
      simpa [x, coeff_homogeneousComponent, allOnes_degree] using
        homogeneous_covariance A _ (homogeneousComponent_isHomogeneous n p)

/-- A substitution of determinant zero gives a zero cube sum. -/
theorem sum_eval_bool_linear_eq_zero_of_det_eq_zero {n : ℕ}
    (A : Matrix (Fin n) (Fin n) R) (hA : A.det = 0)
    (p : MvPolynomial (Fin n) R) (hp : p.totalDegree ≤ n) :
    (∑ b : Fin n → Bool, eval (fun i ↦ ∑ j, A i j * boolValue R (b j)) p) = 0 := by
  rw [linear_covariance A p hp, hA, mul_zero]

/-- The coefficient of the squarefree top monomial transforms by the
determinant under linear substitution. -/
theorem linear_change_basis {n : ℕ} (A : Matrix (Fin n) (Fin n) R)
    (p : MvPolynomial (Fin n) R) (hp : p.totalDegree ≤ n) :
    coeff (allOnes (Fin n)) (eval₂ C (fun i ↦ linearForm (A i)) p) =
      coeff (allOnes (Fin n)) p * A.det := by
  let substitute := eval₂Hom C (fun i ↦ linearForm (A i))
  change coeff (allOnes (Fin n)) (substitute p) = _
  calc
    _ = ∑ d ∈ Finset.range (n + 1),
        coeff (allOnes (Fin n)) (substitute (homogeneousComponent d p)) := by
      rw [← coeff_sum, ← map_sum, sum_components_of_degree_le p hp]
    _ = coeff (allOnes (Fin n)) (substitute (homogeneousComponent n p)) := by
      rw [Finset.sum_range_succ, Finset.sum_eq_zero, zero_add]
      intro d hd
      have h := homogeneous_linear_eval₂ A (homogeneousComponent d p)
        (homogeneousComponent_isHomogeneous d p)
      exact h.coeff_eq_zero (by
        rw [allOnes_degree]
        exact Nat.ne_of_gt (Finset.mem_range.mp hd))
    _ = _ := by
      change coeff (allOnes (Fin n))
        (eval₂ C (fun i ↦ linearForm (A i)) (homogeneousComponent n p)) = _
      rw [homogeneous_change_basis A _ (homogeneousComponent_isHomogeneous n p),
        coeff_homogeneousComponent, allOnes_degree, if_pos rfl]

end B5

#print axioms B5.sum_eval_bool_linear_eq_zero_of_homogeneous_lt
#print axioms B5.linear_covariance
#print axioms B5.sum_eval_bool_linear_eq_zero_of_det_eq_zero
#print axioms B5.linear_change_basis
