import LowDegree

/-! Auxiliary variables can be retained while extracting a squarefree coefficient
in a chosen block. The total degree bound concerns only the active variables. -/
namespace B5
open MvPolynomial
open scoped BigOperators
noncomputable section

variable {K T : Type*} [CommRing K] [CharP K 2] {n : ℕ}

/-- Extract a specified coefficient in untouched parameter variables after the active cube sum. -/
theorem relative_covariance (P : Matrix (Fin n) (Fin n) K)
    (p : MvPolynomial (Fin n) (MvPolynomial T K)) (hp : p.totalDegree ≤ n)
    (d : T →₀ ℕ) :
    (∑ z : Fin n → Bool, coeff d (eval
      (fun i => ∑ j, C (P i j) * boolValue (MvPolynomial T K) (z j)) p)) =
    P.det * coeff d (coeff (allOnes (Fin n)) p) := by
  classical
  have h := linear_covariance (P.map (C : K →+* MvPolynomial T K)) p hp
  have hd : (P.map (C : K →+* MvPolynomial T K)).det = C P.det :=
    ((C : K →+* MvPolynomial T K).map_det P).symm
  rw [hd, mul_comm] at h
  have hc := congrArg (coeff d) h
  simpa only [coeff_sum, coeff_C_mul, Matrix.map_apply] using hc

#print axioms relative_covariance
end
end B5
