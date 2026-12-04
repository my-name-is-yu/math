import LowDegree
import Mathlib

namespace B5
open MvPolynomial Matrix
open scoped BigOperators
variable {K : Type*} [CommRing K] [CharP K 2]

/-- Affine translation of the evaluation cube preserves the top coefficient.
Use an extra Boolean switch which selects the translated or untranslated cube. -/
theorem affine_covariance {n : ℕ} (P : Matrix (Fin n) (Fin n) K) (c : Fin n → K)
    (p : MvPolynomial (Fin n) K) (hp : p.totalDegree ≤ n) :
    (∑ z : Fin n → Bool,
      eval (fun i => c i + ∑ j, P i j * boolValue K (z j)) p) =
      coeff (allOnes (Fin n)) p * P.det := by
  classical
  let M : Matrix (Fin (n+1)) (Fin (n+1)) K :=
    Matrix.of (Fin.cons (fun _ => 0) (fun i => Fin.cons (c i) (P i)))
  have hM : M.det = 0 := Matrix.det_eq_zero_of_row_eq_zero 0 (fun _ => rfl)
  let f := rename Fin.succ p
  have hf : f.totalDegree ≤ n+1 := (totalDegree_rename_le _ _).trans (by omega)
  let value (z : Fin (n+1) → Bool) :=
    eval (fun i => ∑ j, M i j * boolValue K (z j)) f
  have hz : (∑ z, value z) = 0 := sum_eval_bool_linear_eq_zero_of_det_eq_zero M hM f hf
  let e := Fin.consEquiv (fun _ : Fin (n+1) => Bool)
  have hv (u : Bool × (Fin n → Bool)) : value (e u) =
      eval (fun i => c i * boolValue K u.1 + ∑ j, P i j * boolValue K (u.2 j)) p := by
    simp only [value, f, eval_rename, Function.comp_def]
    apply congrArg (fun v : Fin n → K => eval v p)
    funext i
    rw [Fin.sum_univ_succ]
    simp [M, e, Fin.consEquiv]
  have combined := (e.sum_comp value).trans hz
  simp_rw [hv] at combined
  rw [Fintype.sum_prod_type] at combined
  simp [boolValue, add_comm] at combined
  have cv := linear_covariance P p hp
  simp only [boolValue] at cv ⊢
  apply Eq.trans _ cv
  simpa using (CharTwo.add_eq_zero.mp combined).symm

#print axioms affine_covariance
end B5
