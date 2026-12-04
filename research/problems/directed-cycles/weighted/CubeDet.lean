import Core.PointExtraction

namespace CubeDet
open Finset Matrix

variable {R : Type*} [CommRing R] [CharP R 2]

theorem permanent_eq_det {n : ℕ} (A : Matrix (Fin n) (Fin n) R) :
    A.permanent = A.det := by
  classical
  rw [Matrix.det_apply', Matrix.permanent]
  apply sum_congr rfl
  intro σ _
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h
  · simp [h]
  · have neg : (-1 : R) = 1 := by
      have h2 : (2 : R) = 0 := CharP.cast_eq_zero R 2
      linear_combination -h2
    simp [h, neg]

theorem cube_det {n : ℕ} (A : Matrix (Fin n) (Fin n) R) :
    (∑ z : Fin n → Bool, ∏ i, ∑ j, A i j * (if z j then (1 : R) else 0)) = A.det := by
  classical
  have hz : (∑ _ : Bool, (1 : R)) = 0 := by
    simpa using (CharP.cast_eq_zero R 2)
  have hm : (∑ z : Bool, (1 : R) * (if z then 1 else 0)) = 1 := by simp
  have h := PointExtraction.extract (fun _ : Bool => (1 : R)) (fun z => if z then 1 else 0) hz A
  simpa [Matrix.mulVec, dotProduct, hm, permanent_eq_det] using h

end CubeDet
