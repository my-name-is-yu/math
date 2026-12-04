import Phi.Basic

namespace SwapBound
open Matrix Finset
variable {q d m : ℕ}

/-- Both indices are ordered (unrestricted letter, restricted letter). -/
def restrict (h : d ≤ q) (A : Tensor q) :
    Matrix (Fin q × Fin d) (Fin q × Fin d) ℚ :=
  fun i j => A i.1 (i.2.castLE h) (j.2.castLE h) j.1

theorem restrict_swap (h : d ≤ q) : restrict h (swap q) = 1 := by
  ext ⟨x,y⟩ ⟨v,u⟩
  simp [restrict, swap, Matrix.one_apply, Prod.mk.injEq, Fin.ext_iff]

theorem rank_sum_le {I J K : Type} [Fintype I] [Fintype J] (s : Finset K)
    (A : K → Matrix I J ℚ) : (∑ j ∈ s, A j).rank ≤ ∑ j ∈ s, (A j).rank := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Matrix.rank_zero]
  | insert a s ha ih =>
    simp only [sum_insert ha]
    apply le_trans (b := (A a).rank + (∑ j ∈ s, A j).rank) _ (Nat.add_le_add_left ih _)
    simp only [Matrix.rank]
    rw [Matrix.mulVecLin_add (A a) (∑ j ∈ s, A j)]
    exact (Submodule.finrank_mono (LinearMap.range_add_le (A a).mulVecLin (∑ j ∈ s, A j).mulVecLin)).trans
      (Submodule.finrank_add_le_finrank_add_finrank _ _)

def mask (a : Fin d) : Matrix (Fin q × Fin d) (Fin q × Fin d) ℚ :=
  diagonal (fun i => if i.2 = a then 1 else 0)

def block (h : d ≤ q) (A : Tensor q) (a b : Fin d) :=
  (col A).submatrix (fun i : Fin q × Fin d => (i.1,b.castLE h))
    (fun j : Fin q × Fin d => (a.castLE h,j.1))

def tile (h : d ≤ q) (A : Tensor q) (a b : Fin d) :=
  mask a * block h A a b * mask b

theorem tiles (h : d ≤ q) (A : Tensor q) :
    restrict h A = ∑ a : Fin d, ∑ b : Fin d, tile h A a b := by
  ext i j
  simp [tile, mask, Matrix.sum_apply, diagonal_mul, mul_diagonal,
    block, Matrix.submatrix_apply, col, row, flip, restrict, mul_ite, ite_mul]

theorem rank_restrict_le (h : d ≤ q) (A : Tensor q) :
    (restrict h A).rank ≤ min (row A).rank (d^2 * (col A).rank) := by
  apply le_min
  · exact (row A).rank_submatrix_le (fun i : Fin q × Fin d => (i.1,i.2.castLE h))
      (fun j : Fin q × Fin d => (j.2.castLE h,j.1))
  · have one (a b : Fin d) : (tile h A a b).rank ≤ (col A).rank :=
      (rank_mul_le_left (mask a * block h A a b) (mask b)).trans ((rank_mul_le_right (mask a) (block h A a b)).trans
        ((col A).rank_submatrix_le (fun i : Fin q × Fin d => (i.1,b.castLE h))
          (fun j : Fin q × Fin d => (a.castLE h,j.1))))
    rw [tiles]
    apply (rank_sum_le _ _).trans
    calc
      _ ≤ ∑ a : Fin d, ∑ _b : Fin d, (col A).rank :=
        sum_le_sum (fun a _ => (rank_sum_le _ _).trans (sum_le_sum (fun b _ => one a b)))
      _ = _ := by simp [pow_two, Nat.mul_assoc]

theorem restricted_sum (hd : d ≤ q) (A : Fin m → Tensor q) (H : Represents A) :
    q*d ≤ ∑ j, min (row (A j)).rank (d^2 * (col (A j)).rank) := by
  have E : ∑ j, restrict hd (A j) = 1 := by
    rw [← restrict_swap hd]
    ext i k
    simpa only [Matrix.sum_apply, restrict] using H i.1 (i.2.castLE hd) (k.2.castLE hd) k.1
  have h := rank_sum_le univ (fun j => restrict hd (A j))
  rw [E, rank_one, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at h
  exact h.trans (sum_le_sum (fun j _ => rank_restrict_le hd _))

theorem flipped_sum (hd : d ≤ q) (A : Fin m → Tensor q) (H : Represents A) :
    q*d ≤ ∑ j, min (col (A j)).rank (d^2 * (row (A j)).rank) := by
  apply restricted_sum hd (fun j => flip (A j))
  intro x y u v
  simpa [flip, swap, eq_comm] using H x u y v

end SwapBound
