import Phi.Restriction

namespace SwapBound
open Matrix

/-- The second cut of swap is again swap; both matrix ranks are q². -/
theorem swap_ranks (q : ℕ) : (row (swap q)).rank = q^2 ∧ (col (swap q)).rank = q^2 := by
  have e : row (swap q) = (1 : Matrix (Pair q) (Pair q) ℚ).submatrix
      (Equiv.refl _) (Equiv.prodComm _ _) := by
    ext ⟨x,y⟩ ⟨u,v⟩
    simp [row, swap, Matrix.one_apply]
  have flipEq : flip (swap q) = swap q := by
    funext x y u v
    simp [flip, swap, eq_comm]
  rw [col, flipEq, e, rank_submatrix, rank_one]
  simp [Pair, pow_two]

def identityTensor (q : ℕ) : Tensor q := fun x y u v =>
  (if x = u then 1 else 0) * (if y = v then 1 else 0)

theorem identity_osr (q : ℕ) (hq : 0 < q) : (col (identityTensor q)).rank = 1 := by
  let w : Pair q → ℚ := fun i => if i.1=i.2 then 1 else 0
  have outer : col (identityTensor q) = vecMulVec w w := rfl
  apply Nat.le_antisymm
  · rw [outer]
    exact rank_vecMulVec_le _ _
  · let z : Fin q := ⟨0,hq⟩
    let pick : Fin 1 → Pair q := fun _ => (z,z)
    have E : (col (identityTensor q)).submatrix pick pick = 1 := by
      ext i j
      simp [pick,col,row,flip,identityTensor,Matrix.one_apply,Subsingleton.elim i j]
    have H := (col (identityTensor q)).rank_submatrix_le pick pick
    simpa only [E,rank_one,Fintype.card_fin] using H

example : (row (swap 2)).rank = 4 ∧ (col (swap 2)).rank = 4 := swap_ranks 2
example : (row (swap 3)).rank = 9 ∧ (col (swap 3)).rank = 9 := swap_ranks 3
example : (col (identityTensor 2)).rank = 1 := identity_osr 2 (by decide)
example : (col (identityTensor 3)).rank = 1 := identity_osr 3 (by decide)

end SwapBound
