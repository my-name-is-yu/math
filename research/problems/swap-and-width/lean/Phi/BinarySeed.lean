import Phi.Seed

namespace SwapBound
open Matrix Finset

/-- Second summand equals minus twice the antisymmetric projector. -/
def anti : Tensor 2 := swap 2 - identityTensor 2
def binarySeed : Fin 2 → Tensor 2 := ![identityTensor 2, anti]

theorem binary_represents : Represents binarySeed := by
  intro x y u v
  simp [binarySeed, Fin.sum_univ_two, anti]

private def skew : Pair 2 → ℚ := fun i => if i.1 < i.2 then 1 else if i.2 < i.1 then -1 else 0

theorem binary_ranks : ((row (identityTensor 2)).rank, (col (identityTensor 2)).rank) = (4,1) ∧
    ((row anti).rank, (col anti).rank) = (1,4) := by
  have hI : row (identityTensor 2) = 1 := by
    ext ⟨x,y⟩ ⟨u,v⟩
    fin_cases x <;> fin_cases y <;> fin_cases u <;> fin_cases v <;> decide +kernel
  have hr : row anti = vecMulVec (-skew) skew := by
    ext ⟨x,y⟩ ⟨u,v⟩
    fin_cases x <;> fin_cases y <;> fin_cases u <;> fin_cases v <;> decide +kernel
  have hpos : 0 < (row anti).rank := rank_pos_of_entry (A := row anti)
    (i := (0,1)) (j := (1,0)) (by decide +kernel)
  have hr1 : (row anti).rank = 1 := le_antisymm (hr ▸ rank_vecMulVec_le _ _) hpos
  have hcc : col anti * col anti = 1 := by
    ext ⟨x,y⟩ ⟨u,v⟩
    fin_cases x <;> fin_cases y <;> fin_cases u <;> fin_cases v <;>
      norm_num [mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, anti, col, row, flip, swap, identityTensor, Matrix.one_apply]
  have hc := rank_mul_le_left (col anti) (col anti)
  rw [hcc, rank_one] at hc
  have hc1 := rank_le_card_width (col anti)
  simp [Pair] at hc hc1
  simp [hI, rank_one, Pair, identity_osr 2 (by decide), hr1, le_antisymm hc1 hc]

theorem binary_cost : cost binarySeed = 4 := by
  obtain ⟨hi,ha⟩ := binary_ranks
  have h1 := congrArg Prod.fst hi
  have h2 := congrArg Prod.snd hi
  have h3 := congrArg Prod.fst ha
  have h4 := congrArg Prod.snd ha
  dsimp only at h1 h2 h3 h4
  norm_num [cost, binarySeed, Fin.sum_univ_two, h1,h2,h3,h4, Real.sqrt_eq_iff_eq_sq]

theorem binary_family : ∃ c, AlgebraicPieces 1 c := by
  apply seed_algebraic (b := 2) (by decide) binary_represents (Z := 4) (by norm_num) binary_cost.le
  rw [show (4:ℝ) = 2^2 by norm_num, Real.logb_pow]
  norm_num

end SwapBound
