import Phi.Amplification

namespace SwapBound

/-- Iterating the ungrouped product preserves the exact number of summands and cost. -/
theorem represents_power {b J : ℕ} {A : Fin J → Tensor b} (H : Represents A)
    (m : ℕ) (hm : 1 ≤ m) :
    ∃ B : Fin (J^m) → Tensor (b^m), Represents B ∧ cost B = cost A ^ m := by
  let witness (q count : ℕ) (z : ℝ) := ∃ B : Fin count → Tensor q, Represents B ∧ cost B = z
  change witness (b^m) (J^m) (cost A ^ m)
  induction m, hm using Nat.le_induction with
  | base =>
    simp only [pow_one]
    exact ⟨A,H,rfl⟩
  | succ m _ ih =>
    obtain ⟨B,hB,hc⟩ := ih
    simp only [pow_succ]
    exact ⟨prodFamily B A, prod_represents hB H, (cost_prod B A).trans (congrArg (· * cost A) hc)⟩

/-- A strict rational swap certificate yields one in every positive power dimension. -/
theorem strict_certificate_power {b J : ℕ} {A : Fin J → Tensor b} (H : Represents A)
    (strict : cost A < (b : ℝ)^Real.sqrt 2) (m : ℕ) (hm : 1 ≤ m) :
    ∃ B : Fin (J^m) → Tensor (b^m), Represents B ∧ cost B < ((b^m : ℕ) : ℝ)^Real.sqrt 2 := by
  obtain ⟨B,hB,hc⟩ := represents_power H m hm
  refine ⟨B,hB,?_⟩
  rw [hc,Nat.cast_pow,← Real.rpow_pow_comm (Nat.cast_nonneg b)]
  exact pow_lt_pow_left₀ strict (Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _) (by omega)

end SwapBound
