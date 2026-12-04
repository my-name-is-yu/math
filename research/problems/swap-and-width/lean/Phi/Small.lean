import Phi.Basic

namespace SwapBound

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem finite_comparison : ∀ i : Fin 42, 2 ≤ i.val →
    (i.val : ℚ)^99 < (harmonic i.val)^70 := by decide +kernel

theorem small_numeric {q : ℕ} (lo : 2 ≤ q) (hi : q ≤ 41) :
    (q : ℝ)^Real.sqrt 2 < (harmonic q : ℝ) := by
  have exactQ := finite_comparison ⟨q,by omega⟩ lo
  have exactR : (q:ℝ)^99 < (harmonic q : ℝ)^70 := by exact_mod_cast exactQ
  have hq : 1 ≤ (q:ℝ) := by exact_mod_cast (show 1 ≤ q by omega)
  have hpos : 0 ≤ (harmonic q : ℝ) := by unfold harmonic; positivity
  have expBound : Real.sqrt 2 ≤ 99/70 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  apply (Real.rpow_le_rpow_of_exponent_le hq expBound).trans_lt
  apply (Real.rpow_lt_rpow_iff (Real.rpow_nonneg (by positivity) _) hpos
    (show (0:ℝ)<70 by norm_num)).mp
  rw [← Real.rpow_mul (by positivity), show (99/70:ℝ)*70=99 by norm_num]
  simpa using exactR

end SwapBound
