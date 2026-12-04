import Phi.Combine
import Phi.Small
import Phi.Examples
import Phi.BinarySeed
import Phi.Layers
import Phi.Packed
import Phi.Powers

namespace SwapBound

/-- No finite rational decomposition in these dimensions is a strict certificate. -/
theorem no_small_certificate {q m} (lo : 2 ≤ q) (hi : q ≤ 41)
    (A : Fin m → Tensor q) (h : Represents A) : ¬ cost A < (q:ℝ) ^ Real.sqrt 2 :=
  not_lt.mpr ((small_numeric lo hi).le.trans (cost_lower lo A h))

theorem small_phi {q : ℕ} (lo : 2 ≤ q) (hi : q ≤ 41) :
    (q : ℝ)^Real.sqrt 2 < Phi q :=
  (small_numeric lo hi).trans_le (phi_lower lo)

end SwapBound
