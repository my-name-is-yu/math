import FiveErase
import FiveOutputInd
import FiveShadowBridge
import FiveBlockChart

namespace FiveBlock

/-- On k disjoint copies of the literal five-polynomial target, every flat
affine-product circuit contains at least seven AND gates per copy. -/
theorem flat_power_lower {k r : ℕ} (h : Achieves (power k).Inputs (power k).target r) :
    k * 7 ≤ r := by
  apply powers_seven _ (erase_of_transverse FiveBlockChart.transverse) h
  intro n gs hp ht
  obtain ⟨i,j,hi,hj⟩ := FiveShadowBridge.select_distinct gs hp ht
  exact ⟨i,j,output_independent,hi,hj⟩

#print axioms flat_power_lower
end FiveBlock
