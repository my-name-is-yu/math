import Classes39
import Mathlib.Logic.Equiv.Fin.Rotate

namespace PermanentMod.Classes39

/-- Labels on the two tracks are equal at the left cap. At the right cap
the mate of track0 i is track1 (i+1 modulo L). Thus there is only one bit. -/
theorem cap_sync {l : ℕ} (x y : Fin (l+1) → Bool)
    (left : ∀ i, x i = y i) (right : ∀ i, x i = y (finRotate (l+1) i)) :
    ∃ b : Bool, ∀ i, x i = b ∧ y i = b := by
  have hx (i : Fin (l+1)) : x i = x 0 := by
    induction i using Fin.induction with
    | zero => rfl
    | succ j ih =>
      have s := (left (finRotate (l+1) j.castSucc)).trans (right j.castSucc).symm
      simpa [Fin.coeSucc_eq_succ] using s.trans ih
  exact ⟨x 0,fun i => ⟨hx i,(left i).symm.trans (hx i)⟩⟩

/-- A decreasing-chain rank in [0,d) splits into two groups whose separate
decreasing-chain ranks are in [0,h) whenever d ≤ 2h. -/
theorem split_levels {k d h : ℕ} (q : Fin k → ℕ) (rank : Fin k → Fin d)
    (inc : ∀ i j, i<j → q j<q i → rank i < rank j) (bound : d ≤ 2*h) :
    ∃ owner : Fin k → Bool, ∃ tag : Fin k → Fin h,
      ∀ i j, i<j → q j<q i → owner i = owner j → tag i < tag j := by
  let owner (i : Fin k) := decide (h ≤ (rank i).val)
  let tag (i : Fin k) : Fin h := ⟨if (rank i).val < h then (rank i).val else (rank i).val-h,
    by have a := (rank i).isLt; split <;> omega⟩
  refine ⟨owner,tag,?_⟩
  intro i j hij rev eq
  have u := inc i j hij rev
  change (rank i).val < (rank j).val at u
  by_cases s : (rank j).val < h
  · have t : (rank i).val < h := by omega
    change (tag i).val < (tag j).val
    simpa only [tag,if_pos s,if_pos t] using u
  · have sj : h ≤ (rank j).val := by omega
    have si : h ≤ (rank i).val := by simpa [owner,sj] using eq
    have t : ¬(rank i).val < h := by omega
    change (tag i).val < (tag j).val
    simp only [tag,if_neg s,if_neg t]
    omega

#print axioms cap_sync
#print axioms split_levels
end PermanentMod.Classes39
