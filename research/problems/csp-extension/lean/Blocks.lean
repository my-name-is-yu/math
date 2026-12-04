import WeightedCSP
import Eight.SecNetworks_Defs

namespace WeightedCSP

open Finset

/-- Round-robin assignment, including empty groups. -/
def bucket {v g : ℕ} (hg : 0 < g) (a : Fin v) : Fin g := ⟨a.val % g, Nat.mod_lt _ hg⟩

/-- One extra place compared with the floor avoids a separate divisible case. -/
def slots (v g : ℕ) := v / g + 1

theorem bucket_bound {v g : ℕ} (hg : 0 < g) (j : Fin g) :
    (univ.filter fun a : Fin v => bucket hg a = j).card ≤ slots v g := by
  let s := univ.filter fun a : Fin v => bucket hg a = j
  have h := card_le_card_of_injOn (s := s) (t := range (slots v g))
    (fun a : Fin v => a.val / g) (by
      intro a _
      exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right a.isLt.le))) (by
      intro a ha b hb hab
      change a.val / g = b.val / g at hab
      have ea := congrArg Fin.val (mem_filter.mp ha).2
      have eb := congrArg Fin.val (mem_filter.mp hb).2
      change a.val % g = j.val at ea
      change b.val % g = j.val at eb
      apply Fin.ext
      calc a.val = a.val % g + g * (a.val / g) := (Nat.mod_add_div _ _).symm
           _ = b.val % g + g * (b.val / g) := by rw [ea, eb, hab]
           _ = b.val := Nat.mod_add_div _ _)
  simpa [s] using h

theorem slots_mass (v g : ℕ) : g * slots v g ≤ v + g := by
  unfold slots
  rw [Nat.mul_add, Nat.mul_one]
  exact Nat.add_le_add_right (Nat.mul_div_le v g) g

def stateWidth (v n d g : ℕ) := ((d+1)*Nat.clog 2 n)*slots v g
def valueWidth (v w g : ℕ) := w*(slots v g + slots v g * slots v g)+1

theorem stateWidth_pos {v n d g : ℕ} (hn : 2 ≤ n) : 1 ≤ stateWidth v n d g := by
  have hs : 0 < Nat.clog 2 n := by
    by_contra! h
    have := (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mp h
    simp at this
    omega
  exact Nat.mul_pos (Nat.mul_pos (by omega) hs) (Nat.succ_pos _)

theorem total_width (v n d g : ℕ) :
    g * stateWidth v n d g ≤ (v+g)*((d+1)*Nat.clog 2 n) := by
  unfold stateWidth
  calc g * (((d+1)*Nat.clog 2 n)*slots v g) =
          (g * slots v g)*((d+1)*Nat.clog 2 n) := by ring
       _ ≤ _ := Nat.mul_le_mul_right _ (slots_mass v g)

end WeightedCSP
