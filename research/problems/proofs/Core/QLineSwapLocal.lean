import Core.IntercyclicPin
import Mathlib.Data.Complex.Basic

/-! A four-line edge replacement for the inversion-weighted sum at a fourth root. -/

namespace QLineSwap
open Finset

/-- The original row and column have index zero. The old edge is removed. -/
def support : Fin 5 → List (Fin 5) :=
  ![[1], [1, 2, 3], [2, 3], [3, 4], [0, 4]]

def localEdge (r c : Fin 5) : Prop := c ∈ support r

instance (r c : Fin 5) : Decidable (localEdge r c) :=
  List.instDecidableMemOfLawfulBEq ..

/-- Swapping the positions of the first two new rows gives the conjugate activity. -/
def rowOrder : Bool → Equiv.Perm (Fin 5)
  | false => Equiv.refl _
  | true => Equiv.swap 1 2

def localBoard (minus : Bool) (r c : Fin 5) : Prop := localEdge (rowOrder minus r) c

instance (minus : Bool) (r c : Fin 5) : Decidable (localBoard minus r c) :=
  inferInstanceAs (Decidable (localEdge (rowOrder minus r) c))

/-- In the unused state the missing root pair is treated as an artificial edge. -/
def localLegal (minus : Bool) (p : Fin 5 → Fin 5) : Prop :=
  (∀ r s, p r = p s → r = s) ∧
    ∀ r, localBoard minus r (p r) ∨ r = 0 ∧ p r = 0

instance (minus : Bool) (p : Fin 5 → Fin 5) : Decidable (localLegal minus p) :=
  inferInstanceAs (Decidable (_ ∧ ∀ r : Fin 5, localBoard minus r (p r) ∨ r = 0 ∧ p r = 0))

def firstUsed : Fin 5 → Fin 5 := ![1, 2, 3, 4, 0]
def secondUsed : Fin 5 → Fin 5 := ![1, 3, 2, 4, 0]

theorem local_degree (minus : Bool) :
    (∀ r, (univ.filter (localBoard minus r)).card ≤ (if r = 0 then 1 else 3)) ∧
    (∀ c, (univ.filter fun r => localBoard minus r c).card ≤ (if c = 0 then 1 else 3)) := by
  cases minus <;> decide

theorem no_original_edge (minus : Bool) : ¬ localBoard minus 0 0 := by
  cases minus <;> decide

private theorem local_false (p : Fin 5 → Fin 5) (h : localLegal false p) :
    p = id ∨ p = firstUsed ∨ p = secondUsed := by
  have h0 : p 0 = 1 ∨ p 0 = 0 := by
    simpa [localBoard, rowOrder, localEdge, support] using h.2 0
  have h1 : p 1 = 1 ∨ p 1 = 2 ∨ p 1 = 3 := by
    simpa [localBoard, rowOrder, localEdge, support] using h.2 1
  have h2 : p 2 = 2 ∨ p 2 = 3 := by
    simpa [localBoard, rowOrder, localEdge, support] using h.2 2
  have h3 : p 3 = 3 ∨ p 3 = 4 := by
    simpa [localBoard, rowOrder, localEdge, support] using h.2 3
  have h4 : p 4 = 0 ∨ p 4 = 4 := by
    simpa [localBoard, rowOrder, localEdge, support] using h.2 4
  have dist (r s : Fin 5) (hne : r ≠ s) : (p r).val ≠ (p s).val :=
    fun he => hne (h.1 r s (Fin.ext he))
  have d01 := dist 0 1 (by decide)
  have d04 := dist 0 4 (by decide)
  have d12 := dist 1 2 (by decide)
  have d13 := dist 1 3 (by decide)
  have d23 := dist 2 3 (by decide)
  have d34 := dist 3 4 (by decide)
  simp only [Fin.ext_iff] at h0 h1 h2 h3 h4
  by_cases z : (p 0).val = 0
  · left
    funext r
    fin_cases r <;> apply Fin.ext
    · change (p 0).val = 0; omega
    · change (p 1).val = 1; omega
    · change (p 2).val = 2; omega
    · change (p 3).val = 3; omega
    · change (p 4).val = 4; omega
  · right
    by_cases t : (p 1).val = 2
    · left
      funext r
      fin_cases r <;> apply Fin.ext
      · change (p 0).val = 1; omega
      · change (p 1).val = 2; omega
      · change (p 2).val = 3; omega
      · change (p 3).val = 4; omega
      · change (p 4).val = 0; omega
    · right
      funext r
      fin_cases r <;> apply Fin.ext
      · change (p 0).val = 1; omega
      · change (p 1).val = 3; omega
      · change (p 2).val = 2; omega
      · change (p 3).val = 4; omega
      · change (p 4).val = 0; omega

private theorem rowOrder_inv (minus : Bool) : ∀ r, rowOrder minus (rowOrder minus r) = r := by
  cases minus <;> decide

private theorem rowOrder_zero (minus : Bool) : rowOrder minus 0 = 0 := by
  cases minus <;> decide

theorem local_legal_iff (minus : Bool) (p : Fin 5 → Fin 5) :
    localLegal minus p ↔
      p = rowOrder minus ∨ p = firstUsed ∘ rowOrder minus ∨
        p = secondUsed ∘ rowOrder minus := by
  constructor
  · intro h
    have h' : localLegal false (p ∘ rowOrder minus) := by
      constructor
      · intro r s he
        exact (rowOrder minus).injective (h.1 _ _ he)
      · intro r
        rcases h.2 (rowOrder minus r) with hl | ⟨hr, hc⟩
        · left
          rw [localBoard, rowOrder_inv] at hl
          exact hl
        · right
          exact ⟨(rowOrder minus).injective (hr.trans (rowOrder_zero minus).symm), hc⟩
    rcases local_false _ h' with e | e | e
    · left
      funext r
      simpa [rowOrder_inv, Function.comp_def] using congrFun e (rowOrder minus r)
    · right; left
      funext r
      simpa [rowOrder_inv, Function.comp_def] using congrFun e (rowOrder minus r)
    · right; right
      funext r
      simpa [rowOrder_inv, Function.comp_def] using congrFun e (rowOrder minus r)
  · rintro (rfl | rfl | rfl) <;> cases minus <;> decide

def localCount (p : Fin 5 → Fin 5) (unused : Bool) : ℕ :=
  ∑ r : Fin 5, ∑ s : Fin 5,
    if r < s ∧ p s < p r ∧ (!unused || r ≠ 0 ∧ s ≠ 0) then 1 else 0

theorem local_count : ∀ minus : Bool,
    localCount (rowOrder minus) true = (if minus then 1 else 0) ∧
    localCount (firstUsed ∘ rowOrder minus) false = (if minus then 5 else 4) ∧
    localCount (secondUsed ∘ rowOrder minus) false = (if minus then 4 else 5) := by decide

theorem local_ports (minus : Bool) :
    rowOrder minus 0 = 0 ∧
    (∀ r, firstUsed (rowOrder minus r) = 0 ↔ r = 4) ∧
    (∀ r, secondUsed (rowOrder minus r) = 0 ↔ r = 4) ∧
    firstUsed (rowOrder minus 0) = 1 ∧ secondUsed (rowOrder minus 0) = 1 := by
  cases minus <;> decide

end QLineSwap
