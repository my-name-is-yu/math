import FieldCost
import Schedule

/-! Cost of a bit-addressed RAM with sequential bit windows for local arithmetic.
Control counts are in indexed word instructions, arithmetic counts in bit slots. -/
namespace H4.Resources

open H4.FieldCost H4.Schedule

/-- A rectangular traversal of a rows-by-columns array. Charge one loop guard at
exit and one guard, index update and address computation for each iteration. -/
def scan (k body : ℕ) := 1 + k*(3+body)

/-- Index instructions only. All data movement, including comparisons and pivot
search, may be charged even if the corresponding field operation is skipped. -/
def pivotControl (n : ℕ) := scan n
  (scan n 2 + scan (2*n) 4 + scan (2*n) 4 + scan n (scan (2*n) 6) + 8)
def basisControl (n : ℕ) := scan n (scan n 10) + pivotControl n + 8
def pointControl (n : ℕ) :=
  scan n 12 + 3*scan n (scan n 8) + pivotControl n + 8

def control (n tests samples : ℕ) :=
  scan n (scan n 4) + scan tests (basisControl n) +
  scan samples (scan (points n) (pointControl n) + 8) +
  scan samples (scan samples 10)

private theorem control_unit {n : ℕ} (hn : 2 ≤ n) :
    basisControl n + 3 ≤ 256*n^3 ∧ pointControl n + 3 ≤ 256*n^3 ∧
    scan n (scan n 4) + 4 ≤ 32*n^3 := by
  have h1 : 1 ≤ n := by omega
  have h2 : n ≤ n^2 := by simpa [pow_two] using Nat.mul_le_mul_left n h1
  have h3 : n^2 ≤ n^3 := by exact (Nat.le_mul_of_pos_right (n^2) h1).trans_eq (by ring)
  simp only [basisControl, pointControl, pivotControl, scan]
  refine ⟨?_, ?_, ?_⟩ <;> nlinarith only [h1,h2,h3]

theorem control_le {n t s : ℕ} (hn : 2 ≤ n) (ht : t ≤ 2*(n/2)+1)
    (hs : s ≤ 2*(n/2)+1) :
    control n t s ≤ 2048*(n/2+1)*n^3*(points n+1) := by
  obtain ⟨hb,hp,hi⟩ := control_unit hn
  have ht' : t ≤ 2*(n/2+1) := by omega
  have hs' : s ≤ 2*(n/2+1) := by omega
  have hs'' : s ≤ n+1 := by omega
  have h1 : 1 ≤ n := by omega
  have h2 : n ≤ n^2 := by simpa [pow_two] using Nat.mul_le_mul_left n h1
  have h3 : n^2 ≤ n^3 := by exact (Nat.le_mul_of_pos_right (n^2) h1).trans_eq (by ring)
  have a := Nat.mul_le_mul ht' hb
  have b := Nat.mul_le_mul_left (points n) hp
  have c := Nat.mul_le_mul hs' (show 12 + points n*(pointControl n+3) ≤
      12*n^3 + points n*(256*n^3) by omega)
  have e := Nat.mul_le_mul hs' (show 4 + s*13 ≤ 32*n^3 by nlinarith)
  have hi' : scan n (scan n 4) + 3 ≤ 32*n^3*(n/2+1) :=
    (by omega : scan n (scan n 4) + 3 ≤ 32*n^3) |>.trans (Nat.le_mul_of_pos_right _ (by omega))
  unfold control
  simp only [scan] at e ⊢
  simp only [scan] at hi'
  nlinarith only [a,b,c,e,hi', Nat.zero_le ((n/2+1)*n^3*points n)]

/-- The largest arithmetic instruction includes an inverse. The word instruction
budget includes address arithmetic on O(d)-bit offsets and cell transfer. -/
def arithmeticSlot (d : ℕ) := max (addCost d) (max (productCost d) (inverseCost d))
def indexSlot (d : ℕ) := 128*d^2

theorem arithmeticSlot_le {d : ℕ} (hd : 0 < d) : arithmeticSlot d ≤ 30*d^3 := by
  have h2 : d ≤ d^2 := by simpa [pow_two] using Nat.mul_le_mul_left d hd
  have h3 : d^2 ≤ d^3 := by exact (Nat.le_mul_of_pos_right (d^2) hd).trans_eq (by ring)
  simp only [arithmeticSlot, max_le_iff, addCost]
  exact ⟨by omega, by have := productCost_le hd; omega, inverseCost_le hd⟩

def trialBits (n e d t s : ℕ) :=
  preparationCost d + e*d + trialOps n t s * arithmeticSlot d + control n t s * indexSlot d

theorem trialBits_le {n e d t s : ℕ} (hn : 2 ≤ n) (hd : 0 < d)
    (ht : t ≤ 2*(n/2)+1) (hs : s ≤ 2*(n/2)+1) :
    trialBits n e d t s ≤ 54*2^d*2^(d/2)*d^2 + e*d +
      264064*(n/2+1)*n^3*d^3*(points n+1) := by
  have h3 : d^2 ≤ d^3 := by exact (Nat.le_mul_of_pos_right (d^2) hd).trans_eq (by ring)
  have h := Nat.mul_le_mul (trial_ops_le hn ht hs) (arithmeticSlot_le hd)
  have j := Nat.mul_le_mul (control_le hn ht hs) (Nat.mul_le_mul_left 128 h3)
  unfold trialBits indexSlot
  nlinarith only [preparationCost_le hd, h, j]

/-- Field words, addresses, or digits in a uniform slot. The extra term is
scratch for sequential field arithmetic and the irreducible search. -/
def spaceBits (n d : ℕ) := trialCells n * (4*(d + Nat.clog 2 n + 1)) + 64*(d+1)
theorem spaceBits_le {n : ℕ} (hn : 2 ≤ n) (d : ℕ) :
    spaceBits n d ≤ 192*n^2*(d + Nat.clog 2 n + 1) := by
  let w := d + Nat.clog 2 n + 1
  have h := Nat.mul_le_mul_right (4*w) (trial_cells_le hn)
  have h' : 64*(d+1) ≤ 64*w := by dsimp [w]; omega
  have h'' : 64*w ≤ 64*w*n^2 := Nat.le_mul_of_pos_right _ (by positivity)
  change trialCells n * (4*w) + 64*(d+1) ≤ 192*n^2*w
  nlinarith only [h, h', h'']

/-- Select at most m+1 good nodes from 2m+1 distinct candidates, even when
the first m tested are all bad. This counts the nodes, independent of their order. -/
theorem enough_good {K : Type*} [DecidableEq K] (nodes bad : Finset K) (m : ℕ)
    (hn : nodes.card = 2*m+1) (hb : bad.card ≤ m) :
    ∃ chosen ⊆ nodes \ bad, chosen.card = m+1 := by
  apply Finset.exists_subset_card_eq
  have := Finset.le_card_sdiff bad nodes
  omega

/-- Relative to a full weight table, the non-arcs are entirely free. -/
def ignoreUnused {A U : Type*} (good : Set A) :
    {p : A × U // p.1 ∈ good} ≃ (good × U) where
  toFun p := (⟨p.1.1, p.2⟩,p.1.2)
  invFun p := ⟨(p.1.1,p.2),p.1.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem unused_count {A U : Type*} [Fintype A] [Fintype U] (good : Set A)
    [Fintype good] [Fintype {p : A × U // p.1 ∈ good}] :
    Fintype.card {p : A × U // p.1 ∈ good} = Fintype.card good * Fintype.card U := by
  rw [Fintype.card_congr (ignoreUnused good), Fintype.card_prod]

/-- All misses on independent runs form a product space. -/
theorem repeatedMiss {A : Type*} [Fintype A] (bad : Set A) [Fintype bad] (h : ℕ)
    (hq : 4*Fintype.card bad ≤ Fintype.card A) :
    4^h * Fintype.card (Fin h → bad) ≤ Fintype.card (Fin h → A) := by
  simpa [Fintype.card_fun, ← mul_pow] using Nat.pow_le_pow_left hq h

theorem sequentialTime {n e d h : ℕ} (tests samples : Fin h → ℕ)
    (hn : 2 ≤ n) (hd : 0 < d) (ht : ∀ i, tests i ≤ 2*(n/2)+1)
    (hs : ∀ i, samples i ≤ 2*(n/2)+1) :
    ∑ i, trialBits n e d (tests i) (samples i) ≤ h * (54*2^d*2^(d/2)*d^2 + e*d +
      264064*(n/2+1)*n^3*d^3*(points n+1)) := by
  simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => trialBits_le
    (e := e) hn hd (ht i) (hs i))

end H4.Resources
