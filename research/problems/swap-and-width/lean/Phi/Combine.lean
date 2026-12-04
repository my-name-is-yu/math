import Phi.Scalar
import Phi.Restriction

namespace SwapBound
open Finset

theorem weighted_sum {m : ℕ} (f : Fin m → ℕ → ℝ) (n : ℕ) :
    weighted (fun d => ∑ j, f j d) n = ∑ j, weighted (f j) n := by
  induction n with
  | zero => simp only [weighted, sum_div]
  | succ n ih =>
    simp only [weighted, ih, sum_add_distrib, ← sum_div, sum_sub_distrib]

/-- The boundary surplus is kept for the next summation-by-parts step. -/
theorem surplus (F G : ℕ → ℝ) (n : ℕ)
    (H : ∀ d, 1 ≤ d → d ≤ n+1 → G d ≤ F d) :
    weighted G n + (F (n+1)-G (n+1))/(2*(n:ℝ)+3) ≤ weighted F n := by
  induction n with
  | zero =>
    simp only [weighted, Nat.cast_zero, mul_zero, zero_add]
    linarith [H 1 le_rfl le_rfl]
  | succ n ih =>
    specialize ih (fun d hd h => H d hd (by omega))
    have hn : 0 ≤ (n:ℝ) := Nat.cast_nonneg n
    have he : 0 ≤ F (n+2)-G (n+2) := sub_nonneg.mpr (H _ (by omega) (by omega))
    have dec := div_le_div_of_nonneg_left he (by linarith : 0 < 2*(n:ℝ)+3)
        (by linarith : 2*(n:ℝ)+3 ≤ 2*((n:ℝ)+1)+3)
    rw [weighted, weighted]
    push_cast
    calc
      _ ≤ weighted G n + (G (n+2)-G (n+1))/(2*(n:ℝ)+3) +
          (F (n+2)-G (n+2))/(2*(n:ℝ)+3) := add_le_add le_rfl dec
      _ = (weighted G n + (F (n+1)-G (n+1))/(2*(n:ℝ)+3)) +
          (F (n+2)-F (n+1))/(2*(n:ℝ)+3) := by ring
      _ ≤ _ := add_le_add ih le_rfl

theorem weighted_linear (q : ℝ) (n : ℕ) :
    weighted (fun d => 2*q*d) n =
      q*(1+2*∑ i ∈ range n, 1/(2*(i:ℝ)+3)) := by
  induction n with
  | zero => simp [weighted]
  | succ n ih =>
    rw [weighted, ih, sum_range_succ]
    push_cast
    ring

theorem cost_lower {q m} (hq : 2 ≤ q) (A : Fin m → Tensor q) (h : Represents A) :
    (harmonic q : ℝ) ≤ cost A := by
  let f (j : Fin m) (d : ℕ) := profile d (row (A j)).rank (col (A j)).rank
  let F (d : ℕ) := ∑ j, f j d
  let G (d : ℕ) := 2*(q:ℝ)*d
  have tests (d : ℕ) (hd : d ≤ q) : G d ≤ F d := by
    have ht := Nat.add_le_add (restricted_sum hd A h) (flipped_sum hd A h)
    unfold G F f profile
    rw [sum_add_distrib]
    rw [show 2*(q:ℝ)*d=q*d+q*d by ring]
    exact_mod_cast ht
  let n := q-1
  have e : n+1=q := by dsimp [n]; omega
  have hs := surplus F G n (fun d _ hle => tests d (hle.trans e.le))
  have nonneg : 0 ≤ (F (n+1)-G (n+1))/(2*(n:ℝ)+3) :=
    div_nonneg (sub_nonneg.mpr (tests _ e.le)) (by positivity)
  calc
    (harmonic q : ℝ) = weighted G n := by
      dsimp only [G]; rw [weighted_linear]; unfold harmonic; push_cast; rfl
    _ ≤ weighted F n := le_trans (le_add_of_nonneg_right nonneg) hs
    _ = ∑ j, weighted (f j) n := weighted_sum f n
    _ ≤ cost A := sum_le_sum fun j _ => weighted_item (Nat.cast_nonneg _) (Nat.cast_nonneg _) n

theorem phi_lower {q} (hq : 2 ≤ q) : (harmonic q : ℝ) ≤ Phi q := by
  apply le_csInf
  · refine ⟨cost (fun _ : Fin 1 => swap q), 1, (fun _ => swap q), ?_, rfl⟩
    intro x y u v
    simp
  · rintro z ⟨m,A,h,rfl⟩
    exact cost_lower hq A h

end SwapBound
