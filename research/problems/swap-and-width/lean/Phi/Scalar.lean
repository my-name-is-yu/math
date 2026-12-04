import Phi.Basic

namespace SwapBound
open Finset

/-- Sum of the two restriction bounds at scale d, before division by d. -/
def profile (d r s : ℝ) := min r (d^2*s) + min s (d^2*r)

/-- Summation by parts on the positive integers. Index n ends at scale n+1. -/
noncomputable def weighted (F : ℕ → ℝ) : ℕ → ℝ
  | 0 => F 1 / 2
  | n+1 => weighted F n + (F (n+2) - F (n+1)) / (2*(n:ℝ)+3)

lemma chord {x d : ℝ} (hx : 0 ≤ x) (hd : 0 ≤ d) :
    min (x^2) ((d+1)^2) - min (x^2) (d^2) ≤
      (2*d+1) * (min x (d+1) - min x d) := by
  rcases le_total x d with h | h
  · have h' : x ≤ d+1 := by linarith
    rw [min_eq_left (pow_le_pow_left₀ hx h' 2), min_eq_left (pow_le_pow_left₀ hx h 2),
        min_eq_left h', min_eq_left h]
    simp
  · rw [min_eq_right (pow_le_pow_left₀ hd h 2), min_eq_right h]
    rcases le_total x (d+1) with k | k
    · rw [min_eq_left (pow_le_pow_left₀ hx k 2), min_eq_left k]
      nlinarith [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr k)]
    · rw [min_eq_right (pow_le_pow_left₀ (by linarith) k 2), min_eq_right k]
      linarith only [le_of_eq (show (d+1)^2-d^2=(2*d+1)*(d+1-d) by ring)]

lemma profile_normal {s x d : ℝ} (hs : 0 ≤ s) (hx : 1 ≤ x) (hd : 1 ≤ d) :
    profile d (s*x^2) s = s*(min (x^2) (d^2) + 1) := by
  have h : s ≤ d^2 * (s*x^2) := by
    calc s = 1*(s*1) := by ring
         _ ≤ d^2*(s*x^2) := by gcongr <;> nlinarith
  unfold profile
  rw [min_eq_left h, mul_add, mul_one, mul_min_of_nonneg _ _ hs]
  ring_nf

lemma weighted_normal {s x : ℝ} (hs : 0 ≤ s) (hx : 1 ≤ x) (n : ℕ) :
    weighted (fun d => profile d (s*x^2) s) n ≤ s * min x ((n:ℝ)+1) := by
  induction n with
  | zero =>
    simp only [weighted, Nat.cast_one, Nat.cast_zero, zero_add, profile_normal hs hx le_rfl,
      one_pow, min_eq_right hx, min_eq_right (show 1 ≤ x^2 by nlinarith)]
    linarith
  | succ n ih =>
    rw [weighted]
    push_cast
    set t := (n : ℝ)
    have ht : 0 ≤ t := Nat.cast_nonneg n
    rw [profile_normal hs hx (by linarith : 1 ≤ t+2),
        profile_normal hs hx (by linarith : 1 ≤ t+1)]
    have h := mul_le_mul_of_nonneg_left (chord (show 0 ≤ x by linarith)
      (show 0 ≤ t+1 by linarith)) hs
    rw [show t+1+1=t+2 by ring] at h ⊢
    apply (add_le_add ih le_rfl).trans
    rw [← le_sub_iff_add_le', div_le_iff₀ (by linarith)]
    nlinarith only [h]

lemma weighted_ordered {r s : ℝ} (hs : 0 ≤ s) (hle : s ≤ r) (n : ℕ) :
    weighted (fun d => profile d r s) n ≤ Real.sqrt (r*s) := by
  rcases hs.eq_or_lt with z | hs'
  · subst s
    have h (d : ℕ) : profile d r 0 = 0 := by
      simp [profile, min_eq_right hle, min_eq_left (mul_nonneg (sq_nonneg (d:ℝ)) hle)]
    simp_rw [h]
    simp only [mul_zero, Real.sqrt_zero]
    induction n with
    | zero => simp [weighted]
    | succ n ih => simpa [weighted] using ih
  · let x := Real.sqrt (r/s)
    have hpos : 0 ≤ r/s := div_nonneg (hs.trans hle) hs
    have hx2 : x^2 = r/s := Real.sq_sqrt hpos
    have hx : 1 ≤ x := by
      have h1 := (one_le_div hs').mpr hle
      nlinarith [Real.sqrt_nonneg (r/s)]
    have hr : s*x^2 = r := by rw [hx2]; field_simp
    have root : Real.sqrt (r*s) = s*x := by
      apply (Real.sqrt_eq_iff_mul_self_eq (mul_nonneg (hs.trans hle) hs)
        (mul_nonneg hs (by linarith))).mpr
      linear_combination -s*hr
    rw [root, ← hr]
    exact (weighted_normal hs hx n).trans (mul_le_mul_of_nonneg_left (min_le_left ..) hs)

theorem weighted_item {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) (n : ℕ) :
    weighted (fun d => profile d r s) n ≤ Real.sqrt (r*s) := by
  rcases le_total s r with h | h
  · exact weighted_ordered hs h n
  · simpa only [profile, add_comm, mul_comm] using weighted_ordered hr h n

end SwapBound
