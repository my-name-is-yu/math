import Phi.Types
import Mathlib.Analysis.SpecialFunctions.Log.Base

namespace SwapBound
open Matrix Finset
set_option backward.isDefEq.respectTransparency false

/-- Integer bit counts rounded only after collecting the whole type. -/
theorem bit_estimate {R T b lam : ℕ} (hR : 0 < R) (hT : 0 < T) (hb : 2 ≤ b)
    {Z : ℝ} (hZ : 1 ≤ Z)
    (bound : Real.sqrt ((R:ℝ)*T) ≤ Z ^ Nat.clog b (2^lam)) :
    ((Nat.clog 2 R + Nat.clog 2 T : ℕ) : ℝ) ≤
      (2 * Real.logb b Z) * lam + (2 * Real.logb 2 Z + 2) := by
  have B : 1 < (b:ℝ) := by exact_mod_cast hb
  have Zp : 0 < Z := by linarith
  have two : (1:ℝ)<2 := by norm_num
  have ceilBound {k a : ℕ} (hk : 1 < (k:ℝ)) (ha : 0<a) :
      (Nat.clog k a : ℝ) < Real.logb k a + 1 := by
    rw [← Real.natCeil_logb_natCast]
    exact Nat.ceil_lt_add_one (Real.logb_nonneg hk (by exact_mod_cast ha))
  have n := ceilBound (a := 2^lam) B (by positivity)
  push_cast at n
  rw [Real.logb_pow] at n
  have h1 := ceilBound (k := 2) (a := R) two hR
  have h2 := ceilBound (k := 2) (a := T) two hT
  have hh := Real.logb_le_logb_of_le two (by positivity : 0 < Real.sqrt ((R:ℝ)*T)) bound
  rw [Real.sqrt_eq_rpow, Real.logb_rpow_eq_mul_logb_of_pos (by positivity),
      Real.logb_mul (by positivity) (by positivity), Real.logb_pow] at hh
  have hz := Real.logb_nonneg two hZ
  have eqn : Real.logb b 2 * Real.logb 2 Z = Real.logb b Z := by
    simp only [Real.logb]
    field_simp [ne_of_gt (Real.log_pos two), ne_of_gt (Real.log_pos B)]
  have hn := mul_le_mul_of_nonneg_right n.le hz
  rw [add_mul, mul_assoc, eqn, one_mul] at hn
  push_cast
  norm_num only [Nat.cast_ofNat] at h1 h2
  nlinarith

theorem rank_pos_of_entry {q} {A : Matrix (Pair q) (Pair q) ℚ} {i j} (h : A i j ≠ 0) :
    0 < A.rank := by
  let pick (k : Pair q) := fun _ : Fin 1 => k
  let D := A.submatrix (pick i) (pick j)
  have d : D.det ≠ 0 := by simpa [D, pick, Matrix.det_fin_one] using h
  have t := A.rank_submatrix_le (pick i) (pick j)
  change D.rank ≤ A.rank at t
  rw [Matrix.rank_of_det_ne_zero d, Fintype.card_fin] at t
  exact t

/-- A pure rank-and-width family; tensors have rational entries. -/
def AlgebraicPieces (ρ : ℝ) (c : ℕ) : Prop := ∀ lam : ℕ, 1 ≤ lam →
  ∃ (m : ℕ) (A : Fin m → Tensor (2^lam)) (R T : Fin m → ℕ),
    Represents A ∧ m ≤ (2*lam)^c ∧ ∀ i, (row (A i)).rank ≤ 2^(R i) ∧
      (col (A i)).rank ≤ 2^(T i) ∧
      ((R i + T i : ℕ) : ℝ) ≤ 4*ρ*lam + c * Real.logb 2 (2*lam)

theorem seed_algebraic {b J} (hb : 2 ≤ b) {A : Fin J → Tensor b} (H : Represents A)
    {Z ρ : ℝ} (hZ : 1 ≤ Z) (cost_le : cost A ≤ Z) (rate : Real.logb b Z ≤ 2*ρ) :
    ∃ c, AlgebraicPieces ρ c := by
  classical
  let c := max J ⌈2*Real.logb 2 Z+2⌉₊
  refine ⟨c, ?_⟩
  intro lam hl
  let n := Nat.clog b (2^lam)
  obtain ⟨C,card,eqn,bounds⟩ := padded_family hb H lam
  let e := (Fintype.equivFin (Profile n J)).symm
  let r := fun i => columns (e i) (fun j => (row (A j)).rank)
  let t := fun i => columns (e i) (fun j => (col (A j)).rank)
  let R := fun i => if 0 < r i ∧ 0 < t i then Nat.clog 2 (r i) else 0
  let T := fun i => if 0 < r i ∧ 0 < t i then Nat.clog 2 (t i) else 0
  refine ⟨_,fun i => C (e i), R, T, ?_, ?_, ?_⟩
  · intro x y u v
    rw [e.sum_comp (fun t => C t x y u v)]
    exact eqn x y u v
  · rw [card]
    have hn : n ≤ lam := Nat.clog_le_of_le_pow (Nat.pow_le_pow_left hb _)
    calc
      _ ≤ (2*lam)^J := Nat.pow_le_pow_left (by omega) _
      _ ≤ _ := Nat.pow_le_pow_right (by omega) (le_max_left ..)
  · intro i
    have l1 : 1 ≤ Real.logb 2 (2*(lam:ℝ)) := by
      have hh := Real.logb_le_logb_of_le (by norm_num : (1:ℝ)<2) (by norm_num : (0:ℝ)<2)
        (show (2:ℝ) ≤ 2*lam by exact_mod_cast (by omega : 2 ≤ 2*lam))
      simpa using hh
    have rho_nn : 0 ≤ ρ := by linarith [Real.logb_nonneg (by exact_mod_cast hb : 1 < (b:ℝ)) hZ]
    obtain ⟨br,bt,bw⟩ := bounds (e i)
    by_cases good : 0 < r i ∧ 0 < t i
    · simp only [R,T,if_pos good]
      refine ⟨br.trans (Nat.le_pow_clog (by decide) _), bt.trans (Nat.le_pow_clog (by decide) _), ?_⟩
      have hh := bit_estimate (lam := lam) good.1 good.2 hb hZ <|
        bw.trans (pow_le_pow_left₀ (show 0 ≤ cost A from sum_nonneg fun _ _ => Real.sqrt_nonneg _) cost_le _)
      have hc : 2*Real.logb 2 Z+2 ≤ c := (Nat.le_ceil _).trans (by exact_mod_cast le_max_right J ⌈2*Real.logb 2 Z+2⌉₊)
      exact hh.trans (add_le_add (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _))
        (hc.trans (le_mul_of_one_le_right (Nat.cast_nonneg _) l1)))
    · have zero (x y u v) : C (e i) x y u v = 0 := by
        by_contra h
        exact good ⟨(@rank_pos_of_entry _ (row (C (e i))) (x,y) (u,v) h).trans_le br,
          (@rank_pos_of_entry _ (col (C (e i))) (x,u) (y,v) h).trans_le bt⟩
      have zr : row (C (e i)) = 0 := by ext x y; apply zero
      have zc : col (C (e i)) = 0 := by ext x y; apply zero
      simp only [R,T,if_neg good,zr,zc,rank_zero,Nat.add_zero,Nat.cast_zero, pow_zero,
        Nat.zero_le, true_and]
      positivity

theorem strict_seed_algebraic {b J} (hb : 2 ≤ b) {A : Fin J → Tensor b} (H : Represents A)
    (strict : cost A < (b:ℝ)^Real.sqrt 2) :
    ∃ ρ c, 1/2 ≤ ρ ∧ ρ < 1/Real.sqrt 2 ∧ AlgebraicPieces ρ c := by
  let Z := max 1 (cost A)
  have hb' : 1 < (b:ℝ) := by exact_mod_cast hb
  have hz : 1 ≤ Z := le_max_left ..
  have hs : 0 < Real.sqrt 2 := by positivity
  have hlt : Z < (b:ℝ)^Real.sqrt 2 := max_lt (Real.one_lt_rpow hb' hs) strict
  have hl := (Real.logb_lt_iff_lt_rpow hb' (zero_lt_one.trans_le hz)).mpr hlt
  let ρ := max (1/2) (Real.logb b Z / 2)
  obtain ⟨c,h⟩ := seed_algebraic hb H hz (le_max_right ..) (ρ := ρ) (by
    linarith [show Real.logb b Z / 2 ≤ ρ from le_max_right ..])
  refine ⟨ρ,c,le_max_left ..,max_lt ?_ ?_,h⟩
  · apply (lt_div_iff₀ hs).mpr
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ)≤2)]
  · apply (lt_div_iff₀ hs).mpr
    nlinarith [mul_lt_mul_of_pos_right hl hs, Real.sq_sqrt (by norm_num : (0:ℝ)≤2)]

end SwapBound
