import GraphHomStatement
import Wrap.CodingExists
import Wrap.Sim

noncomputable section
namespace GraphHomCount
open Groundwork Turing WeightedCSP
def rate (v : ℕ) : ℝ := (max 2 v:ℕ)/Real.sqrt (Real.logb 2 (2*((max 2 v:ℕ):ℝ)))

private theorem square_le (s : ℕ) : s*s≤2*2^s := by
  induction s with
  | zero => decide
  | succ s ih =>
    rcases s with _|s
    · decide
    rcases s with _|s
    · decide
    rcases s with _|s
    · decide
    rw [pow_succ]; nlinarith

/-- One fixed power of the size parameter (v+2)n costs O(rate v)
in the base-n exponent, including the empty pattern. -/
theorem absorb {n v : ℕ} (hn : 2≤n) :
    (((v+2)*n:ℕ):ℝ) ≤ (n:ℝ)^(16*rate v) := by
  let V:=max 2 v
  let s:=Nat.clog 2 (2*V)
  have hv : 2≤V := le_max_left ..
  have vv : v≤V := le_max_right ..
  have hs : 0<s := Nat.clog_pos (by decide) (by omega)
  have powS : 2^s ≤ 4*V := by
    have prev := Nat.pow_pred_clog_lt_self (by decide : 1<2) (by omega : 1<2*V)
    change 2^s.pred < 2*V at prev
    rw [←Nat.succ_pred_eq_of_pos hs,pow_succ]
    omega
  have sq := square_le s
  have sp : (1:ℝ) ≤ s := by exact_mod_cast hs
  have upper : ((s:ℝ)+1)*(s:ℝ) ≤ 16*V := by
    have a : s*s≤8*V := by omega
    have b : s≤s*s := Nat.le_mul_of_pos_right _ hs
    exact_mod_cast (show (s+1)*s≤16*V by nlinarith)
  have lg : Real.logb 2 (2*(V:ℝ)) ≤ s := by
    apply (Real.logb_le_iff_le_rpow (by norm_num) (by exact_mod_cast (show 0<2*V by omega))).mpr
    rw [Real.rpow_natCast]; exact_mod_cast Nat.le_pow_clog (by decide : 1<2) (2*V)
  have lgpos : 0<Real.logb 2 (2*(V:ℝ)) := Real.logb_pos (by norm_num) (by exact_mod_cast (show 1<2*V by omega))
  have root : Real.sqrt (Real.logb 2 (2*(V:ℝ))) ≤ s := by
    apply (Real.sqrt_le_iff).2; exact ⟨by positivity,lg.trans (by nlinarith)⟩
  have exp : (s+1:ℕ)≤16*rate v := by
    change ((s+1:ℕ):ℝ) ≤ 16*((V:ℝ)/_)
    rw [←mul_div_assoc,le_div_iff₀ (Real.sqrt_pos.2 lgpos)]
    push_cast; exact (mul_le_mul_of_nonneg_left root (by positivity)).trans upper
  have small := Nat.le_pow_clog (by decide : 1<2) (2*V)
  have h : (v+2)*n ≤ n^(s+1) := by
    rw [pow_succ]; apply Nat.mul_le_mul_right
    exact (show v+2≤2*V by omega).trans (small.trans (Nat.pow_le_pow_left hn s))
  calc (((v+2)*n:ℕ):ℝ) ≤ (n:ℝ)^((s+1:ℕ):ℝ) := by rw [Real.rpow_natCast]; exact_mod_cast h
       _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1≤n by omega)) exp

theorem absorb_polynomial {v n : ℕ} (hn : 2≤n) (p : ℕ) :
    ((((v+2)*n)^p:ℕ):ℝ) ≤ (n:ℝ)^((16*p:ℕ)*rate v) := by
  calc _ ≤ ((n:ℝ)^(16*rate v))^p := by
         rw [Nat.cast_pow]; exact pow_le_pow_left₀ (by positivity) (absorb (v:=v) hn) p
       _ = _ := by
         rw [←Real.rpow_natCast ((n:ℝ)^(16*rate v)) p,←Real.rpow_mul (by positivity : (0:ℝ)≤n)]
         congr 1; push_cast; ring
end GraphHomCount
