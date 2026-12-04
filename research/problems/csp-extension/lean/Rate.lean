import Counted
import GeneralPieces.Num.PartAUse
import GeneralPieces.Num.Asymptotic
import ClauseBound.TopN.Cert
import ClauseBound.TopN.Arith
import ClauseBound.ParityChecks.Binom

namespace WeightedCSP.Rate

open Finset Groundwork Groundwork.Prog Eight.SecNetworks Counted ExplicitCost Printed QueryMachines
open GeneralPieces.PartAUse GeneralPieces.PartA Levels.Gen

/-- Three bounds isolate the meaning of the polynomial bit-size hypothesis:
lengths passed to the clique, outer workspace base and one oracle call. -/
def Extras (K g P B U τ Z p : ℕ) : Prop :=
  K*(width K g P U + bits K g P B) ≤ Z^p ∧
  g*(P+B) + size ((1:ℕ),2*K) ≤ Z^p ∧ τ ≤ Z^p

theorem width_volume {K g P U : ℕ} (hk : 1 ≤ K) (hu : U ≤ g*P) :
    (K:ℝ)^2 * width K g P U ≤ (K:ℝ)^2 + 2*(g:ℝ)*P := by
  have hk' : (1:ℝ) ≤ K := by exact_mod_cast hk
  have hk₀ : (0:ℝ) < K := by linarith
  have h : (2 : ℝ) * (↑(1:ℕ)/(↑(2*K : ℕ):ℝ)) = 1/(K:ℝ) := by push_cast; field_simp
  have hu' : (U:ℝ) ≤ (g:ℝ)*P := by exact_mod_cast hu
  have inv : 1/(K:ℝ) ≤ 1 := (div_le_one hk₀).mpr hk'
  unfold width AppRunningTime.Lof
  rw [h]
  have x : 0 ≤ ((U:ℝ) + 1/(K:ℝ)*g*P)/(K:ℝ)^2 := by positivity
  have hceil := (Nat.ceil_lt_add_one x).le
  have h0 := mul_le_mul_of_nonneg_left hceil (sq_nonneg (K:ℝ))
  have eq : (K:ℝ)^2 * (((U:ℝ) + 1/(K:ℝ)*g*P)/(K:ℝ)^2+1) =
      U + 1/(K:ℝ)*g*P + (K:ℝ)^2 := by field_simp
  rw [eq] at h0
  have h1 := mul_le_mul_of_nonneg_right inv (by positivity : 0 ≤ (g:ℝ)*P)
  linarith

/-- Bounding the clique factor without a leading-constant assumption about
the standard-time simulation. All powers in the inputs are natural powers. -/
theorem floor_le_pow {e X : ℝ} {K C g P B U Z b p : ℕ}
    (he : e * ((K:ℝ)^2 * width K g P U) ≤ X)
    (harg : K*(width K g P U + bits K g P B) ≤ Z^p)
    (hZ : Z ≤ 2^b) :
    (budget e K C g P B U : ℝ) ≤ (2:ℝ)^(X + (b*p*(C*K^2) : ℕ)) := by
  have h0 : 0 ≤ CliqueLevels.bound e K C (width K g P U) (bits K g P B) := by
    unfold CliqueLevels.bound; positivity
  apply (Nat.floor_le h0).trans
  unfold CliqueLevels.bound
  rw [Real.rpow_add (by norm_num : (0:ℝ)<2)]
  apply mul_le_mul _ _ (by positivity) (by positivity)
  · exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  · have h := Nat.pow_le_pow_left (harg.trans (Nat.pow_le_pow_left hZ p)) (C*K^2)
    rw [← pow_mul, ← pow_mul, ← Nat.mul_assoc] at h
    rw [Real.rpow_natCast]
    exact_mod_cast h

/-- A scale common to all non-leading factors. -/
def scale (v n : ℕ) := 2^(Nat.clog 2 v + Nat.clog 2 n)
theorem vn_le_scale (v n : ℕ) : v*n ≤ scale v n := by
  unfold scale
  rw [pow_add]
  exact Nat.mul_le_mul (Nat.le_pow_clog (by decide) v) (Nat.le_pow_clog (by decide) n)

theorem basic_extras {v n d w K τ p : ℕ} (N : Net (3*K^8))
    (hn : 2 ≤ n) (hd : d+1 ≤ v) (hk : 2 ≤ K) (hk₁₇ : K^17 ≤ v)
    (hw : w ≤ (v*n)^p) (hτ : τ ≤ (v*n)^p)
    (hN : N.Is (stateWidth v n d (3*K^8)) (valueWidth v w (3*K^8))) :
    Extras K (3*K^8) (stateWidth v n d (3*K^8)) (valueWidth v w (3*K^8))
      N.U τ (scale v n) (p+16) := by
  let g := 3*K^8
  let P := stateWidth v n d g
  let B := valueWidth v w g
  let U := N.U
  let Z := scale v n
  have hv : 1 ≤ v := by omega
  have hZ : v*n ≤ Z := vn_le_scale _ _
  have hvZ : v ≤ Z := (Nat.le_mul_of_pos_right v (by omega)).trans hZ
  have hnZ : n ≤ Z := (Nat.le_mul_of_pos_left n hv).trans hZ
  have hZ₂ : 2 ≤ Z := hn.trans hnZ
  have hZ₁ : 1 ≤ Z := by omega
  have gv : g ≤ v := by
    have h4 := Nat.pow_le_pow_left hk 2
    have : 3 ≤ K^9 := (show 3 ≤ K^2 by omega).trans (Nat.pow_le_pow_right (by omega) (by decide))
    calc 3*K^8 ≤ K^9*K^8 := Nat.mul_le_mul_right _ this
         _ = K^17 := by rw [← pow_add]
         _ ≤ v := hk₁₇
  have gZ := gv.trans hvZ
  have kZ : K ≤ Z := ((Nat.le_self_pow (by decide : 17 ≠ 0) K).trans hk₁₇).trans hvZ
  have sZ : Nat.clog 2 n ≤ Z := Nat.clog_le_of_le_pow (hnZ.trans (Nat.lt_two_pow_self (n:=Z)).le)
  have mZ : slots v g ≤ Z := by
    have h := Nat.div_le_self v g
    have := Nat.mul_le_mul_left v hn
    unfold slots
    omega
  have PZ : P ≤ Z^3 := by
    exact (Nat.mul_le_mul (Nat.mul_le_mul (hd.trans hvZ) sZ) mZ).trans_eq (by ring)
  have mpow : slots v g + slots v g * slots v g ≤ Z^3 := by
    have m2 := Nat.mul_le_mul mZ mZ
    have z2 : Z ≤ Z*Z := Nat.le_mul_of_pos_right _ hZ₁
    have := Nat.mul_le_mul_left (Z*Z) hZ₂
    nlinarith
  have BZ : B ≤ Z^(p+4) := by
    have m1 := Nat.mul_le_mul (hw.trans (Nat.pow_le_pow_left hZ p)) mpow
    have h1 : 1 ≤ Z^(p+3) := Nat.one_le_pow _ _ hZ₁
    have h2 := Nat.mul_le_mul_left (Z^(p+3)) hZ₂
    change _+1 ≤ _
    rw [← pow_add] at m1
    rw [show p+4 = (p+3)+1 by omega, pow_succ]
    omega
  have UP : U ≤ g*P := by
    simpa [U, Net.U] using (sum_le_sum fun a (_ : a ∈ (Finset.univ : Finset (Fin g))) => hN.i a)
  have gpZ : g*P ≤ Z^4 := (Nat.mul_le_mul gZ PZ).trans_eq (by ring)
  have LZ : width K g P U ≤ Z^6 := by
    have hv' := width_volume (by omega : 1 ≤ K) UP
    have kk : (1:ℝ) ≤ (K:ℝ)^2 := one_le_pow₀ (by exact_mod_cast (by omega : 1≤K))
    have a := mul_le_mul_of_nonneg_right kk (Nat.cast_nonneg (width K g P U))
    have k2 : (K:ℝ)^2 ≤ (Z:ℝ)^4 := by exact_mod_cast (Nat.pow_le_pow_left kZ 2).trans
                                                    (Nat.pow_le_pow_right hZ₁ (by decide : 2≤4))
    have gp : (g:ℝ)*P ≤ (Z:ℝ)^4 := by exact_mod_cast gpZ
    have h4 : (3:ℝ) ≤ (Z:ℝ)^2 := by
      have := Nat.pow_le_pow_left hZ₂ 2
      exact_mod_cast (show 3 ≤ Z^2 by omega)
    have := mul_le_mul_of_nonneg_left h4 (by positivity : 0 ≤ (Z:ℝ)^4)
    exact_mod_cast (show (width K g P U:ℝ) ≤ (Z:ℝ)^6 by nlinarith only [hv',a,k2,gp,this])
  have BPZ : bits K g P B ≤ Z^(p+8) := by
    have hnum : 2*g*P+K-1 ≤ Z^6 := by
      have k4 : K ≤ Z^4 := kZ.trans (Nat.le_self_pow (by decide) _)
      have z3 : 3 ≤ Z^2 := (show 3≤2^2 by decide).trans (Nat.pow_le_pow_left hZ₂ 2)
      have := Nat.mul_le_mul_left (Z^4) z3
      nlinarith only [gpZ,k4,this,Nat.sub_le (2*g*P+K) 1]
    have hterm : g^2*B ≤ Z^(p+6) :=
      (Nat.mul_le_mul (Nat.pow_le_pow_left gZ 2) BZ).trans_eq (by rw [← pow_add]; congr 1; omega)
    have hdiv := (Nat.div_le_self (2*g*P+K-1) K).trans hnum
    have widen := Nat.pow_le_pow_right hZ₁ (show 6≤p+6 by omega)
    have z2 := Nat.mul_le_mul_left (Z^(p+6)) ((show 2≤2^2 by decide).trans (Nat.pow_le_pow_left hZ₂ 2))
    change _+_ ≤ _
    rw [show p+8=(p+6)+2 by omega, pow_add]
    omega
  have addPow {a b q : ℕ} (ha : a ≤ Z^q) (hb : b ≤ Z^q) : a+b ≤ Z^(q+1) := by
    rw [pow_succ]
    have := Nat.mul_le_mul_left (Z^q) hZ₂
    omega
  refine ⟨?_,?_,(hτ.trans (Nat.pow_le_pow_left hZ p)).trans (Nat.pow_le_pow_right hZ₁ (by omega))⟩
  · have hsum := addPow (LZ.trans (Nat.pow_le_pow_right hZ₁ (show 6 ≤ p+8 by omega))) BPZ
    exact (Nat.mul_le_mul kZ hsum).trans ((show Z*Z^(p+8+1) = Z^(p+10) by ring).le.trans
      (Nat.pow_le_pow_right hZ₁ (by omega)))
  · have eq0 : size ((1:ℕ),2*K) ≤ 2*K+3 := by
      simp only [Groundwork.size_prod, Groundwork.size_nat]
      have := Nat.size_le.2 (Nat.lt_two_pow_self (n := 2*K))
      norm_num
      omega
    have q3 : 2*K+3 ≤ Z^4 := by
      have hz2 := Nat.pow_le_pow_left hZ₂ 2
      nlinarith [sq_nonneg (Z:ℤ)]
    have hsum := addPow (PZ.trans (Nat.pow_le_pow_right hZ₁ (show 3 ≤ p+4 by omega))) BZ
    have hprod := Nat.mul_le_mul gZ hsum
    rw [show Z*Z^(p+4+1)=Z^(p+6) by ring] at hprod
    exact (addPow hprod ((eq0.trans q3).trans (Nat.pow_le_pow_right hZ₁ (by omega)))).trans
      (Nat.pow_le_pow_right hZ₁ (by omega))

end WeightedCSP.Rate
