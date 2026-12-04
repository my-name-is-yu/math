import Phi.IntegerFamily

namespace SwapBound
open Matrix Finset
set_option backward.isDefEq.respectTransparency false

structure Layer (q : ℕ) where
  m : ℕ
  d : ℕ
  width : Bool → Fin m → ℕ
  factor : (tr : Bool) → Bool → (i : Fin m) → Pair q → Fin (2^(width tr i)) → ℤ
  value : Fin m → Fin q → Fin q → Fin q → Fin q → ℤ

def Layer.Valid {lam} (P : Layer (2^lam)) (ρ : ℝ) (c : ℕ) : Prop :=
  0 < P.d ∧ P.m ≤ (2*lam)^c ∧ P.d < 2^(2*lam)^c ∧
  (∀ x y u v, ∑ i, P.value i x y u v = (P.d : ℤ) * (if x=v ∧ y=u then 1 else 0)) ∧
  (∀ tr i (x y : Pair (2^lam)), (if tr then P.value i x.1 y.1 x.2 y.2 else P.value i x.1 x.2 y.1 y.2) =
     ∑ k, P.factor tr false i x k * P.factor tr true i y k) ∧
  (∀ i, ((P.width false i + P.width true i : ℕ) : ℝ) ≤ 4*ρ*lam + c * Real.logb 2 (2*lam)) ∧
  (∀ i x y u v, (P.value i x y u v).natAbs < 2^(2*lam)^c) ∧
  (∀ tr side i x k, (P.factor tr side i x k).natAbs < 2^(2*lam)^c)

theorem layer_big {lam t c : ℕ} (hl : 1 ≤ lam) (hc : t+1 ≤ c) : t*lam < (2*lam)^c := by
  have h := Nat.lt_two_pow_self (n := t)
  have g : 2^t ≤ (2*lam)^t := Nat.pow_le_pow_left (by omega) _
  calc
    t*lam < (2*lam)^t * lam := Nat.mul_lt_mul_of_pos_right (h.trans_le g) hl
    _ ≤ (2*lam)^(t+1) := by rw [pow_succ]; gcongr; omega
    _ ≤ _ := Nat.pow_le_pow_right (by omega) hc

theorem layer_exp_le {k n lam : ℕ} (hn : n ≤ lam) : k^n ≤ 2^(k*lam) := by
  calc k^n ≤ (2^k)^n := Nat.pow_le_pow_left Nat.lt_two_pow_self.le _
       _ ≤ (2^k)^lam := Nat.pow_le_pow_right (by positivity) hn
       _ = _ := (pow_mul ..).symm

theorem integer_layers {b J} (hb : 2 ≤ b) {A : Fin J → Tensor b} (H : Represents A)
    {Z ρ : ℝ} (hz : 1 ≤ Z) (cost_le : cost A ≤ Z) (rate : Real.logb b Z ≤ 2*ρ) (hlt : ρ ≤ 1) :
    ∃ c : ℕ, 1 ≤ c ∧ ∀ lam : ℕ, 1 ≤ lam → ∃ P : Layer (2^lam), P.Valid ρ c := by
  classical
  obtain ⟨D,K,hD,seed⟩ := integral_seed_factors A
  let u := ⌈2*Real.logb 2 Z + 2⌉₊
  let c := J + u + D + 2*K + 6
  have hu : 2*Real.logb 2 Z + 2 ≤ (u:ℝ) := Nat.le_ceil _
  refine ⟨c, by dsimp [c]; omega, ?_⟩
  intro lam hl
  let n := Nat.clog b (2^lam)
  have hn : n ≤ lam := Nat.clog_le_of_le_pow (Nat.pow_le_pow_left hb _)
  let e := Fin.castLEEmb (Nat.le_pow_clog hb (2^lam))
  let t := (finFunctionFinEquiv (m := n+1) (n := J)).symm
  let k := fun (i : Fin ((n+1)^J)) tr => columns (t i) (fun j => (cut tr (A j)).rank)
  let width := fun tr i => cap (k i tr) (k i (!tr))
  let C := fun i => pull e (typed A (t i))
  have fac (tr : Bool) (i) : IntegralFactors (cut tr (C i)) (D^n) (Fin (2^(width tr i))) (K^n) := by
    have hh := integral_pull (Prod.map e e) (typed_binary_factors hD seed (t i) tr)
    cases tr <;> exact hh
  choose f small eqn using fac
  let V := fun i x y u v => ∑ j, f false i false (x,y) j * f false i true (u,v) j
  have scaled (i x y u v) : (V i x y u v : ℚ) = (D^n : ℕ) * C i x y u v := by
    simpa [V,cut,row] using (eqn false i (x,y) (u,v)).symm
  have caps (i) : ((width false i + width true i : ℕ) : ℝ) ≤ 4*ρ*lam + (u:ℝ) := by
    apply (caps_estimate (r := k i false) (t := k i true) hb hz rate ?_).trans (add_le_add le_rfl hu)
    exact (type_weight_bound A (t i)).trans (pow_le_pow_left₀
      (show 0 ≤ cost A from sum_nonneg fun _ _ => Real.sqrt_nonneg _) cost_le _)
  refine ⟨⟨_,D^n,width,fun tr side i => f tr i side,V⟩, pow_pos hD _, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · calc
      (n+1)^J ≤ (2*lam)^J := Nat.pow_le_pow_left (by omega) _
      _ ≤ _ := Nat.pow_le_pow_right (by omega) (by dsimp [c]; omega)
  · exact (layer_exp_le hn).trans_lt (Nat.pow_lt_pow_right (by decide) (layer_big hl (by dsimp [c]; omega)))
  · intro x y u' v
    apply Rat.intCast_injective
    push_cast
    simp only [scaled, ← mul_sum]
    have S := t.sum_comp (fun z => typed A z (e x) (e y) (e u') (e v))
    simp only [C,pull,S,typed_sum H,swap,e.injective.eq_iff]
    split_ifs <;> simp
  · intro tr i x y
    apply Rat.intCast_injective
    cases tr <;> simp only [Bool.false_eq_true,↓reduceIte,Int.cast_sum,Int.cast_mul,scaled] <;>
      first | exact eqn false i x y | exact eqn true i x y
  · intro i
    have hl1 : 1 ≤ Real.logb 2 (2*(lam:ℝ)) := by
      simpa using Real.logb_le_logb_of_le (by norm_num : (1:ℝ)<2) (by norm_num : (0:ℝ)<2)
        (show (2:ℝ) ≤ 2*lam by exact_mod_cast (by omega : 2 ≤ 2*lam))
    exact (caps i).trans (add_le_add le_rfl ((show (u:ℝ) ≤ c by exact_mod_cast (by dsimp [c]; omega : u ≤ c)).trans
      (le_mul_of_one_le_right (Nat.cast_nonneg _) hl1)))
  · intro i x y u' v
    have hr : width false i ≤ (4+u)*lam := by
      have w := caps i
      have hρ := mul_le_mul_of_nonneg_right hlt (Nat.cast_nonneg lam)
      have hmul : (u:ℝ) ≤ u * (lam:ℝ) := le_mul_of_one_le_right (Nat.cast_nonneg _) (by exact_mod_cast hl)
      exact_mod_cast (show (width false i : ℝ) ≤ (4+(u:ℝ))*lam by push_cast at w; nlinarith [show 0 ≤ (width true i : ℝ) from Nat.cast_nonneg _])
    have HH : (V i x y u' v).natAbs ≤ 2^(width false i) * (K^n*K^n) := by
      change (∑ j, _ * _ : ℤ).natAbs ≤ _
      have boundAbs : |V i x y u' v| ≤ ((2^(width false i) * (K^n*K^n) : ℕ):ℤ) := calc
        _ ≤ ∑ j, |f false i false (x,y) j * f false i true (u',v) j| := abs_sum_le_sum_abs _ _
        _ ≤ ∑ _j : Fin (2^(width false i)), ((K^n*K^n:ℕ):ℤ) := sum_le_sum fun j _ => by
          rw [abs_mul,Int.abs_eq_natAbs,Int.abs_eq_natAbs]
          exact_mod_cast Nat.mul_le_mul (small ..) (small ..)
        _ = _ := by simp
      rw [Int.abs_eq_natAbs] at boundAbs
      exact_mod_cast boundAbs
    apply HH.trans_lt
    calc
      _ ≤ 2^((4+u)*lam) * (2^(K*lam) * 2^(K*lam)) := Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) hr) (Nat.mul_le_mul (layer_exp_le hn) (layer_exp_le hn))
      _ = 2^((4+u+2*K)*lam) := by rw [← pow_add,← pow_add]; congr 1; ring
      _ < _ := Nat.pow_lt_pow_right (by decide) (layer_big hl (by dsimp [c]; omega))
  · intro tr side i x j
    exact (small tr i side x j).trans_lt ((layer_exp_le hn).trans_lt (Nat.pow_lt_pow_right (by decide)
      (layer_big (c := c) hl (by dsimp [c]; omega))))


theorem strict_integer_layers {b J} (hb : 2 ≤ b) {A : Fin J → Tensor b} (H : Represents A)
    (strict : cost A < (b:ℝ)^Real.sqrt 2) :
    ∃ (ρ : ℝ) (c : ℕ), 1/2 ≤ ρ ∧ ρ < 1/Real.sqrt 2 ∧ 1 ≤ c ∧
      ∀ lam : ℕ, 1 ≤ lam → ∃ P : Layer (2^lam), P.Valid ρ c := by
  let Z := max 1 (cost A)
  let ρ := max (1/2) (Real.logb b Z/2)
  have hz : 1 ≤ Z := le_max_left ..
  have low : Real.logb b Z / 2 ≤ ρ := le_max_right ..
  have hb' : 1 < (b:ℝ) := by exact_mod_cast hb
  have hs : 0 < Real.sqrt 2 := by positivity
  have hl := (Real.logb_lt_iff_lt_rpow hb' (zero_lt_one.trans_le hz)).mpr
    (show Z < (b:ℝ)^Real.sqrt 2 from max_lt (Real.one_lt_rpow hb' hs) strict)
  have lt : ρ < 1 / Real.sqrt 2 := by
    refine max_lt ((lt_div_iff₀ hs).mpr ?_) ((lt_div_iff₀ hs).mpr ?_)
    · nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ)≤2)]
    · nlinarith [mul_lt_mul_of_pos_right hl hs, Real.sq_sqrt (by norm_num : (0:ℝ)≤2)]
  have lt1 : 1/Real.sqrt 2 ≤ 1 := by apply (div_le_iff₀ hs).mpr; nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ)≤2)]
  obtain ⟨c,hc,h⟩ := integer_layers hb H hz (le_max_right ..) (by linarith : Real.logb b Z ≤ 2*ρ) (lt.le.trans lt1)
  exact ⟨ρ,c,le_max_left ..,lt,hc,h⟩

end SwapBound
