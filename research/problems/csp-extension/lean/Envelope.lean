import Rate

namespace WeightedCSP.Rate

open Groundwork Groundwork.Prog Eight.SecNetworks Counted ExplicitCost Printed QueryMachines
open GeneralPieces.PartAUse GeneralPieces.PartA Levels.Gen

/-- The small slack in K^17 ≤ v makes even the coarse K^g ≤ 2^(gK)
sufficient. Z is never materialized by the algorithm. -/
theorem envelope {K v n d p C₀ C₁ P B τ U : ℕ} {e : ℝ}
    (hk : 2 ≤ K) (hlo : K^17 ≤ v) (hhi : v ≤ K^171) (hn : 2 ≤ n)
    (he : 1 ≤ e*(K:ℝ)) (hU : U ≤ (3*K^8)*P)
    (hP : (3*K^8)*P ≤ 4*v*((d+1)*Nat.clog 2 n))
    (ex : Extras K (3*K^8) P B U τ (scale v n) p) :
    let g := 3*K^8
    let H := budget e K C₀ g P B U
    let Y := (10+172*(p+1)*(C₀+1):ℕ) * (e * v * ((d+1:ℕ):ℝ) * Nat.clog 2 n)
    ((K:ℝ)^g + (H:ℝ)*(2:ℝ)^(2*(g:ℝ)*P/K)*τ) * ((g:ℝ)*(P+B))^C₁ ≤
      (2:ℝ)^(Y*(C₁+5)) ∧
    ((H+ (g*(P+B)+size ((1:ℕ),2*K))^C₁ : ℕ):ℝ) ≤ (2:ℝ)^(Y*(C₁+5)) ∧
    ((scale v n ^ p : ℕ):ℝ) ≤ (2:ℝ)^(Y*(C₁+5)) ∧ 2 ≤ (2:ℝ)^(Y*(C₁+5)) := by
  intro g H Y
  let s := Nat.clog 2 n
  let b := Nat.clog 2 v + s
  let R := e*v*((d+1:ℕ):ℝ)*s
  let c := 10+172*(p+1)*(C₀+1)
  have s1 : 1 ≤ s := by
    by_contra! h
    have hh := (Nat.clog_le_iff_le_pow (by decide : 1<2)).mp (show s≤0 by omega)
    simp at hh; omega
  have k1 : 1≤K := by omega
  have k0 : (0:ℝ)<K := by exact_mod_cast (by omega : 0<K)
  have e0 : 0≤e := by by_contra! neg; linarith [mul_neg_of_neg_of_pos neg k0]
  have kp {i : ℕ} (hi : i≤17) : K^i≤v := (Nat.pow_le_pow_right k1 hi).trans hlo
  have kfree {i : ℕ} (hi : i+1≤17) : ((K:ℝ)^i) ≤ e*v := by
    have h := mul_le_mul_of_nonneg_left he (pow_nonneg k0.le i)
    have h' := mul_le_mul_of_nonneg_left (show (K:ℝ)^(i+1) ≤ v by exact_mod_cast kp hi) e0
    rw [pow_succ] at h'
    nlinarith only [h,h']
  have sr : (1:ℝ) ≤ s := by exact_mod_cast s1
  have dr : (1:ℝ) ≤ ((d+1:ℕ):ℝ) := by norm_cast; omega
  have ev : 0 ≤ e*v := mul_nonneg e0 (by positivity)
  have evd := le_mul_of_one_le_right ev dr
  have evds := le_mul_of_one_le_right (mul_nonneg ev (by positivity : 0≤((d+1:ℕ):ℝ))) sr
  have er : e*v ≤ R := evd.trans evds
  have r1 : 1 ≤ R := (show (1:ℝ) ≤ e*v by simpa using kfree (by decide : 0+1≤17)).trans er
  have c1 : 1≤c := by dsimp [c]; omega
  have yrepr : Y = (c:ℝ)*R := rfl
  have ry : R≤Y := by rw [yrepr]; exact le_mul_of_one_le_left (by linarith) (by exact_mod_cast c1)
  let Q := (2:ℝ)^Y
  have q2 : 2≤Q := by
    exact (by simpa using (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤2) (r1.trans ry)))
  have q1 : 1≤Q := by linarith
  have kb : Nat.clog 2 v ≤ 171*K := Nat.clog_le_of_le_pow (hhi.trans (by
    have h := Nat.pow_le_pow_left (Nat.lt_two_pow_self (n:=K)).le 171
    rwa [← pow_mul, Nat.mul_comm K 171] at h))
  have bmass : K^2*b ≤ 172*K^3*s := by
    dsimp [b]
    have h := Nat.mul_le_mul_left (K^2) kb
    have k23 := Nat.pow_le_pow_right k1 (by decide : 2≤3)
    have h1 := Nat.mul_le_mul_right s k23
    have h2 := Nat.le_mul_of_pos_right (K^3) s1
    nlinarith only [h,h1,h2]
  have ecs : e*v*s ≤ R := mul_le_mul_of_nonneg_right evd (by positivity)
  have kbR : (K:ℝ)^2*(b:ℝ) ≤ 172*R := by
    have h : (K:ℝ)^2*b ≤ 172*(K:ℝ)^3*s := by exact_mod_cast bmass
    have h' := mul_le_mul_of_nonneg_right (kfree (by decide : 3+1≤17)) (by positivity : (0:ℝ)≤s)
    linarith
  have ksq : (1:ℝ)≤(K:ℝ)^2 := one_le_pow₀ (by exact_mod_cast k1)
  have bR : (b:ℝ) ≤ 172*R := (le_mul_of_one_le_left (by positivity) ksq).trans kbR
  obtain ⟨ha,hz,ht⟩ := ex
  have fit {z : ℕ} (h : z ≤ (scale v n)^p) : (z:ℝ) ≤ Q := by
    have h1 : z ≤ 2^(b*p) := by simpa only [scale, pow_mul, b, s] using h
    have hb := mul_le_mul_of_nonneg_right bR (Nat.cast_nonneg p)
    have half : 172*(p:ℝ) ≤ c := by dsimp [c]; push_cast; nlinarith [show 0 ≤ (p:ℝ)*C₀ by positivity]
    have hbp : ((b*p:ℕ):ℝ) ≤ Y := by rw [yrepr]; push_cast; nlinarith only [hb,mul_le_mul_of_nonneg_right half (show 0≤R by linarith)]
    calc (z:ℝ) ≤ (2:ℝ)^(b*p) := by exact_mod_cast h1
         _ ≤ Q := by rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hbp
  have gpr : (g:ℝ)*P ≤ 4*(v:ℝ)*((d+1:ℕ):ℝ)*s := by exact_mod_cast (show g*P ≤ 4*v*(d+1)*s by simpa only [g,s,Nat.mul_assoc] using hP)
  have X : e*((K:ℝ)^2*width K g P U) ≤ 9*R := by
    have h1 := mul_le_mul_of_nonneg_left (width_volume k1 hU) e0
    have h2 := mul_le_mul_of_nonneg_left gpr e0
    have eK2 := mul_le_mul_of_nonneg_left (show (K:ℝ)^2 ≤ v by exact_mod_cast kp (by decide : 2≤17)) e0
    dsimp [R] at er ⊢; nlinarith only [h1,h2,eK2,er]
  have hH : (H:ℝ) ≤ Q := by
    apply (floor_le_pow X ha (show scale v n ≤ 2^b from le_rfl)).trans
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    rw [yrepr]
    have h1 := mul_le_mul_of_nonneg_right kbR (by positivity : 0≤(p:ℝ)*C₀)
    have hc : (9:ℝ)+172*(p:ℝ)*C₀ ≤ c := by dsimp [c]; push_cast; nlinarith [show 0 ≤ (C₀:ℝ) by positivity, show 0 ≤ (p:ℝ) by positivity]
    push_cast
    nlinarith only [h1,mul_le_mul_of_nonneg_right hc (show 0≤R by linarith)]
  have hgK : (K:ℝ)^g ≤ Q := by
    have h : K^g ≤ 2^(K*g) := by simpa only [pow_mul] using Nat.pow_le_pow_left (Nat.lt_two_pow_self (n:=K)).le g
    have h3 := (kfree (by decide : 9+1≤17)).trans er
    have hc : (3:ℝ) ≤ c := by dsimp [c]; exact_mod_cast (show 3≤10+172*(p+1)*(C₀+1) by omega)
    have hkg : ((K*g:ℕ):ℝ) ≤ Y := by
      rw [yrepr]; dsimp [g]; push_cast; nlinarith only [h3,mul_le_mul_of_nonneg_right hc (show 0≤R by linarith)]
    exact (show (K:ℝ)^g ≤ (2:ℝ)^(K*g) by exact_mod_cast h).trans (by
      rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hkg)
  have gen : (2:ℝ)^(2*(g:ℝ)*P/K) ≤ Q := by
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    rw [div_le_iff₀ k0]
    have h1 := mul_le_mul_of_nonneg_right he (by positivity : 0 ≤ (v:ℝ)*((d+1:ℕ):ℝ)*s)
    have hc : (8:ℝ)≤c := by exact_mod_cast (show 8≤c by dsimp [c]; omega)
    have h2 := mul_le_mul_of_nonneg_right hc (show 0≤R*(K:ℝ) by positivity)
    rw [yrepr]; dsimp [R] at h2; nlinarith only [gpr,h1,h2]
  have hz' := fit hz
  have zsmall : (g:ℝ)*(P+B) ≤ Q := by
    exact (show (g:ℝ)*(P+B) ≤ (g*(P+B)+size ((1:ℕ),2*K):ℕ) by exact_mod_cast Nat.le_add_right _ _).trans hz'
  have tail := pow_le_pow_left₀ (by positivity) zsmall C₁
  have hprod := mul_le_mul (mul_le_mul hH gen (by positivity) (by linarith : 0≤Q)) (fit ht) (by positivity) (by positivity)
  have q34 : Q + Q*Q*Q ≤ Q^4 := by
    have h1 := le_self_pow₀ q1 (by decide : 3≠0)
    have h2 := mul_le_mul_of_nonneg_left q2 (pow_nonneg (show 0 ≤ Q by linarith) 3)
    nlinarith only [h1,h2]
  have qlast : (2:ℝ)^(Y*(C₁+5)) = Q^(C₁+5) := by
    exact_mod_cast Real.rpow_mul_natCast (by norm_num : (0:ℝ)≤2) Y (C₁+5)
  rw [qlast]
  constructor
  · have hmain := mul_le_mul ((add_le_add hgK hprod).trans q34) tail (by positivity) (by positivity)
    exact hmain.trans (by rw [← pow_add]; apply pow_le_pow_right₀ q1; omega)
  constructor
  · rw [Nat.cast_add,Nat.cast_pow]
    have hzpow := pow_le_pow_left₀ (by positivity) hz' C₁
    have a : Q ≤ Q^(C₁+1) := le_self_pow₀ q1 (by omega)
    have b' : Q^C₁ ≤ Q^(C₁+1) := pow_le_pow_right₀ q1 (by omega)
    have h := mul_le_mul_of_nonneg_left q2 (pow_nonneg (show 0 ≤ Q by linarith) (C₁+1))
    have h' : Q + Q^C₁ ≤ Q^(C₁+1+1) := by rw [pow_succ]; linarith
    exact ((add_le_add hH hzpow).trans h').trans (pow_le_pow_right₀ q1 (by omega : C₁+1+1 ≤ C₁+5))

  exact ⟨(fit le_rfl).trans (le_self_pow₀ q1 (by omega)), q2.trans (le_self_pow₀ q1 (by omega))⟩

end WeightedCSP.Rate
