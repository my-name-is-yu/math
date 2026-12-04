import UniformWireTime

set_option maxHeartbeats 1500000
namespace PermanentMod.Uniform
open Groundwork Turing WeightedCSP

theorem count_factor (k q : ℕ) :
    (Wire.codeCount k+1)^q≤(k+2)^((8*q+6*q)*(k+1)) := by
  let b := k+2
  have hb : 2≤b := by unfold b; omega
  have rad : Wire.radix k≤b^2 := by unfold Wire.radix b; nlinarith
  have c : Wire.codeCount k≤b^(2*(4*k+2)) := by
    dsimp [Wire.codeCount,Wire.width]; rw [pow_mul]; exact Nat.pow_le_pow_left rad _
  have h₁ : Wire.codeCount k+1≤b^(2*(4*k+2)+1) := by
    rw [pow_succ]; nlinarith [Nat.mul_le_mul_left (b^(2*(4*k+2))) hb,Nat.one_le_pow (2*(4*k+2)) b (by omega)]
  apply (Nat.pow_le_pow_left h₁ q).trans
  rw [←pow_mul]
  exact Nat.pow_le_pow_right (by omega) (by nlinarith)

def slow (x : Word) : Bool := decide (Direct.dim x<2 ∨ Direct.dim x≤Direct.prec x)

/-- Only the statement about the binary tables and their integer sum is a
hypothesis. Selection of the finite program and all cost constants is
outside the quantifiers over the two input parameters. -/
theorem target_of_represents (sem : Wire.Represents) : Target := by
  obtain ⟨F,b,C,D,finF,fast⟩ := Wire.fast_of_represents sem
  obtain ⟨S,s,finS,small⟩ := Direct.small_time
  have sel : PolyT slow := by unfold slow; fun_prop
  obtain ⟨M,q,fin,run⟩ := mux slow id sel PolyT.id' S F finS finF
  let a : ℕ := s+(8*b+6*b)+10
  refine ⟨2*a*q,M,q*C,q*(D+5)+a*q+3*q+1,fin,?_⟩
  intro k N A
  let x := input k A
  let z := max 2 N
  let d := k+2
  let g : ℕ := d^(a*(k+1))
  let E := (C:ℝ)*Program.rate k+D
  have hz : 2≤z := le_max_left ..
  have hd : 2≤d := by dsimp [d]; omega
  have he : 0≤E := add_nonneg (mul_nonneg (by positivity) (Program.rate_nonneg _)) (by positivity)
  have z₁ : (1:ℝ)≤z := by exact_mod_cast (by omega : 1≤z)
  have ez : 1≤(z:ℝ)^E := Real.one_le_rpow z₁ he
  have hg : 1≤g := Nat.one_le_pow _ d (by omega)
  have sub : ∃ t,(if slow x then Wrap.Outputs S (id x) (output k A) t else Wrap.Outputs F x (output k A) t) ∧
      (t:ℝ)≤g*(z:ℝ)^E := by
    by_cases h : N<2 ∨ N≤k
    · obtain ⟨t,r,ht⟩ := small k N A (by omega)
      have ff : slow x=true := by simpa [slow,x] using h
      refine ⟨t,by simpa [ff] using r,?_⟩
      have H : (k+2)^(s*(k+1))≤g := Nat.pow_le_pow_right (by omega) (by dsimp only [a]; nlinarith only [Nat.zero_le k,Nat.zero_le (k*b),Nat.zero_le (k*s),Nat.zero_le b,Nat.zero_le s])
      exact (show (t:ℝ)≤g by exact_mod_cast ht.trans H).trans (le_mul_of_one_le_right (by positivity) ez)
    · obtain ⟨t,r,ht⟩ := fast k N A (by omega) (by omega)
      have ff : slow x=false := by simpa [slow,x] using h
      refine ⟨t,by simpa [ff] using r,?_⟩
      have H : (Wire.codeCount k+1)^b≤g := (count_factor k b).trans
        (Nat.pow_le_pow_right (by omega) (by dsimp only [a]; nlinarith only [Nat.zero_le k,Nat.zero_le (k*b),Nat.zero_le (k*s),Nat.zero_le b,Nat.zero_le s]))
      have eq : z=N := max_eq_right (by omega)
      rw [eq]; exact ht.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast H) (by positivity))
  obtain ⟨t,rt,ht⟩ := sub
  obtain ⟨u,r,hu⟩ := run x (output k A) t rt
  refine ⟨u,r,?_⟩
  have length : x.length=k+1+(N+1+N*N*k) := by simp [x,input,Serial.header,Program.input_length]; omega
  have d_le : d≤g := by
    calc d = d^1 := (pow_one _).symm
         _ ≤ g := ?_
    exact Nat.pow_le_pow_right (by omega) (by dsimp only [a]; nlinarith only [Nat.zero_le k,Nat.zero_le (k*b),Nat.zero_le (k*s),Nat.zero_le b,Nat.zero_le s])
  have d1 : k+2≤g := d_le
  have n1 : N≤z := le_max_right ..
  have natlen : 2*x.length+2≤g*z^5 := by
    rw [length]
    have n3 : N*N*k≤z^2*g := by rw [sq]; gcongr; omega
    have d2 : 2≤z^2 := (by decide : 2≤2^2).trans (Nat.pow_le_pow_left hz _)
    have grow : 8*z^2≤z^5 := by
      rw [show (5:ℕ)=2+3 by decide,pow_add]; nlinarith [Nat.mul_le_mul_left (z^2) (Nat.pow_le_pow_left hz 3)]
    have gz : g≤g*z^2 := Nat.le_mul_of_pos_right _ (by positivity)
    have zz : z≤g*z^2 := (show z≤z^2 by nlinarith only [hz,Nat.mul_le_mul_left z hz]).trans
      (Nat.le_mul_of_pos_left _ (by omega))
    have u := Nat.mul_le_mul_left g grow
    calc _ ≤ 8*(g*z^2) := by rw [mul_comm (z^2) g] at n3; omega
         _ ≤ _ := by nlinarith only [u]
  have nr : ((2*x.length+2:ℕ):ℝ)≤(g:ℝ)*(z:ℝ)^5 := by exact_mod_cast natlen
  have big : ((x.length+(id x).length+t+2:ℕ):ℝ)≤(g:ℝ)*(z:ℝ)^(E+6) := by
    rw [Real.rpow_add (by positivity : (0:ℝ)<z),Real.rpow_ofNat]; push_cast at *
    have two : (2:ℝ)≤z := by exact_mod_cast hz
    have z5 : (1:ℝ)≤(z:ℝ)^5 := one_le_pow₀ z₁
    have both := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right two (pow_nonneg (by positivity : 0≤(z:ℝ)) 5)) (by positivity : 0≤(g:ℝ)*(z:ℝ)^E)
    simp only [id_eq]
    nlinarith only [both,nr,ht,mul_le_mul_of_nonneg_right ez (by positivity : 0≤(g:ℝ)*(z:ℝ)^5),
      mul_le_mul_of_nonneg_right z5 (by positivity : 0≤(g:ℝ)*(z:ℝ)^E)]
  have gpow : g^q≤d^(2*a*q*k)*z^(a*q) := by
    by_cases zero : k=0
    · subst k; simp only [g,d,zero_add,mul_one,mul_zero,pow_zero,one_mul]
      rw [←pow_mul]; exact Nat.pow_le_pow_left hz _
    · have h : g^q≤d^(2*a*q*k) := by
        dsimp only [g]; rw [←pow_mul]; apply Nat.pow_le_pow_right (by omega); nlinarith only [Nat.mul_le_mul_left (a*q) (show 1≤k by omega)]
      exact h.trans (Nat.le_mul_of_pos_right _ (by exact pow_pos (by omega) _))
  have qle : q≤z^q := Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left hz _)
  have up := (show (u:ℝ)≤(q:ℝ)*(((x.length+(id x).length+t+2:ℕ):ℝ)^q) by exact_mod_cast hu).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) big q) (by positivity))
  rw [mul_pow] at up
  have g' : (g:ℝ)^q≤(d:ℝ)^(2*a*q*k)*(z:ℝ)^(a*q) := by exact_mod_cast gpow
  have q' : (q:ℝ)≤(z:ℝ)^q := by exact_mod_cast qle
  apply up.trans
  have zpos : (0:ℝ)<z := by linarith
  calc _ ≤ (z:ℝ)^q*((d:ℝ)^(2*a*q*k)*(z:ℝ)^(a*q)*((z:ℝ)^(E+6))^q) := by gcongr
       _ = (d:ℝ)^(2*a*q*k)*(z:ℝ)^((q:ℝ)+(a*q:ℕ)+(E+6)*q) := by
         conv_rhs => rw [Real.rpow_add zpos,Real.rpow_add zpos,Real.rpow_natCast,Real.rpow_natCast,Real.rpow_mul (le_of_lt zpos),Real.rpow_natCast]
         ring
       _ ≤ _ := by
         simp only [Nat.cast_pow]
         change _ ≤ (d:ℝ)^(2*a*q*k)*(z:ℝ)^(((q*C:ℕ):ℝ)*k/Real.sqrt (Real.logb 2 (2*(max 1 k:ℕ)))+((q*(D+5)+a*q+3*q+1:ℕ):ℝ))
         apply mul_le_mul_of_nonneg_left _ (by positivity)
         apply Real.rpow_le_rpow_of_exponent_le z₁
         dsimp only [E,Program.rate]; push_cast; ring_nf; linarith

end PermanentMod.Uniform
