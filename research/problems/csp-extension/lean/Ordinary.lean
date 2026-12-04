import Main

namespace WeightedCSP

open Groundwork Groundwork.Prog Groundwork.Host Groundwork.TM Turing Input Prepare

/-- Explicit base-n bound with the initialization threshold removed. -/
theorem ordinary_preprocess (d : ℕ) (decode : Word → Word) (hdec : PolyT decode) :
    ∃ (machine : TM2ComputableAux Bool Bool), (∀ k, Finite (machine.tm.Γ k)) ∧ ∀ p : ℕ, ∃ A : ℕ,
      ∀ raw : Word, let x := decode raw; let v := vertices x; let n := domain x
      2≤n → (model x).DegreeLE d → x.length≤((v+2)*n)^p → raw.length≤((v+2)*n)^p →
      ∃ time : ℕ, Nonempty (TM2OutputsInTime machine.tm (raw.map machine.inputAlphabet.invFun)
        (some ((Compile.output (model x).value).map machine.outputAlphabet.invFun)) time) ∧
        (time:ℝ) ≤ (n:ℝ)^((A:ℝ)*((v:ℝ)+2) / Real.sqrt (Real.logb 2 ((v:ℝ)+4))) := by
  obtain ⟨mach,threshold,hth,hfinite,all⟩ := machine_exp d decode hdec
  refine ⟨mach,hfinite,?_⟩
  intro p
  obtain ⟨C,run⟩ := all (3*p)
  refine ⟨2*C*(threshold+1),?_⟩
  intro raw x v n hn hd hx hraw
  let V := volume threshold x
  have base : threshold ≤ V := le_max_left _ _
  have vV : v≤V := le_max_right _ _
  have V1 : 1≤V := by omega
  have zn : 2 ≤ V*n := hn.trans (Nat.le_mul_of_pos_left _ V1)
  have wide : (v+2)*n ≤ (V*n)^3 := by
    have a : v+2 ≤ 3*V := by omega
    have h3 : 3 ≤ (V*n)^2 := (by decide : 3≤2^2).trans (Nat.pow_le_pow_left zn 2)
    calc (v+2)*n ≤ (3*V)*n := Nat.mul_le_mul_right _ a
         _ = 3*(V*n) := by ring
         _ ≤ (V*n)^2*(V*n) := Nat.mul_le_mul_right _ h3
         _ = _ := by ring
  have hx' := hx.trans (Nat.pow_le_pow_left wide p)
  rw [←pow_mul] at hx'
  have hr' := hraw.trans (Nat.pow_le_pow_left wide p)
  rw [←pow_mul] at hr'
  obtain ⟨t,hr,ht⟩ := run raw hn hd hx' hr'
  refine ⟨t,hr,ht.trans ?_⟩
  have Vbound : V ≤ (threshold+1)*(v+2) := by
    apply max_le
    · exact (Nat.le_succ threshold).trans (Nat.le_mul_of_pos_right _ (by omega))
    · exact (show v≤v+2 by omega).trans (Nat.le_mul_of_pos_left _ (by omega))
  have n0 : 0<(n:ℝ) := by exact_mod_cast (by omega : 0<n)
  have nlog : 1≤Real.logb 2 (n:ℝ) := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) n0,Real.rpow_one]; exact_mod_cast hn
  have hs := ClauseBound.ParityChecks.Binom.clog_le_logb_add_one (by omega : 1≤n)
  have s2 : (Nat.clog 2 n:ℝ) ≤ 2*Real.logb 2 (n:ℝ) := by linarith
  have vo : 0<(v:ℝ)+4 := by positivity
  have lden : (0:ℝ)<Real.logb 2 ((v:ℝ)+4) :=
    Real.logb_pos (by norm_num) (by have := Nat.cast_nonneg (α:=ℝ) v; linarith)
  have den0 := Real.sqrt_pos.2 lden
  have denle : Real.sqrt (Real.logb 2 ((v:ℝ)+4)) ≤ Real.sqrt (Real.logb 2 ((V:ℝ)+4)) :=
    Real.sqrt_le_sqrt ((Real.logb_le_logb (by norm_num : (1:ℝ)<2) vo (by positivity : (0:ℝ)<(V:ℝ)+4)).mpr (by exact_mod_cast Nat.add_le_add_right vV 4))
  have vr : (V:ℝ) ≤ ((threshold:ℝ)+1)*((v:ℝ)+2) := by exact_mod_cast Vbound
  have en : (C:ℝ)*V*Nat.clog 2 n ≤ (C:ℝ)*(((threshold:ℝ)+1)*((v:ℝ)+2))*(2*Real.logb 2 (n:ℝ)) := by gcongr
  let R := ((2*C*(threshold+1):ℕ):ℝ)*((v:ℝ)+2)/Real.sqrt (Real.logb 2 ((v:ℝ)+4))
  change (2:ℝ)^((C:ℝ)*V*Nat.clog 2 n / Real.sqrt (Real.logb 2 ((V:ℝ)+4))) ≤ (n:ℝ)^R
  calc _ ≤ (2:ℝ)^(Real.logb 2 (n:ℝ)*R) := by
         apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
         apply (div_le_div_of_nonneg_left (by positivity) den0 denle).trans
         calc _ ≤ _ := div_le_div_of_nonneg_right en den0.le
              _ = _ := by dsimp [R]; push_cast; ring
       _ = (n:ℝ)^R := by
         rw [Real.rpow_mul (by norm_num : (0:ℝ)≤2),Real.rpow_logb (by norm_num) (by norm_num) n0]

theorem ordinary_count (d p : ℕ) :
    ∃ (machine : TM2ComputableAux Bool Bool) (A : ℕ), (∀ k, Finite (machine.tm.Γ k)) ∧
      ∀ x : Word, let v := vertices x; let n := domain x
      2≤n → (model x).DegreeLE d → x.length≤((v+2)*n)^p →
      ∃ time : ℕ, Nonempty (TM2OutputsInTime machine.tm (x.map machine.inputAlphabet.invFun)
        (some ((Compile.output (model x).value).map machine.outputAlphabet.invFun)) time) ∧
        (time:ℝ) ≤ (n:ℝ)^((A:ℝ)*((v:ℝ)+2) / Real.sqrt (Real.logb 2 ((v:ℝ)+4))) := by
  obtain ⟨M,finite,all⟩ := ordinary_preprocess d id PolyT.id'
  obtain ⟨A,run⟩ := all p
  exact ⟨M,A,finite,fun x hn hd hx => run x hn hd hx hx⟩

end WeightedCSP
