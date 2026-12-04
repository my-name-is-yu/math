import Ordinary
import Encode

namespace WeightedCSP

open Groundwork Groundwork.Host Turing Encode Serial Input

theorem encoded_length_le {v n w p : ℕ} (I : Instance v n) (hn : 2≤n) (hw : w≤((v+2)*n)^p) :
    (word I w).length ≤ ((v+2)*n)^(p+7) := by
  let Z := (v+2)*n
  have h2 : 2≤Z := hn.trans (Nat.le_mul_of_pos_left _ (by omega))
  have h1 : 1≤Z := by omega
  have vz : v ≤ Z := (show v≤v+2 by omega).trans (Nat.le_mul_of_pos_right _ (by omega))
  have nz : n ≤ Z := Nat.le_mul_of_pos_left _ (by omega)
  have vn : v*n ≤ Z := Nat.mul_le_mul_right _ (by omega)
  have vn2 : v*v*n*n ≤ Z^2 := by
    calc v*v*n*n = (v*n)^2 := by ring
         _ ≤ _ := Nat.pow_le_pow_left vn _
  have zz : Z≤Z^2 := Nat.le_self_pow (by decide) _
  have mass : v*n+v*v*n*n ≤ Z^3 := by
    have h := Nat.mul_le_mul_left (Z^2) h2
    rw [pow_succ]; omega
  have ps : 1≤Z^p := Nat.one_le_pow _ _ h1
  have wx : w+2 ≤ Z^(p+2) := by
    have h4 := (show 4 ≤ Z^2 from (by decide : 4 ≤ 2^2).trans (Nat.pow_le_pow_left h2 2))
    have h := Nat.mul_le_mul_left (Z^p) h4
    rw [pow_add]; change w≤Z^p at hw; omega
  have big := Nat.mul_le_mul mass wx
  rw [←pow_add,show 3+(p+2)=p+5 by omega] at big
  have pow5 {j : ℕ} (h : j≤p+5) : Z^j≤Z^(p+5) := Nat.pow_le_pow_right h1 h
  have summed : Z^2 ≤ Z^(p+5) := pow5 (by omega)
  have m4 := Nat.mul_le_mul_left (Z^(p+5)) (by
    exact (by decide : 4 ≤ 2^2).trans (Nat.pow_le_pow_left h2 2) : 4≤Z^2)
  -- The entire unary header also fits in the margin of two powers.
  have hh : v+n+(w+1)+3+v^2 ≤ 3*Z^(p+5) := by
    have a : v+n ≤ Z^2 := by
      have h := Nat.mul_le_mul_left Z h2; rw [pow_two]; omega
    have b : w+4 ≤ Z^(p+5) := by
      have z8 : 8≤Z^3 := (by decide : 8≤2^3).trans (Nat.pow_le_pow_left h2 3)
      have h := Nat.mul_le_mul_left (Z^p) z8
      have hz := pow5 (j:=p+3) (by omega)
      rw [pow_add] at hz
      change w≤Z^p at hw; omega
    have c := (Nat.pow_le_pow_left vz 2).trans summed
    omega
  change (word I w).length ≤ Z^(p+7)
  rw [word_length,show p+7=(p+5)+2 by omega,pow_add]
  omega

/-- Counting theorem on all normalized signed tables, including zero variables,
empty graphs, negative entries, and arbitrary (not necessarily power-of-two)
domain sizes. A single machine works for each degree and precision exponent. -/
theorem count_weighted_two_csp (d p : ℕ) :
    ∃ (machine : TM2ComputableAux Bool Bool) (C : ℕ), (∀ k, Finite (machine.tm.Γ k)) ∧
      ∀ (v n w : ℕ) (I : Instance v n), 2≤n → I.DegreeLE d → I.BitsLE w → w≤((v+2)*n)^p →
        ∃ time : ℕ, Nonempty (TM2OutputsInTime machine.tm ((word I w).map machine.inputAlphabet.invFun)
          (some ((Compile.output I.value).map machine.outputAlphabet.invFun)) time) ∧
          (time:ℝ) ≤ (n:ℝ)^((C:ℝ)*((v:ℝ)+2)/Real.sqrt (Real.logb 2 ((v:ℝ)+4))) := by
  obtain ⟨mach,C,hfin,run⟩ := ordinary_count d (p+7)
  refine ⟨mach,C,hfin,?_⟩
  intro v n w I hn hd hb hw
  have hval := model_word I hb
  have h := run (word I w)
  simp only [word,v_wrap,n_wrap] at h
  have hd' : (model (word I w)).DegreeLE d := by rw [hval]; exact (I.reindex_degree _ _).mpr hd
  obtain ⟨time,hr,ht⟩ := h hn hd' (encoded_length_le I hn hw)
  have eq : (model (word I w)).value = I.value := by rw [hval,Instance.reindex_value]
  rw [←eq]; exact ⟨time,hr,ht⟩

end WeightedCSP
