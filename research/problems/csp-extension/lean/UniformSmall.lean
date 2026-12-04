import UniformDirectTime

namespace PermanentMod.Uniform.Direct
open Groundwork Turing

/-- In the range N ≤ k+1 the exhaustive machine already has a singly
exponential-in-k-log-k bound, including the output and the unary header. -/
theorem small_time : ∃ (M : TM2ComputableAux Bool Bool) (c : ℕ),
    (∀ i,Finite (M.tm.Γ i)) ∧ ∀ k N (A : Square N ℤ), N≤k+1 →
    ∃ t, Wrap.Outputs M (input k A) (output k A) t ∧ t≤(k+2)^(c*(k+1)) := by
  obtain ⟨M,q,fin,run⟩ := direct_time
  refine ⟨M,16*q+6,fin,?_⟩
  intro k N A h
  obtain ⟨t,out,cost⟩ := run k N A
  refine ⟨t,out,cost.trans ?_⟩
  let b := k+2
  have hb : 2≤b := by unfold b; omega
  have h₁ : q≤b^q := Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left hb _)
  have h₂ : 2*N^N+3≤b^((k+1)+3) := by
    have p : N^N≤b^(k+1) := (Nat.pow_le_pow_left (by unfold b; omega) _).trans (Nat.pow_le_pow_right (by omega) h)
    rw [pow_add]; have q₁ := Nat.pow_le_pow_left hb 3
    have u := Nat.one_le_pow (k+1) b (by omega)
    nlinarith [Nat.mul_le_mul_left (b^(k+1)) q₁]
  have h₃ : 100*(N+k+2)^4≤b^15 := by
    have p : N+k+2≤b^2 := by unfold b; nlinarith
    have a : 100≤b^7 := (by decide : 100≤2^7).trans (Nat.pow_le_pow_left hb _)
    calc _ ≤ b^7*(b^2)^4 := Nat.mul_le_mul a (Nat.pow_le_pow_left p _)
         _ = b^15 := by ring
  calc _ ≤ b^q*b^((k+1)+3)*(b^15)^q := Nat.mul_le_mul (Nat.mul_le_mul h₁ h₂) (Nat.pow_le_pow_left h₃ _)
       _ = b^(q+((k+1)+3)+15*q) := by simp only [pow_add,pow_mul]
       _ ≤ _ := Nat.pow_le_pow_right (by omega) (by nlinarith)

end PermanentMod.Uniform.Direct
