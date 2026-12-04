import UniformWireBudget
import UniformSmall
import UniformMux
import PermanentTimeArithmetic

namespace PermanentMod.Uniform.Wire
open Groundwork Groundwork.Prog Groundwork.Stepped WeightedCSP WeightedCSP.Factors Turing Finset

/-- Only a finite algebraic interface: the bit string must encode the named
bounded-occurrence table, and their weighted sum must decode to the answer.
There are no complexity or machine assumptions in this predicate. -/
def Represents : Prop := ∀ k N (A : Square N ℤ), 2≤N → k≤N →
  let x := input k A
  ∃ v : ℕ→ℤ, (∀ j<num x, ∃ t<k, ∃ F : Tables (4*t) N (6*t),
      OccurrenceLE F 3 ∧ BitsLE F (bits (x,j)) ∧
      build (x,j)=Raw.encode F (bits (x,j)) ∧ v j=Factors.value F) ∧
    finish (x,∑ j ∈ range (num x), weight (x,j)*v j) = output k A

theorem batch_bound {N k : ℕ} (hn : 2≤N) (p c q : ℕ) :
    let b := Program.budget N k c p
    ((q*((codeCount k+1)*b+2)^q:ℕ):ℝ) ≤
    ((codeCount k+1:ℕ):ℝ)^q * (N:ℝ)^(((q*c:ℕ):ℝ)*Program.rate k+((q*(p+2)+q+1:ℕ):ℝ)) := by
  intro b
  have h : (codeCount k+1)*b+2≤(codeCount k+1)*(b+2) := by nlinarith
  calc ((q*((codeCount k+1)*b+2)^q:ℕ):ℝ) ≤ ((q*((codeCount k+1)*(b+2))^q:ℕ):ℝ) := by exact_mod_cast Nat.mul_le_mul_left q (Nat.pow_le_pow_left h q)
       _ ≤ ((codeCount k+1:ℕ):ℝ)^q * ((q*(b+2)^q+1:ℕ):ℝ) := by
         push_cast; rw [mul_pow]; nlinarith [pow_nonneg (by positivity : (0:ℝ)≤(codeCount k:ℝ)+1) q]
       _ ≤ _ := mul_le_mul_of_nonneg_left (Program.batch_rate hn k c p q) (by positivity)

theorem fast_of_represents (correct : Represents) :
    ∃ (M : TM2ComputableAux Bool Bool) (q C D : ℕ), (∀ i,Finite (M.tm.Γ i)) ∧
    ∀ k N (A : Square N ℤ), 2≤N → k≤N →
    ∃ t,Wrap.Outputs M (input k A) (output k A) t ∧ (t:ℝ)≤
      ((codeCount k+1:ℕ):ℝ)^q * (N:ℝ)^((C:ℝ)*Program.rate k+D) := by
  obtain ⟨p,oh⟩ := overhead
  obtain ⟨M,fin,rates⟩ := count_bounded_occurrence 3
  obtain ⟨c,calls⟩ := rates p
  obtain ⟨H,hfin,q,batch⟩ := Batch.machine M fin num build weight finish num_poly build_poly weight_poly finish_poly
  let d := max 2 p
  refine ⟨H,q,q*(8*c),q*(d+2)+q+1,hfin,?_⟩
  intro k N A hn hk
  let x := input k A
  obtain ⟨v,jobs,dec⟩ := correct k N A hn hk
  obtain ⟨xl,each⟩ := oh A hn hk
  let base := Program.budget N k (8*c) d
  let B := (codeCount k+1)*base
  have pos : 1≤N := by omega
  have pp : N^p≤base := (Nat.pow_le_pow_right (by omega) (le_max_right 2 p)).trans (le_max_left ..)
  have bl : base≤B := Nat.le_mul_of_pos_left _ (by omega)
  have nn := (arguments A hn hk).2.1
  have n2 : N^2≤base := (Nat.pow_le_pow_right (by omega) (le_max_left 2 p)).trans (le_max_left ..)
  have nle : num x≤B := nn.trans (Nat.mul_le_mul (by omega) n2)
  obtain ⟨u,hu,out⟩ := batch x B v ((xl.trans pp).trans bl) nle (by
    intro j hj
    obtain ⟨t,ht,F,hd,hb,hw,hv⟩ := jobs j hj
    obtain ⟨bs,ws,bw,all⟩ := each j hj
    have we : bits (x,j)≤((4*t+2)*N)^p := bw.trans (Nat.pow_le_pow_left (by nlinarith) _)
    obtain ⟨u,done,step⟩ := calls _ _ _ _ F hn hd hb we
    have scale := mul_le_mul_of_nonneg_left (compare_shape t k ht) (Nat.cast_nonneg (α:=ℝ) c)
    have s : (c:ℝ)*(max 2 (4*t):ℕ)/Real.sqrt (Real.logb 2 (2*((max 2 (4*t):ℕ):ℝ))) ≤
        ((8*c:ℕ):ℝ)*Program.rate k := by
      simpa only [Program.rate,Nat.cast_mul,Nat.cast_ofNat,div_eq_mul_inv,mul_left_comm,mul_comm,mul_assoc] using scale
    have uB : u≤base := (Nat.le_floor (step.trans (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast pos) s))).trans (le_max_right ..)
    refine ⟨bs.trans (pp.trans bl),ws.trans (pp.trans bl),?_,u,uB.trans bl,?_⟩
    · rw [Int.natAbs_mul,hv]
      have val := Program.val_mag F hb
      apply (Nat.mul_le_mul (Nat.lt_size_self _).le val).trans
      rw [←pow_add]; apply Nat.pow_le_pow_right (by decide)
      apply le_trans _ (all.trans (pp.trans bl))
      have e := Nat.mul_le_mul_left N (Nat.mul_le_mul_left 4 ht.le)
      have g := Nat.mul_le_mul_left (bits (x,j)) (Nat.mul_le_mul_left 6 ht.le)
      rw [size_int] at all ⊢; dsimp only [x] at *; omega
    · rw [hw,hv]; exact done)
  refine ⟨u,dec ▸ out,?_⟩
  exact (show (u:ℝ)≤((q*(B+2)^q:ℕ):ℝ) by exact_mod_cast hu).trans (batch_bound hn d (8*c) q)

end PermanentMod.Uniform.Wire
