import PermanentRate

noncomputable section
namespace PermanentMod.Program
open WeightedCSP WeightedCSP.Factors WeightedCSP.Input Groundwork Turing Layout Scalar Jobs Finset
variable {N k : ℕ}

def RunsAt (M : TM2ComputableAux Bool Bool) (A : Square N ℤ) (k b t : ℕ) : Prop :=
  Wrap.Outputs M (build (source A k,b)) (Compile.output (valueAt A k b)) t

private theorem rate_scale (t k C : ℕ) (ht : t<k) :
    let V:=max 2 (4*t)
    (C:ℝ)*V/Real.sqrt (Real.logb 2 (2*(V:ℝ))) ≤ ((8*C:ℕ):ℝ)*rate k := by
  intro V
  have h := mul_le_mul_of_nonneg_left (compare_shape t k ht) (Nat.cast_nonneg (α:=ℝ) C)
  simpa only [V,rate,Nat.cast_mul,Nat.cast_ofNat,div_eq_mul_inv,mul_assoc,mul_left_comm,mul_comm] using h

theorem counter (p : ℕ) :
    ∃ M : TM2ComputableAux Bool Bool, (∀ s,Finite (M.tm.Γ s)) ∧ ∃ c : ℕ,
    ∀ {N} (A : Square N ℤ) (k b : ℕ), b<num (source A k) →
      (∃ t,RunsAt M A k b t) ∧ (wBits (source A k)≤N^p →
        ∃ t, RunsAt M A k b t ∧ (t:ℝ)≤(N:ℝ)^((c:ℝ)*rate k)) := by
  obtain ⟨M,hM,all⟩ := count_bounded_occurrence 3
  obtain ⟨C,run⟩ := all p
  refine ⟨M,hM,8*C,?_⟩
  intro N A k b hb
  have hn : 2≤N := by by_contra! small; simp [num,small] at hb
  rw [num,n_source,if_neg (by omega : ¬N<2),count_source] at hb
  let r := finProdFinEquiv.symm (⟨b,hb⟩ : Fin ((N+1)*jobs k))
  have keyb : key r.1 r.2=b := by
    rw [←key_eq,Prod.mk.eta]; exact congrArg Fin.val (finProdFinEquiv.apply_symm_apply _)
  let q := jobOf (k:=k) r.2
  let F := integralTables (residues A k) k r.1 q
  let v := Chain.nVar (Shape.extra (E q))
  let w := wBits (source A k)
  have hd : OccurrenceLE F 3 := Shape.occurrence _ _ _ _
  have hw : BitsLE F w := width_key _ _ _ _
  have small : 2≤(v+2)*N := by nlinarith
  have conv (t : ℕ) : RunsAt M A k b t ↔ Wrap.Outputs M (Raw.encode F w) (Compile.output (Factors.value F)) t := by
    rw [RunsAt,←keyb,build_key,value_key]
  constructor
  · obtain ⟨_,R⟩ := all w
    have H : w≤((v+2)*N)^w := Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left small _)
    obtain ⟨t,out,_⟩ := R _ _ _ _ F hn hd hw H
    exact ⟨t,(conv t).mpr out⟩
  · intro H
    have ww : w≤((v+2)*N)^p := H.trans (Nat.pow_le_pow_left (by nlinarith) _)
    obtain ⟨t,out,h⟩ := run _ _ _ _ F hn hd hw ww
    refine ⟨t,(conv t).mpr out,h.trans (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1≤N)) ?_)⟩
    rw [Shape.var_count,show (E q).val.card=q.1.val from q.2.2.1.property]
    exact rate_scale _ _ _ q.1.isLt

/-- A finite set of individually terminating calls admits one common natural budget. -/
theorem finite_budget (M : TM2ComputableAux Bool Bool) (A : Square N ℤ) (k : ℕ)
    (run : ∀ b<num (source A k),∃ t,RunsAt M A k b t) :
    let x:=source A k
    ∃ B,x.length≤B ∧ num x≤B ∧ ∀ b<num x,(build (x,b)).length≤B ∧ Groundwork.size (weight (x,b))≤B ∧
        (weight (x,b)*valueAt A k b).natAbs≤2^B ∧ ∃ t≤B,RunsAt M A k b t := by
  intro x
  let term (r : Fin (num x)) := (build (x,r.val)).length+Groundwork.size (weight (x,r.val))+
    (weight (x,r.val)*valueAt A k r.val).natAbs+(run r.val r.isLt).choose
  let B := x.length+num x+∑ r, term r
  refine ⟨B,by dsimp only [B]; omega,by dsimp only [B]; omega,?_⟩
  intro b hb
  let r : Fin (num x) := ⟨b,hb⟩
  have le := single_le_sum (f:=term) (fun _ _ => Nat.zero_le _) (mem_univ r)
  change (build (x,b)).length+Groundwork.size (weight (x,b))+
    (weight (x,b)*valueAt A k b).natAbs+(run b hb).choose ≤ _ at le
  have t := (run b hb).choose_spec
  have a : (weight (x,b)*valueAt A k b).natAbs≤B := by dsimp only [B]; omega
  refine ⟨by dsimp only [B]; omega,by dsimp only [B]; omega,a.trans Nat.lt_two_pow_self.le,(run b hb).choose,by dsimp only [B]; omega,t⟩

end PermanentMod.Program
