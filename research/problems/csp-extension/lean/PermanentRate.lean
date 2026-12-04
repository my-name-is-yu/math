import PermanentBudget

noncomputable section
namespace PermanentMod.Program
open WeightedCSP WeightedCSP.Factors WeightedCSP.Input Groundwork Groundwork.Prog Groundwork.Stepped Layout Scalar Jobs Finset
variable {N k : ℕ}
def rate (k : ℕ) : ℝ := (k:ℝ)/Real.sqrt (Real.logb 2 (2*(max 1 k:ℕ)))
theorem rate_nonneg (k : ℕ) : 0≤rate k := div_nonneg (by positivity) (Real.sqrt_nonneg _)

theorem pb_power {f : ℕ→ℕ} (hf : PB f) : ∃ p : ℕ,∀ N≥2,f N≤N^p := by
  obtain ⟨c,h⟩ := hf
  refine ⟨c+2*c,fun n hn => (h n).trans ?_⟩
  rw [pow_add,pow_mul]
  apply Nat.mul_le_mul
  · exact Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left hn _)
  · apply Nat.pow_le_pow_left; nlinarith [Nat.mul_self_le_mul_self hn]

theorem overhead (hbuild : PolyT build) (hweight : PolyT weight) (hm : PolyT m) :
    ∃ p : ℕ,∀ {N} (A : Square N ℤ) (k : ℕ), threshold k≤N →
      let x:=source A k
      x.length≤N^p ∧ num x≤N^p ∧ wBits x≤N^p ∧
      ∀ b<num x,(build (x,b)).length≤N^p ∧ size (weight (x,b))≤N^p ∧
                (weight (x,b)*valueAt A k b).natAbs≤2^(N^p) := by
  obtain ⟨B,pB,mB,hB⟩ := hbuild.len_bound
  obtain ⟨W,pW,mW,hW⟩ := hweight.len_bound
  obtain ⟨U,pU,mU,hU⟩ := hm.len_bound
  let s := allowance
  have ps : PB s := (PB.const 50).mul ((PB.id'.add (PB.const 1)).pow 4)
  let prec := fun n => U (3*s n+2)
  have pp : PB prec := pU.comp (((PB.const 3).mul ps).add (PB.const 2))
  let f := fun n => s n + B (s n) + W (s n) + prec n + n*(4*n)+prec n*(6*n)
  have pf : PB f := ((((ps.add (pB.comp ps)).add (pW.comp ps)).add pp).add (PB.id'.mul ((PB.const 4).mul PB.id'))).add (pp.mul ((PB.const 6).mul PB.id'))
  obtain ⟨p,hp⟩ := pb_power pf
  refine ⟨p,?_⟩
  intro N A k hn x
  have hh := args_bound A k hn
  have hn' := hn
  simp only [threshold,max_le_iff] at hn'
  have all := hp N hn'.1
  change s N+B (s N)+W (s N)+prec N+N*(4*N)+prec N*(6*N)≤N^p at all
  have sx : len x≤3*s N+2 := by rw [len_bools]; dsimp only [x,s]; omega
  have wu := (hU x).trans (mU sx)
  have ww : wBits x≤prec N := by change (m x).bits.length≤_; rw [Nat.size_eq_bits_len]; rw [len_nat] at wu; exact le_trans (by omega : (m x).size≤3*(m x).size+2) wu
  refine ⟨hh.1.trans (by change s N≤N^p; omega),hh.2.1.trans (by change s N≤N^p; omega),ww.trans (by omega),?_⟩
  intro b hb
  have sl := hh.2.2 b hb
  have l1 := (hB (x,b)).trans (mB sl)
  have l2 := (hW (x,b)).trans (mW sl)
  change len (build (x,b)) ≤ B (s N) at l1
  change len (weight (x,b)) ≤ W (s N) at l2
  rw [len_bools] at l1
  rw [len_int] at l2
  refine ⟨by omega,by rw [size_int]; omega,?_⟩
  have bb : b < (N+1)*jobs k := by simpa only [x,num,n_source,if_neg (by omega : ¬N<2),count_source] using hb
  let pair := finProdFinEquiv.symm (⟨b,bb⟩ : Fin ((N+1)*jobs k))
  let job := jobOf (k:=k) pair.2
  have we := width_key A k pair.1 pair.2
  have val := val_mag _ we
  have card := (jobOf (k:=k) pair.2).2.2.1.property
  conv at val => rhs; rw [Shape.var_count,Shape.fac_count]; change 2^(N*(4*(E job).val.card)+wBits x*(6*(E job).val.card)); rw [show (E job).val.card=job.1.val from card]
  have tk := job.1.isLt
  change job.1.val<k at tk
  have zz : valueAt A k b=Factors.value (integralTables (residues A k) k pair.1 job) := dif_pos bb
  rw [Int.natAbs_mul,zz]
  apply (Nat.mul_le_mul (Nat.lt_size_self _).le val).trans
  rw [←pow_add]
  apply Nat.pow_le_pow_right (by decide)
  have d1 := Nat.mul_le_mul_left N (by omega : 4*job.1.val≤4*N)
  have d2 := Nat.mul_le_mul ww (by omega : 6*job.1.val≤6*N)
  omega

end PermanentMod.Program
