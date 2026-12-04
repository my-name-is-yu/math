import HafnianCounter
import HafnianProgramPoly
import PermanentTimeArithmetic
noncomputable section
namespace HafnianMod.Wire
open WeightedCSP WeightedCSP.Factors WeightedCSP.Input Groundwork Groundwork.Prog Groundwork.Stepped Finset
open PermanentMod.Program (allowance pb_power val_mag)
variable {N k : ℕ}
def threshold (k : ℕ) := max 2 (max k (max (ct k) (max (span k) (programData k).length)))

theorem args_bound (A : Matrix (Fin N) (Fin N) ℤ) (k : ℕ) (hn : threshold k≤N) :
    (source A k).length≤allowance N ∧ num (source A k)≤allowance N ∧
    ∀ b<num (source A k), len (source A k,b)≤allowance N := by
  simp only [threshold,max_le_iff] at hn
  have sl : (source A k).length ≤ N+(N+1+N*N*N) := by
    rw [source,List.length_append,PermanentMod.Program.input_length]
    have := Nat.mul_le_mul_left (N*N) hn.2.1
    omega
  have nl : num (source A k)≤(N+1)*N := by
    simp only [num,dim_src,count_src]
    split
    · omega
    · exact Nat.mul_le_mul (by omega) hn.2.2.1
  refine ⟨sl.trans (by unfold allowance; nlinarith),nl.trans (by unfold allowance; nlinarith),?_⟩
  intro b hb
  rw [len_pair,len_bools,len_nat]
  have small : b.size≤b+1 := by have h := Groundwork.Prog.size_nat_le b; rw [size_nat] at h; omega
  dsimp only [allowance]
  nlinarith only [small,sl,hb,nl,Nat.zero_le (N^4),Nat.zero_le (N^3),Nat.zero_le (N^2),Nat.zero_le N]
theorem overhead (hbuild : PolyT build) (hweight : PolyT weight) (hm : PolyT modn) :
    ∃ p : ℕ,∀ {N} (A : Matrix (Fin N) (Fin N) ℤ) (k : ℕ), threshold k≤N →
      let x:=source A k
      x.length≤N^p ∧ num x≤N^p ∧ capBits x≤N^p ∧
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
  have ww : capBits x≤prec N := by change (modn x).bits.length≤_; rw [Nat.size_eq_bits_len]; rw [len_nat] at wu; exact le_trans (by omega : (modn x).size≤3*(modn x).size+2) wu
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

  obtain ⟨_,_,bb⟩ := active hb
  let pair := finProdFinEquiv.symm (⟨b,bb⟩ : Fin ((N/2+1)*ct k))
  let q := job (k:=k) pair.2
  have we := width_ok A k pair.1 q
  have val := val_mag _ we
  have hv := q.1.isLt
  have hm' := room pair.2
  have zz : valueAt A k b=Factors.value (callTables A k pair.1 q) := dif_pos bb
  rw [Int.natAbs_mul,zz]
  apply (Nat.mul_le_mul (Nat.lt_size_self _).le val).trans
  rw [←pow_add]
  apply Nat.pow_le_pow_right (by decide)
  have d1 := Nat.mul_le_mul_left N (show q.1.val≤4*N by omega)
  have d2 := Nat.mul_le_mul ww (show Fintype.card (rowIndex q)≤6*N by
    change Fintype.card (rowIndex q)<span k at hm'
    omega)
  change _ + (N*q.1.val+capBits x*Fintype.card (rowIndex q))≤N^p
  omega
end HafnianMod.Wire
