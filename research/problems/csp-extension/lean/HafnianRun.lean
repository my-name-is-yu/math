import HafnianProgramCorrect
import PermanentFinish
noncomputable section
namespace HafnianMod.Wire
open Finset Groundwork WeightedCSP
variable {N k : ℕ}
def valueAt (A : Matrix (Fin N) (Fin N) ℤ) (k b : ℕ) : ℤ :=
  if h : b < (N/2+1)*ct k then
    let p:=finProdFinEquiv.symm (⟨b,h⟩ : Fin ((N/2+1)*ct k))
    Factors.value (callTables A k p.1 (job p.2))
  else 0
theorem key_eq (i : Fin (N/2+1)) (j : Fin (ct k)) : (finProdFinEquiv (i,j)).val=key i j := by
  change j.val+ct k*i.val=i.val*ct k+j.val
  ring
theorem value_key (A : Matrix (Fin N) (Fin N) ℤ) (i : Fin (N/2+1)) (j : Fin (ct k)) :
    valueAt A k (key i j) = Factors.value (callTables A k i (job j)) := by
  rw [←key_eq,valueAt,dif_pos (finProdFinEquiv (i,j)).isLt]
  change (fun p : Fin (N/2+1) × Fin (ct k) => Factors.value (callTables A k p.1 (job (k:=k) p.2))) (finProdFinEquiv.symm (finProdFinEquiv (i,j))) = _
  rw [Equiv.symm_apply_apply]
theorem num_even (A : Matrix (Fin N) (Fin N) ℤ) (k : ℕ) (even : Even N) (hn : 2≤N) :
    num (source A k)=(N/2+1)*ct k := by
  have hh : N%2=0 := by obtain ⟨_,h⟩:=even; omega
  simp [num,hn.not_gt,hh]
theorem sum_correct (A : Matrix (Fin N) (Fin N) ℤ) (k : ℕ) (even : Even N) (hn : 2≤N) :
    let x:=source A k
    ((∑ b∈range (num x),weight (x,b)*valueAt A k b : ℤ) : Residue N k)=((numerator k (residues A k) : ℤ) : Residue N k) := by
  dsimp only
  rw [num_even A k even hn,Int.cast_sum,←Fin.sum_univ_eq_sum_range,←Equiv.sum_comp finProdFinEquiv,Fintype.sum_prod_type,call_identity A even k]
  apply sum_congr rfl; intro i _
  rw [←Equiv.sum_comp ((Fintype.equivFin (Job k)).symm)]
  apply sum_congr rfl; intro j _
  rw [key_eq,weight_ok A i j even,value_key]
  rfl
theorem haf_empty (A : Matrix (Fin 0) (Fin 0) ℤ) : haf A=1 := by
  have hh : matchings (∅ : Finset (Fin 0))={∅} := by decide
  simp [haf,hafOn,hh,mass]
theorem finish_ok (A : Matrix (Fin N) (Fin N) ℤ) (k : ℕ) :
    let x:=source A k
    finish (x,∑ b∈range (num x),weight (x,b)*valueAt A k b)=output k A := by
  dsimp only [finish,output]
  rw [dim_src,kn_src]
  by_cases hz : N=0
  · subst N
    simp only [haf_empty]
    exact congrArg (toWord k) (congrArg Int.toNat (Int.natCast_emod 1 (2^k)))
  rw [if_neg hz,md_src]
  rcases Nat.even_or_odd N with even|odd
  · have hn : 2≤N := by obtain ⟨a,ha⟩:=even; omega
    have eq := (ZMod.intCast_eq_intCast_iff' ..).mp (sum_correct A k even hn)
    apply congrArg (Groundwork.toWord k)
    rw [←residue_haf A k,←decode (residues A k) k]
    change _ = ((numerator k (residues A k) % (Numeric.modSize N k : ℤ))/(denom N k : ℤ)).toNat
    rw [←eq,←PermanentMod.Program.umod_eq _ (Numeric.mod_pos N k),←Int.natCast_ediv,Int.toNat_natCast]
  · have hh : haf A=0 := hafOn_odd A univ (by simpa using odd)
    have nn : num (source A k)=0 := by
      have hv : N%2=1 := by obtain ⟨_,h⟩:=odd; omega
      simp [num,hv]
    simp [hh,nn,PermanentMod.Program.unsignedMod,PermanentMod.Host.cap]
end HafnianMod.Wire
