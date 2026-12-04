import PermanentProgramTable

noncomputable section
namespace PermanentMod.Program
open Groundwork WeightedCSP WeightedCSP.Input Layout Scalar Jobs Finset
variable {N k : ℕ}
private theorem parity (l : ℕ) (w m : ℤ) :
    (if (l+(decide (w<0)).toNat)%2=0 then m*(w.natAbs:ℤ) else -(m*(w.natAbs:ℤ))) =
    (-1:ℤ)^l*m*w := by
  rcases Nat.even_or_odd l with ⟨t,ht⟩|⟨t,ht⟩ <;> subst l <;>
    by_cases hw : w<0 <;> simp [hw,abs_of_neg,abs_of_nonneg,le_of_not_gt,two_mul,pow_add,
       ←mul_pow] <;> ring_nf <;> simp_all

theorem weight_key (A : Square N ℤ) (i : Fin (N+1)) (j : Fin (jobs k)) :
    weight (source A k,key i j)=kernel N i * mulWeight (jobOf j) * ((evalB (residues A k) k i).det.val:ℤ) := by
  have hh := head_values A i j
  dsimp only [weight]
  rw [det_key A i j,(index_ok A i j).1,n_source,hh.2.2.1,hh.2.2.2,choose_ok (by omega : i.val≤N)]
  change (if _ then _ else _) = _
  generalize (evalB (residues A k) k i).det.val=d
  change (if (N-i.val+(decide (mulWeight (jobOf j)<0)).toNat)%2=0 then
    (N.choose i:ℤ)*(mulWeight (jobOf j)).natAbs*d else -((N.choose i:ℤ)*(mulWeight (jobOf j)).natAbs*d)) = _
  by_cases s : (N-i.val+(decide (mulWeight (jobOf j)<0)).toNat)%2=0 <;>
    have p := parity (N-i.val) (mulWeight (jobOf j)) (N.choose i) <;>
    (first | rw [if_pos s] at p ⊢ | rw [if_neg s] at p ⊢) <;> unfold kernel <;> linear_combination (d:ℤ)*p

def valueAt (A : Square N ℤ) (k b : ℕ) : ℤ :=
  if h : b < (N+1)*jobs k then
    let p := finProdFinEquiv.symm (⟨b,h⟩ : Fin ((N+1)*jobs k))
    Factors.value (integralTables (residues A k) k p.1 (jobOf p.2))
  else 0

theorem key_eq (i : Fin (N+1)) (j : Fin (jobs k)) : (finProdFinEquiv (i,j)).val=key i j := by
  change j.val+jobs k*i.val=i.val*jobs k+j.val
  ring

set_option maxHeartbeats 3000000 in
theorem value_key (A : Square N ℤ) (i : Fin (N+1)) (j : Fin (jobs k)) :
    valueAt A k (key i j) = Factors.value (integralTables (residues A k) k i (jobOf j)) := by
  rw [←key_eq,valueAt,dif_pos (finProdFinEquiv (i,j)).isLt]
  change (fun p : Fin (N+1) × Fin (jobs k) => Factors.value (integralTables (residues A k) k p.1 (jobOf (k:=k) p.2))) (finProdFinEquiv.symm (finProdFinEquiv (i,j))) = _
  rw [Equiv.symm_apply_apply]

set_option maxHeartbeats 1800000 in
theorem sum_correct (A : Square N ℤ) (k : ℕ) (hn : 2≤N) :
    let s:=∑ b ∈ range (num (source A k)),weight (source A k,b)*valueAt A k b
    (s : ZMod (modulus N k))=(numerator (residues A k) k : ℤ) := by
  dsimp only
  rw [num,n_source,if_neg (by omega : ¬N<2),count_source,←Fin.sum_univ_eq_sum_range]
  push_cast
  rw [←Equiv.sum_comp finProdFinEquiv,Fintype.sum_prod_type,all_jobs]
  apply sum_congr rfl; intro i _
  rw [←Equiv.sum_comp ((Fintype.equivFin (Job k)).symm)]
  apply sum_congr rfl; intro j _
  rw [key_eq,weight_key,value_key]
  simp [answer,jobOf]
end PermanentMod.Program
