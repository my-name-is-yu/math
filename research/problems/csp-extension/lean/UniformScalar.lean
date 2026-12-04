import UniformBijection
import UniformCells

namespace PermanentMod.Uniform.Wire
open Packed Jobs Finset Host Scalar WeightedCSP Groundwork

theorem inversions_index {k} (q : Job k) : inversionCount k (index q)=(inversions (pi q)).card := by
  have small : q.2.1.val≤2*k := by have := q.2.1.isLt; have := q.1.isLt; omega
  unfold inversionCount; rw [arity_index,sum_fin]; simp_rw [sum_fin]
  have now (i : Fin q.2.1.val) : perm k (index q) i.val=((pi q) i).val := by
    rw [perm_index q i (i.isLt.trans_le small),dif_pos i.isLt]
  simp_rw [now]
  rw [←Fintype.sum_prod_type']
  simp only [Bool.and_eq_true,decide_eq_true_eq,Finset.sum_boole,inversions,Nat.cast_id]; rfl

theorem scalar_index {k} (q : Job k) :
    (if negative k (index q) then -(magnitude k (index q):ℤ) else (magnitude k (index q):ℤ))
      =mulWeight q := by
  simp only [negative,magnitude,level_index,arity_index,Host.fact_ok,inversions_index,
    mulWeight,sign_inv_count,decide_eq_true_eq,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  rw [show (-2:ℤ)=(-1)*2 by decide,mul_pow]
  let m : ℤ := ((2*k).factorial/q.2.1.val.factorial:ℕ)
  have rearr : (-1:ℤ)^q.1.val*2^q.1.val*m*(-1)^(inversions (pi q)).card =
      (-1:ℤ)^(q.1.val+(inversions (pi q)).card)*(2^q.1.val*m) := by rw [pow_add]; ring
  rw [rearr]
  rw [neg_one_pow_eq_pow_mod_two]
  split_ifs with h
  · simp [h,m]
  · have z : (q.1.val+(inversions (pi q)).card)%2=0 := by omega
    simp [z,m]

theorem sum_codes {k} (f : Fin (codeCount k)→ℤ)
    (zero : ∀ j : Fin (codeCount k),valid k j=false → f j=0) :
    ∑ j,f j = ∑ q : Job k,f (index q) := by
  classical
  let a := acceptedEquiv k
  have h : ∑ j : Fin (codeCount k), f j = ∑ j : {j : Fin (codeCount k) // valid k j=true}, f j.val := by
    rw [←Finset.sum_subtype (univ.filter (fun j : Fin (codeCount k) => valid k j=true)) (by simp)]
    symm
    apply Finset.sum_subset (filter_subset ..)
    intro j _ no
    exact zero j (by simpa using no)
  exact h.trans (Equiv.sum_comp a (fun j => f j.val)).symm

end PermanentMod.Uniform.Wire
