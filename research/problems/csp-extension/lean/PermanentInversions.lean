import PermanentStatement
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Data.ZMod.Basic

namespace PermanentMod
open Finset Equiv

variable {N : ℕ}
abbrev Edge (N : ℕ) := Fin N × Fin N

def inversions (σ : Perm (Fin N)) : Finset (Edge N) :=
  univ.filter fun p => p.1 < p.2 ∧ σ p.2 < σ p.1

theorem sign_inv_count (σ : Perm (Fin N)) :
    (σ.sign : ℤ) = (-1:ℤ)^(inversions σ).card := by
  rw [σ.sign_eq_prod_prod_Ioi]
  simp only [Units.coe_prod]
  have localSign (i j : Fin N) :
      (if j ∈ Ioi i then (Units.val (if σ i < σ j then (1:ℤˣ) else -1)) else 1) =
        (if i<j ∧ σ j<σ i then (-1:ℤ) else 1) := by
    by_cases h : i<j
    · rcases lt_or_gt_of_ne (σ.injective.ne h.ne) with hh|hh <;> simp [h,hh,hh.not_gt]
    · simp [h]
  calc _ = ∏ i, ∏ j, if i<j ∧ σ j<σ i then (-1:ℤ) else 1 := by
         apply prod_congr rfl; intro i _
         rw [←Finset.prod_ite_mem_eq (Ioi i)]
         exact prod_congr rfl fun j _ => localSign i j
       _ = _ := by
         rw [←Fintype.prod_prod_type' (fun (i j : Fin N) => if i<j ∧ σ j<σ i then (-1:ℤ) else 1)]
         simp [inversions,Finset.prod_ite]

theorem inversion_identity (σ : Perm (Fin N)) :
    (σ.sign:ℤ)*(∑ F ∈ (inversions σ).powerset, (-2:ℤ)^F.card) = 1 := by
  have h := Finset.prod_one_add (f:=fun _ : Edge N => (-2:ℤ)) (inversions σ)
  simp only [prod_const] at h
  rw [← h,sign_inv_count]
  norm_num [←mul_pow]

variable {R : Type*} [CommRing R]
def term (A : Matrix (Fin N) (Fin N) R) (σ : Perm (Fin N)) := ∏ i, A i (σ i)
def signedSum (A : Matrix (Fin N) (Fin N) R) (p : Perm (Fin N) → Prop) [DecidablePred p] :=
  ∑ σ : Perm (Fin N), if p σ then ((σ.sign:ℤ):R)*term A σ else 0

theorem expansion (A : Matrix (Fin N) (Fin N) R) :
    A.permanent = ∑ F : Finset (Edge N), (-2:R)^F.card * signedSum A (fun σ => F ⊆ inversions σ) := by
  classical
  rw [← A.permanent_transpose,Matrix.permanent]
  simp only [Matrix.transpose_apply,signedSum,Finset.mul_sum]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun σ _ => ?_
  have h : ((σ.sign:ℤ):R)*(∑ F ∈ (inversions σ).powerset, (-2:R)^F.card) = 1 := by
    simpa only [Int.cast_mul,Int.cast_sum,Int.cast_pow,Int.cast_neg,Int.cast_ofNat,Int.cast_one] using congrArg (fun z : ℤ => (z:R)) (inversion_identity σ)
  calc _ = (((σ.sign:ℤ):R)*(∑ F ∈ (inversions σ).powerset, (-2:R)^F.card))*term A σ := by rw [h,one_mul]; rfl
       _ = ∑ F : Finset (Edge N), if F ⊆ inversions σ then (-2:R)^F.card*(((σ.sign:ℤ):R)*term A σ) else 0 := by
         rw [mul_comm (((σ.sign:ℤ):R)),mul_assoc,Finset.sum_mul]
         rw [← Finset.sum_ite_mem_eq]
         simp only [Finset.mem_powerset]
       _ = _ := by apply sum_congr rfl; intro F _; split_ifs <;> simp

theorem truncation (A : Matrix (Fin N) (Fin N) (ZMod (2^k))) :
    A.permanent = ∑ F : Finset (Edge N) with F.card < k,
      (-2:ZMod (2^k))^F.card*signedSum A (fun σ => F ⊆ inversions σ) := by
  rw [expansion,Finset.sum_filter]
  apply sum_congr rfl
  intro F _
  split_ifs with h
  · rfl
  · have h2 : (2:ZMod (2^k))^k=0 := by exact_mod_cast (ZMod.natCast_self (2^k))
    have hneg : (-2:ZMod (2^k))^k=0 := by rw [neg_pow, h2,mul_zero]
    rw [←Nat.sub_add_cancel (Nat.le_of_not_gt h),pow_add,hneg,mul_zero,zero_mul]

end PermanentMod
