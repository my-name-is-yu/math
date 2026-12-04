import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.LinearAlgebra.Matrix.Permanent
import Mathlib.Tactic
namespace IntercyclicPin
open Finset Equiv Polynomial
noncomputable section
variable {R : Type*} [CommRing R] {n : ℕ}
abbrev Sq (R : Type*) (n : ℕ) := Matrix (Fin n) (Fin n) R
def sw (p : Perm (Fin n)) (i : Fin n) := univ.filter (fun r => i<r ∧ p r<p i)
def countInv (p : Perm (Fin n)) := ∑ i,(sw p i).card
def twist (A : Sq R n) (i j r c : Fin n) : R[X] :=
  if r=i ∧ c≠j then 0 else C (A r c) * (if i<r ∧ c<j then 1+X else 1)
def term {T : Type*} [CommRing T] (A : Sq T n) (p : Perm (Fin n)) := ∏ r,A r (p r)

theorem pin_product (A : Sq R n) (i j : Fin n) (p : Perm (Fin n)) :
    term (twist A i j) p =
      if p i=j then C (term A p)*(1+X)^(sw p i).card else 0 := by
  classical
  by_cases h : p i=j
  · subst j
    have clean (r : Fin n) : ¬(r=i ∧ p r ≠ p i) := by rintro ⟨rfl,hh⟩; exact hh rfl
    simp only [term,twist,clean,if_false,prod_mul_distrib,map_prod,if_true]
    congr 1
    rw [←prod_filter]; simp [sw]
  · rw [if_neg h]; apply prod_eq_zero (mem_univ i); simp [twist,h]

/-- A first-order coefficient at each row/column pin multiplies every
permutation monomial by its own inversion count, for arbitrary weights. -/
theorem pin_multiplier (A : Sq R n) (w : Perm (Fin n) → R) :
    (∑ i, ∑ j, (∑ p : Perm (Fin n), C (w p)*term (twist A i j) p).coeff 1)
      = ∑ p : Perm (Fin n), w p*(countInv p:R)*term A p := by
  classical
  simp_rw [finsetSum_coeff,coeff_C_mul,pin_product]
  have cf (p : Perm (Fin n)) (i j : Fin n) :
      (if p i=j then C (term A p)*(1+X)^(sw p i).card else (0:R[X])).coeff 1 =
      if p i=j then term A p*((sw p i).card:R) else 0 := by
    split <;> simp [coeff_one_add_X_pow]
  simp_rw [cf,mul_ite,mul_zero]
  conv_lhs => enter [2,i]; rw [sum_comm]
  rw [sum_comm]
  apply sum_congr rfl; intro p _
  simp [countInv,Finset.mul_sum,Finset.sum_mul]
  apply sum_congr rfl; intro i _; ring
end
end IntercyclicPin
