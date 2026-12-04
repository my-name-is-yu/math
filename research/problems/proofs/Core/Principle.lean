import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Permanent
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

namespace MarkedSign
open Finset Equiv
variable {X E R : Type*} [Fintype E] [DecidableEq E] [CommRing R]

def pin (s : Finset X) (events : X → Finset E) (w : X → R) (F : Finset E) : R :=
  ∑ x ∈ s, if F ⊆ events x then (-1:R)^(events x).card * w x else 0

def layer (s : Finset X) (events : X → Finset E) (w : X → R) (t : ℕ) : R :=
  ∑ F : Finset E with F.card = t, pin s events w F

omit [Fintype E] [DecidableEq E] in
theorem subset_sign (S : Finset E) :
    (-1:R)^S.card * (∑ F ∈ S.powerset, (-2:R)^F.card) = 1 := by
  have h := Finset.prod_one_add (f := fun _ : E => (-2:R)) S
  simp only [prod_const] at h
  rw [←h]
  norm_num [←mul_pow]

theorem expansion (s : Finset X) (ev : X → Finset E) (w : X → R) :
    ∑ x ∈ s, w x = ∑ F : Finset E, (-2:R)^F.card * pin s ev w F := by
  classical
  simp only [pin,Finset.mul_sum]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun x _ => ?_
  calc
    w x = ((-1:R)^(ev x).card * (∑ F ∈ (ev x).powerset, (-2:R)^F.card)) * w x := by
      rw [subset_sign,one_mul]
    _ = ∑ F : Finset E, if F ⊆ ev x then (-2:R)^F.card*((-1:R)^(ev x).card*w x) else 0 := by
      rw [mul_comm ((-1:R)^(ev x).card),mul_assoc,Finset.sum_mul,←Finset.sum_ite_mem_eq]
      simp only [mem_powerset]
    _ = _ := by apply sum_congr rfl; intro F _; split_ifs <;> simp

theorem grouped (s : Finset X) (ev : X → Finset E) (w : X → R) :
    ∑ x ∈ s, w x = ∑ t ∈ range (Fintype.card E+1), (-2:R)^t * layer s ev w t := by
  rw [expansion s ev w]
  symm
  calc
    _ = ∑ t ∈ range (Fintype.card E+1), ∑ F : Finset E with F.card=t,
        (-2:R)^F.card*pin s ev w F := by
      apply sum_congr rfl
      intro t _
      rw [layer,Finset.mul_sum]
      apply sum_congr rfl
      intro F hF
      rw [(mem_filter.mp hF).2]
    _ = _ := sum_fiberwise_of_maps_to (g := fun F : Finset E => F.card)
      (fun F _ => mem_range.mpr (Nat.lt_succ_of_le F.card_le_univ)) _

theorem truncation (k : ℕ) (s : Finset X) (ev : X → Finset E) (w : X → ZMod (2^k)) :
    ∑ x ∈ s, w x = ∑ t ∈ range k, (-2:ZMod (2^k))^t * layer s ev w t := by
  classical
  rw [grouped s ev w]
  apply sum_congr_of_eq_on_inter <;> intro t ht hnot
  · simp only [mem_range,not_lt] at ht hnot
    have h2 : (2:ZMod (2^k))^k=0 := by exact_mod_cast (ZMod.natCast_self (2^k))
    have hn : (-2:ZMod (2^k))^k=0 := by rw [neg_pow,h2,mul_zero]
    rw [←Nat.sub_add_cancel hnot,pow_add,hn,mul_zero,zero_mul]
  · simp only [mem_range,not_lt] at ht hnot
    have emp : (univ.filter (fun F : Finset E => F.card=t)) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro F h
      have he := (mem_filter.mp h).2
      have := F.card_le_univ
      omega
    simp [layer,emp]
  · rfl

/-- Event-dependent perturbations, including roots of unity in a quotient ring. -/
def fixed (s : Finset X) (ev : X → Finset E) (signedWeight : X → R) (F : Finset E) : R :=
  ∑ x ∈ s, if F ⊆ ev x then signedWeight x else 0

theorem perturb (s : Finset X) (ev : X → Finset E) (h : E → R) (w easy : X → R)
    (recover : ∀ x ∈ s, (∏ i ∈ ev x, (1+h i)) * easy x = w x) :
    ∑ x ∈ s, w x = ∑ F : Finset E, (∏ i ∈ F, h i) * fixed s ev easy F := by
  classical
  simp only [fixed,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply sum_congr rfl
  intro x hx
  rw [←recover x hx,Finset.prod_one_add,Finset.sum_mul,←Finset.sum_ite_mem_eq]
  apply sum_congr rfl
  intro F _
  by_cases hF : F ⊆ ev x <;> simp [hF]

theorem perturb_truncated (s : Finset X) (ev : X → Finset E) (h : E → R) (w easy : X → R)
    (recover : ∀ x ∈ s, (∏ i ∈ ev x, (1+h i)) * easy x = w x)
    (T : ℕ) (vanish : ∀ F : Finset E, T ≤ F.card → (∏ i ∈ F,h i)=0) :
    ∑ x ∈ s, w x = ∑ F : Finset E with F.card < T, (∏ i ∈ F,h i) * fixed s ev easy F := by
  rw [perturb s ev h w easy recover,Finset.sum_filter]
  apply sum_congr rfl
  intro F _
  by_cases hF : F.card < T
  · simp [hF]
  · simp [hF,vanish F (Nat.le_of_not_gt hF)]

section Permutations
variable {n : ℕ}
abbrev edges (n : ℕ) := Fin n × Fin n
def invs (σ : Perm (Fin n)) : Finset (edges n) := univ.filter (fun p => p.1<p.2 ∧ σ p.2<σ p.1)

-- The conversion of the Mathlib sign follows PermanentInversions.lean (B).
theorem sign_eq (σ : Perm (Fin n)) :
    (σ.sign : ℤ) = (-1:ℤ)^(invs σ).card := by
  rw [σ.sign_eq_prod_prod_Ioi]
  simp only [Units.coe_prod]
  have localSign (i j : Fin n) :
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
         rw [←Fintype.prod_prod_type' (fun (i j : Fin n) => if i<j ∧ σ j<σ i then (-1:ℤ) else 1)]
         simp [invs,Finset.prod_ite]

def permTerm (A : Matrix (Fin n) (Fin n) R) (σ : Perm (Fin n)) := ∏ i, A (σ i) i

theorem permanent_layers (A : Matrix (Fin n) (Fin n) R) :
    A.permanent = ∑ t ∈ range (Fintype.card (edges n)+1), (-2:R)^t * layer univ invs (permTerm A) t :=
  grouped _ _ _

theorem permanent_mod (k : ℕ) (A : Matrix (Fin n) (Fin n) (ZMod (2^k))) :
    A.permanent = ∑ t ∈ range k, (-2:ZMod (2^k))^t * layer univ invs (permTerm A) t :=
  truncation _ _ _ _

theorem layer_zero (s : Finset X) (ev : X → Finset E) (w : X → R) :
    layer s ev w 0 = ∑ x ∈ s, (-1:R)^(ev x).card * w x := by
  classical
  have h : (univ.filter (fun F : Finset E => F.card=0)) = {∅} := by
    ext F; simp
  rw [layer,h,sum_singleton]
  simp [pin]

theorem determinant_zero_layer (A : Matrix (Fin n) (Fin n) R) :
    layer univ invs (permTerm A) 0 = A.det := by
  rw [layer_zero, Matrix.det_apply']
  apply sum_congr rfl
  intro σ _
  rw [sign_eq]
  simp [permTerm]
end Permutations

section Hafnian
variable {n : ℕ}
def matchings (n : ℕ) : Finset (Finset (edges n)) :=
  ((univ : Finset (edges n)).filter (fun e => e.1 < e.2)).powerset.filter fun M =>
    ∀ i : Fin n, (M.filter (fun e => e.1=i ∨ e.2=i)).card=1
def crosses (M : Finset (edges n)) :=
  (M ×ˢ M).filter fun p => p.1.1<p.2.1 ∧ p.2.1<p.1.2 ∧ p.1.2<p.2.2
def matchingTerm (A : Matrix (Fin n) (Fin n) R) (M : Finset (edges n)) := ∏ e ∈ M,A e.1 e.2
def haf (A : Matrix (Fin n) (Fin n) R) := ∑ M ∈ matchings n, matchingTerm A M
def chordPf (A : Matrix (Fin n) (Fin n) R) :=
  ∑ M ∈ matchings n, (-1:R)^(crosses M).card * matchingTerm A M
theorem hafnian_layers (A : Matrix (Fin n) (Fin n) R) :
    haf A = ∑ t ∈ range (Fintype.card (edges n × edges n)+1),
      (-2:R)^t * layer (matchings n) crosses (matchingTerm A) t := grouped _ _ _
theorem hafnian_mod (k : ℕ) (A : Matrix (Fin n) (Fin n) (ZMod (2^k))) :
    haf A = ∑ t ∈ range k, (-2:ZMod (2^k))^t * layer (matchings n) crosses (matchingTerm A) t :=
  truncation _ _ _ _
theorem pf_zero_layer (A : Matrix (Fin n) (Fin n) R) :
    layer (matchings n) crosses (matchingTerm A) 0 = chordPf A := layer_zero _ _ _
end Hafnian
end MarkedSign

#print axioms MarkedSign.grouped
#print axioms MarkedSign.truncation
#print axioms MarkedSign.permanent_layers
#print axioms MarkedSign.permanent_mod
#print axioms MarkedSign.determinant_zero_layer
#print axioms MarkedSign.hafnian_layers
#print axioms MarkedSign.hafnian_mod
#print axioms MarkedSign.pf_zero_layer

#print axioms MarkedSign.perturb
#print axioms MarkedSign.perturb_truncated
