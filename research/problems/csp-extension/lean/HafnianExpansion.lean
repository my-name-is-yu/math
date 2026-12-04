import HafnianStatement
import Mathlib.Data.ZMod.Basic

namespace HafnianMod
open Finset
variable {N : ℕ} {R : Type*} [CommRing R]
abbrev Collision (N : ℕ) := Edge N × Edge N
def cross (p : Collision N) := p.1.1 < p.2.1 ∧ p.2.1 < p.1.2 ∧ p.1.2 < p.2.2
instance (p : Collision N) : Decidable (cross p) := inferInstanceAs (Decidable (_ ∧ _))
def crossings (M : Finset (Edge N)) := (M ×ˢ M).filter cross
def sign (M : Finset (Edge N)) : R := (-1:R)^(crossings M).card
def signedLayer (A : Matrix (Vertex N) (Vertex N) R) (S : Finset (Vertex N))
    (F : Finset (Collision N)) :=
  ∑ M ∈ matchings S, if F ⊆ crossings M then sign M * mass A M else 0
def pfOn (A : Matrix (Vertex N) (Vertex N) R) (S : Finset (Vertex N)) := signedLayer A S ∅

theorem crossing_identity (M : Finset (Edge N)) :
    sign M * (∑ F ∈ (crossings M).powerset, (-2:R)^F.card) = 1 := by
  have h := Finset.prod_one_add (f:=fun _ : Collision N => (-2:R)) (crossings M)
  simp only [prod_const] at h
  rw [←h,sign]
  norm_num [←mul_pow]

theorem expansion (A : Matrix (Vertex N) (Vertex N) R) (S : Finset (Vertex N)) :
    hafOn A S = ∑ F : Finset (Collision N), (-2:R)^F.card * signedLayer A S F := by
  classical
  simp only [hafOn,signedLayer,Finset.mul_sum]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun M _ => ?_
  calc _ = (sign M * (∑ F ∈ (crossings M).powerset, (-2:R)^F.card))*mass A M := by
             rw [crossing_identity,one_mul]
       _ = ∑ F : Finset (Collision N), if F ⊆ crossings M then (-2:R)^F.card*(sign M*mass A M) else 0 := by
             rw [mul_comm (sign M),mul_assoc,Finset.sum_mul,← Finset.sum_ite_mem_eq]
             simp only [Finset.mem_powerset]
       _ = _ := by apply sum_congr rfl; intro F _; split_ifs <;> simp

theorem truncation (k : ℕ) (A : Matrix (Vertex N) (Vertex N) (ZMod (2^k)))
    (S : Finset (Vertex N)) :
    hafOn A S = ∑ F : Finset (Collision N) with F.card < k, (-2:ZMod (2^k))^F.card*signedLayer A S F := by
  rw [expansion,Finset.sum_filter]
  apply sum_congr rfl
  intro F _
  split_ifs with h
  · rfl
  · have h2 : (2:ZMod (2^k))^k=0 := by exact_mod_cast (ZMod.natCast_self (2^k))
    have hneg : (-2:ZMod (2^k))^k=0 := by rw [neg_pow,h2,mul_zero]
    rw [←Nat.sub_add_cancel (Nat.le_of_not_gt h),pow_add,hneg,mul_zero,zero_mul]

def fixedEdges (F : Finset (Collision N)) := F.image Prod.fst ∪ F.image Prod.snd
def ends (K : Finset (Edge N)) := K.image Prod.fst ∪ K.image Prod.snd
theorem ends_bound (K : Finset (Edge N)) : (ends K).card ≤ 2*K.card := by
  exact (card_union_le ..).trans (by have := card_image_le (f:=Prod.fst) (s:=K)
                                     have := card_image_le (f:=Prod.snd) (s:=K)
                                     omega)
theorem fixed_bound (F : Finset (Collision N)) : (fixedEdges F).card ≤ 2*F.card := by
  exact (card_union_le ..).trans (by have := card_image_le (f:=Prod.fst) (s:=F)
                                     have := card_image_le (f:=Prod.snd) (s:=F)
                                     omega)
theorem touched_bound (F : Finset (Collision N)) : (ends (fixedEdges F)).card ≤ 4*F.card := by
  have := ends_bound (fixedEdges F)
  have := fixed_bound F
  omega
end HafnianMod
