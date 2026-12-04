import Mathlib.GroupTheory.Perm.Fin
import Mathlib.LinearAlgebra.Matrix.Permanent
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.ZMod.Basic

namespace PermanentMod
open Finset
variable {N : ℕ}

def inversionSet (σ : Equiv.Perm (Fin N)) : Finset (Fin N × Fin N) :=
  univ.filter fun p => p.1 < p.2 ∧ σ p.2 < σ p.1

theorem mathlib_sign_inversions (σ : Equiv.Perm (Fin N)) :
    σ.sign = (-1 : ℤˣ) ^ (inversionSet σ).card := by
  classical
  rw [σ.sign_eq_prod_prod_Ioi, ← Finset.prod_const]
  unfold inversionSet
  rw [Finset.prod_filter, Fintype.prod_prod_type]
  apply Finset.prod_congr rfl
  intro i _
  rw [show Ioi i = univ.filter (i < ·) by ext; simp, Finset.prod_filter]
  apply Finset.prod_congr rfl
  intro j _
  by_cases h : i < j
  · have hne := σ.injective.ne (ne_of_lt h)
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · simp [h,hlt,not_lt_of_gt hlt]
    · simp [h,hgt,not_lt_of_gt hgt]
  · simp [h]

theorem sign_subset_identity (σ : Equiv.Perm (Fin N)) :
    (1 : ℤ) = (σ.sign : ℤ) * ∑ F ∈ (inversionSet σ).powerset, (-2 : ℤ)^F.card := by
  have h := Finset.prod_one_add (f := fun _ : Fin N × Fin N => (-2:ℤ)) (inversionSet σ)
  simp only [Finset.prod_const] at h
  rw [← h, mathlib_sign_inversions, Units.val_pow_eq_pow_val]
  norm_num
  rw [← mul_pow]
  simp

theorem discarded_dvd (k t : ℕ) (ht : k ≤ t) (z : ℤ) :
    (2:ℤ)^k ∣ (-2:ℤ)^t * z := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le ht
  use (-1:ℤ)^k * (-2:ℤ)^j * z
  rw [pow_add, show (-2:ℤ) = 2 * (-1) by decide, mul_pow]
  ring

variable {R : Type*} [CommRing R]

/-- The signed contribution before multiplying by the common layer coefficient. -/
def signedLayer (B : Matrix (Fin N) (Fin N) R) (t : ℕ) : R :=
  ∑ σ : Equiv.Perm (Fin N),
    ((σ.sign • ∏ i, B i (σ i)) * (((inversionSet σ).powersetCard t).card : R))

private theorem powerset_to_range (s : Finset (Fin N × Fin N)) (k : ℕ)
    (hz : ∀ t, k ≤ t → (-2:R)^t * ((s.powersetCard t).card : R) = 0) :
    (∑ F ∈ s.powerset, (-2:R)^F.card) =
      ∑ t ∈ range k, (-2:R)^t * ((s.powersetCard t).card : R) := by
  classical
  let f (t : ℕ) : R := (-2:R)^t * ((s.powersetCard t).card : R)
  rw [Finset.sum_powerset]
  have hin (t : ℕ) : (∑ F ∈ s.powersetCard t, (-2:R)^F.card) = f t := by
    trans ∑ _ ∈ s.powersetCard t, (-2:R)^t
    · exact sum_congr rfl (fun a ha => by rw [(mem_powersetCard.mp ha).2])
    · simp [f, nsmul_eq_mul, mul_comm]
  simp_rw [hin]
  let big := max (s.card+1) k
  calc _ = ∑ t ∈ range big, f t := by
          apply sum_subset (range_mono (le_max_left ..))
          intro j _ hj
          have hj' : s.card < j := by simp at hj; omega
          simp [f, Nat.choose_eq_zero_of_lt hj']
       _ = _ := by
          symm
          apply sum_subset (range_mono (le_max_right ..))
          intro j _ hj
          have hj' : k ≤ j := by simpa using hj
          exact hz j hj'

theorem truncated_powerset (s : Finset (Fin N × Fin N)) (k : ℕ) (hk : (2:R)^k=0) :
    (∑ F ∈ s.powerset, (-2:R)^F.card) =
      ∑ t ∈ range k, (-2:R)^t * ((s.powersetCard t).card : R) := by
  apply powerset_to_range
  intro t ht
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le ht
  rw [pow_add, neg_pow, hk]
  simp

private theorem permanent_eq_layers (B : Matrix (Fin N) (Fin N) R) (k : ℕ)
    (h : ∀ σ : Equiv.Perm (Fin N), ∀ t, k ≤ t →
      (-2:R)^t * (((inversionSet σ).powersetCard t).card : R) = 0) :
    B.permanent = ∑ t ∈ range k, (-2:R)^t * signedLayer B t := by
  classical
  rw [← Matrix.permanent_transpose B, Matrix.permanent]
  simp only [Matrix.transpose_apply, signedLayer, mul_sum]
  rw [Finset.sum_comm]
  apply sum_congr rfl
  intro σ _
  have hh := congrArg (Int.castRingHom R) (sign_subset_identity σ)
  simp only [map_one,map_mul,map_sum,map_pow,map_neg,map_ofNat] at hh
  rw [powerset_to_range _ k (h σ)] at hh
  calc _ = (1:R) * ∏ i, B i (σ i) := (one_mul _).symm
       _ = _ := by
         rw [hh, mul_assoc, sum_mul, mul_sum]
         apply sum_congr rfl
         intro t _
         simp only [Units.smul_def, zsmul_eq_mul]
         change (↑(σ.sign : ℤ) : R) * _ = _
         ring

theorem permanent_eq_truncated_layers (B : Matrix (Fin N) (Fin N) R)
    (k : ℕ) (hk : (2:R)^k=0) :
    B.permanent = ∑ t ∈ range k, (-2:R)^t * signedLayer B t := by
  apply permanent_eq_layers
  intro σ t ht
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le ht
  rw [pow_add, neg_pow, hk]
  simp

theorem permanent_eq_all_layers (B : Matrix (Fin N) (Fin N) R) :
    B.permanent = ∑ t ∈ range (N*N+1), (-2:R)^t * signedLayer B t := by
  apply permanent_eq_layers
  intro σ t ht
  have hcard : (inversionSet σ).card ≤ N*N := by
    simpa using (Finset.card_le_univ (inversionSet σ))
  simp [Nat.choose_eq_zero_of_lt (show (inversionSet σ).card < t by omega)]

end PermanentMod
#print axioms PermanentMod.mathlib_sign_inversions
#print axioms PermanentMod.sign_subset_identity
#print axioms PermanentMod.discarded_dvd

#print axioms PermanentMod.truncated_powerset
#print axioms PermanentMod.permanent_eq_truncated_layers

#print axioms PermanentMod.permanent_eq_all_layers
