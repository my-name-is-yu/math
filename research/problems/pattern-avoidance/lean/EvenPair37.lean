import QDual19
import Mathlib.GroupTheory.Perm.Cycle.Type

namespace PermanentMod.EvenPair37
open Finset Matrix
noncomputable section
variable {n : ℕ}
abbrev Perm (n : ℕ) := Equiv.Perm (Fin n)
def invs (p : Perm n) := (inversionSet p).card
def evens (p : Perm n) := (p.cycleType.filter (fun k => k % 2 = 0)).card
def phase (a : ℤ) : ℤ := if a%2=0 then 1 else -1
def chi (p : Perm n) := phase (((invs p : ℤ) - evens p)/2)
def raw (A : Matrix (Fin n) (Fin n) ℤ) (p : Perm n) := ∏ i,A i (p i)
def layer (A : Matrix (Fin n) (Fin n) ℤ) (f : Perm n → ℕ) (t : ℕ) : ℤ :=
  ∑ p : Perm n,(p.sign:ℤ)*raw A p*((f p).choose t:ℕ)
def E (A : Matrix (Fin n) (Fin n) ℤ) (t : ℕ) := layer A evens t
def L (A : Matrix (Fin n) (Fin n) ℤ) (t : ℕ) := layer A invs t
def X (A : Matrix (Fin n) (Fin n) ℤ) : ℤ := ∑ p : Perm n,chi p*raw A p

def markedCycles (p : Perm n) (t : ℕ) : Finset (Finset (Perm n)) :=
  (p.cycleFactorsFinset.filter (fun c => c.support.card%2=0)).powersetCard t

theorem E_marked (A : Matrix (Fin n) (Fin n) ℤ) (t : ℕ) :
    E A t = ∑ p : Perm n,∑ _ ∈ markedCycles p t,(p.sign:ℤ)*raw A p := by
  classical
  unfold E layer
  apply sum_congr rfl
  intro p _
  have card : (p.cycleFactorsFinset.filter (fun c => c.support.card%2=0)).card=evens p := by
    simp only [evens,Equiv.Perm.cycleType_def,Finset.card,Finset.filter_val,
      Multiset.filter_map,Multiset.card_map,Function.comp_def]
  simp [markedCycles,Finset.card_powersetCard,card,mul_comm]

private theorem parity_card (m : Multiset ℕ) :
    (m.sum+m.card)%2 = (m.filter (fun k => k%2=0)).card%2 := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons a m ih =>
    by_cases h : a%2=0
    · simp [h] <;> omega
    · simp [h] <;> omega

private theorem power_mod (k : ℕ) : (-1:ℤˣ)^k=(-1:ℤˣ)^(k%2) := by
  conv_lhs => rw [show k=k%2+2*(k/2) by omega]
  rw [pow_add,pow_mul]; norm_num

theorem same_parity (p : Perm n) : invs p%2=evens p%2 := by
  have z := (mathlib_sign_inversions p).symm.trans p.sign_of_cycleType
  change (-1:ℤˣ)^(invs p)=_ at z
  rw [power_mod (invs p), power_mod (p.cycleType.sum+p.cycleType.card),parity_card] at z
  change (-1:ℤˣ)^(invs p%2)=(-1:ℤˣ)^(evens p%2) at z
  by_contra ne
  rcases (show invs p%2=0 ∨ invs p%2=1 by omega) with h|h <;>
    rcases (show evens p%2=0 ∨ evens p%2=1 by omega) with k|k <;> simp_all

theorem choose_bit (a : ℕ) : a.choose 2 % 2 = a/2%2 := by
  induction a using Nat.twoStepInduction with
  | zero => decide
  | one => decide
  | more a h _ =>
    simp only [Nat.choose_succ_succ,Nat.choose_one_right,Nat.choose_zero_right] at *
    change a.choose 2 %2=a/2%2 at h
    change (1+a+(a+a.choose 2))%2=(a+2)/2%2
    rw [show 1+a+(a+a.choose 2)=a.choose 2+1+2*a by omega, Nat.add_mul_mod_self_left,show (a+2)/2=a/2+1 by omega]
    exact Nat.ModEq.add_right 1 h

theorem phase_add (a b : ℤ) : phase (a+b)=phase a*phase b := by
  unfold phase; split_ifs <;> omega

theorem chi_inverse (p : Perm n) : chi p⁻¹=chi p := by
  simp [chi,invs,evens,inversionSet_card_inv,Equiv.Perm.cycleType_inv]

theorem chi_conj (p u : Perm n) :
    chi (u*p*u⁻¹)=chi p*phase (((invs (u*p*u⁻¹):ℤ)-invs p)/2) := by
  have eq : evens (u*p*u⁻¹)=evens p := by simp [evens,Equiv.Perm.cycleType_conj]
  have h := same_parity p
  have g := same_parity (u*p*u⁻¹)
  rw [eq] at g
  unfold chi; rw [eq,←phase_add]; congr 1; omega

theorem chi_add_stats {a b k : ℕ} (p : Perm a) (q : Perm b) (s : Perm k)
    (hi : invs s=invs p+invs q) (he : evens s=evens p+evens q) :
    chi s=chi p*chi q := by
  have h := same_parity p; have g := same_parity q
  unfold chi; rw [hi,he,←phase_add]; push_cast; congr 1; omega

theorem X_transpose (A : Matrix (Fin n) (Fin n) ℤ) : X A.transpose=X A := by
  unfold X
  refine Fintype.sum_bijective _ inv_involutive.bijective _ _ ?_
  intro p
  rw [chi_inverse]
  congr 1
  apply Fintype.prod_equiv p
  simp [Matrix.transpose_apply]

theorem sign_even (p : Perm n) (h : evens p%2=0) : p.sign=1 := by
  rw [mathlib_sign_inversions,show (inversionSet p).card=invs p from rfl,
      power_mod, same_parity,h,pow_zero]

private theorem point_four (p : Perm n) :
    (2*(p.sign:ℤ)*((evens p).choose 2:ℕ))%4 =
    (2*(p.sign:ℤ)*((invs p).choose 2:ℕ)+1-chi p)%4 := by
  have he := choose_bit (evens p); have hi := choose_bit (invs p)
  have hp := same_parity p
  unfold chi phase
  rcases Int.units_eq_one_or p.sign with z|z <;> rw [z] <;>
    split_ifs <;> push_cast <;> omega

theorem residual_four (A : Matrix (Fin n) (Fin n) ℤ) :
    2*E A 2 ≡ 2*L A 2 + A.permanent-X A [ZMOD 4] := by
  have perm : A.permanent=∑ p : Perm n,raw A p := by
    rw [←permanent_transpose A,Matrix.permanent]; rfl
  rw [perm]; unfold E L layer X
  simp only [mul_sum,←sum_add_distrib,←sum_sub_distrib]
  have addall (s : Finset (Perm n)) (f g : Perm n → ℤ)
      (h : ∀ x,f x ≡ g x [ZMOD 4]) : (∑ x∈s,f x) ≡ ∑ x∈s,g x [ZMOD 4] := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih => simpa only [sum_insert hi] using (h i).add ih
  apply addall univ
  intro p
  have h : (2*(p.sign:ℤ)*((evens p).choose 2:ℕ)) ≡
      2*(p.sign:ℤ)*((invs p).choose 2:ℕ)+1-chi p [ZMOD 4] := point_four p
  convert h.mul_right (raw A p) using 1 <;> ring

/-- Toggling the two cycle parities independently visits all four states. -/
theorem distinct_toggle (k : ℕ) :
    ((k+2).choose 2 + 2*(k+1).choose 2 + k.choose 2)%2=1 := by
  simp only [Nat.choose_succ_succ,Nat.choose_one_right,Nat.choose_zero_right]
  change (1+k+(k+k.choose 2)+2*(k+k.choose 2)+k.choose 2)%2=1
  omega

theorem same_toggle (a b : ℕ) :
    (a.choose 2 + b.choose 2 + b.choose 2 + a.choose 2)%2=0 := by omega

#print axioms E_marked
#print axioms choose_bit
#print axioms X_transpose
#print axioms sign_even
#print axioms residual_four
#print axioms same_parity
#print axioms chi_inverse
#print axioms chi_conj
#print axioms chi_add_stats
#print axioms distinct_toggle
#print axioms same_toggle
end
end PermanentMod.EvenPair37
