import Groundwork.Net.Net
import StepMachines.Math.Pull
import Mathlib.Data.Nat.Log

/-! Signed partition functions, in normal form with one local product per vertex
and one per occupied unordered pair. An absent edge has weight one. -/
namespace WeightedCSP

open Finset Groundwork

structure Instance (v n : ℕ) where
  adjacent : Fin v → Fin v → Bool
  symm : ∀ a b, adjacent a b = adjacent b a
  unary : Fin v → Fin n → ℤ
  table : Fin v → Fin v → Fin n → Fin n → ℤ

namespace Instance

variable {v n : ℕ} (I : Instance v n)

def DegreeLE (d : ℕ) : Prop :=
  ∀ a, ((univ.erase a).filter fun b => I.adjacent a b).card ≤ d

def BitsLE (w : ℕ) : Prop :=
  (∀ a x, |I.unary a x| ≤ (2 : ℤ)^w) ∧
  (∀ a b x y, |I.table a b x y| ≤ (2 : ℤ)^w)

def value : ℤ :=
  ∑ z : Fin v → Fin n, (∏ a, I.unary a (z a)) *
    ∏ p ∈ pairs (Fin v), if I.adjacent p.1 p.2 then
      I.table p.1 p.2 (z p.1) (z p.2) else 1

/-- Singleton labels suffice off the constraint graph. On an edge the lower
vertex transmits its own value; the upper vertex reads the whole table entry. -/
def network [NeZero n] : Network (Fin v) (Fin n) (Fin n) where
  S _ := univ
  W := I.unary
  Θ a b := if I.adjacent a b then univ else {0}
  c a b := if I.adjacent a b then Nat.clog 2 n else 0
  f a b x t := if I.adjacent a b then
    (if a < b then (if t = x then 1 else 0) else I.table b a t x) else 1

theorem interaction [NeZero n] {a b : Fin v} (hab : a < b) (x y : Fin n) :
    I.network.Ψ a b x y = if I.adjacent a b then I.table a b x y else 1 := by
  classical
  by_cases e : I.adjacent a b = true
  · simp [Network.Ψ, Network.lab, network, min_eq_left hab.le,
      max_eq_right hab.le, I.symm b a, e, hab, not_lt.mpr hab.le,
      ite_mul]
  · simp [Network.Ψ, Network.lab, network, min_eq_left hab.le,
      max_eq_right hab.le, I.symm b a, e]

theorem value_network [NeZero n] : I.network.value = I.value := by
  classical
  unfold Network.value value
  have hs : Fintype.piFinset I.network.S = univ := by ext z; simp [network]
  rw [hs]
  refine sum_congr rfl fun z _ => congrArg (_ * ·) ?_
  refine prod_congr rfl fun p hp => ?_
  exact I.interaction (by simpa [pairs] using hp) _ _

theorem network_sized [NeZero n] {d w : ℕ} (hd : I.DegreeLE d) (hw : I.BitsLE w) :
    I.network.Sized ((d+1) * Nat.clog 2 n) w := by
  classical
  have one_le : (1 : ℤ) ≤ 2^w := one_le_pow₀ (by norm_num)
  constructor
  · constructor
    · intro a
      change (univ : Finset (Fin n)).card ≤ _
      simp only [card_univ, Fintype.card_fin]
      exact (Nat.le_pow_clog (by decide : 1 < 2) n).trans
        (Nat.pow_le_pow_right (by decide) (by nlinarith : Nat.clog 2 n ≤ (d+1)*Nat.clog 2 n))
    · intro a b; simp [network, I.symm a b]
    · intro a
      change (∑ b ∈ univ.erase a, if I.adjacent a b then Nat.clog 2 n else 0) ≤ _
      rw [← Finset.sum_filter]
      simp only [sum_const, nsmul_eq_mul]
      exact Nat.mul_le_mul_right _ ((hd a).trans (by omega))
    · intro a b _
      simp only [Network.lab, network]
      rw [show I.adjacent (min a b) (max a b) = I.adjacent a b by
        rcases le_total a b with h|h
        · simp [min_eq_left h, max_eq_right h]
        · simp [min_eq_right h, max_eq_left h, I.symm b a]]
      split <;> simp [Nat.le_pow_clog (by decide : 1 < 2) n]
  · exact hw.1
  · intro a b x t
    simp only [network]
    split
    · split
      · split <;> simp [one_le, (by positivity : (0 : ℤ) ≤ 2^w)]
      · exact hw.2 _ _ _ _
    · simpa using one_le
  · intro a b x y hn
    rcases lt_or_gt_of_ne hn with h|h
    · rw [I.interaction h]; split
      · exact hw.2 _ _ _ _
      · simpa using one_le
    · rw [Network.Ψ_comm, I.interaction h]; split
      · exact hw.2 _ _ _ _
      · simpa using one_le

theorem value_grouped [NeZero n] {g : ℕ} (group : Fin v → Fin g) :
    (I.network.merge group 0 0).value = I.value :=
  (I.network.value_merge group 0 0).trans I.value_network

theorem grouped_sized [NeZero n] {g d w m : ℕ} (group : Fin v → Fin g)
    (hd : I.DegreeLE d) (hw : I.BitsLE w)
    (hm : ∀ j, (univ.filter fun a => group a = j).card ≤ m) :
    (I.network.merge group 0 0).Sized (((d+1)*Nat.clog 2 n)*m) (w*(m+m*m)) :=
  I.network.merge_sized group 0 0 (I.network_sized hd hw) hm

end Instance

end WeightedCSP
