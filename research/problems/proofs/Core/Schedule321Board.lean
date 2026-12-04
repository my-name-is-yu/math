import Core.AvoidanceClasses
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Data.Fintype.Sort

namespace Schedule321
open Equiv Finset
noncomputable section
open Classical

/-- Vertex indices are heights. An event with no edge allows a private isolated bar. -/
structure Data (n m : ℕ) where
  first : Fin n → Fin m
  last : Fin n → Fin m
  interval : ∀ v, first v ≤ last v
  edge : Fin m → Option (Fin n × Fin n)
  visible : ∀ e u v, edge e = some (u,v) →
    u < v ∧ first u ≤ e ∧ e ≤ last u ∧ first v ≤ e ∧ e ≤ last v ∧
    ∀ z, u < z → z < v → ¬ (first z ≤ e ∧ e ≤ last z)

variable {n m : ℕ}
def Independent (D : Data n m) (x : Fin n → Bool) :=
  ∀ e u v, D.edge e = some (u,v) → ¬(x u = true ∧ x v = true)

def half (D : Data n m) (v : Fin n) := 4*((D.last v).val - (D.first v).val) + 3
abbrev Wire (D : Data n m) := (v : Fin n) × Fin (2 * half D v + 1)
abbrev Token (D : Data n m) := Wire D ⊕ (Fin (8*m-1) ⊕ Bool)
abbrev sz (D : Data n m) := Fintype.card (Token D)

/-- Cyclic row order: 0, 1, 3, ..., 2q-1, 2q, 2q-2, ..., 2. -/
def indexCell (q j : ℕ) := if j=0 then 0 else if j≤q then 2*j-1 else 2*(2*q+1-j)

def axis (col : Bool) (t : ℕ) := t + if t%2=col.toNat then 0 else 1

def pack (n m s lane t : ℕ) := (s*(5*(n+2))+lane)*(8*m+3)+t
def sample (s : ℕ) : Prop := s%8=3 ∨ s%8=4
instance (s : ℕ) : Decidable (sample s) := by unfold sample; infer_instance

def eventAt (D : Data n m) (s : ℕ) := if h : s/8<m then D.edge ⟨s/8,h⟩ else none
def lane (D : Data n m) (s : ℕ) (v : Fin n) (flag : Prop) [Decidable flag] : ℕ :=
  match eventAt D s with
  | some (u,w) => if sample s ∧ flag then
      if v=w then 5*u.val+1 else if v=u then 5*u.val+2 else 5*v.val
    else 5*v.val
  | none => 5*v.val

def slot (D : Data n m) (c : Bool) : Token D → ℕ
  | .inr (.inr b) => pack n m (8*m+1) 0 b.toNat
  | .inr (.inl t) => pack n m (axis c t.val) (5*n+4) t.val
  | .inl ⟨v,j⟩ =>
    let t := 8*(D.first v).val + indexCell (half D v) j.val
    pack n m (axis c t) (lane D (axis c t) v (t%2=0)) t

@[instance_reducible] def rankOrder {α : Type} [Fintype α] (key : α → ℕ) : LinearOrder α := by
  let tie := Fintype.equivFin α
  let f := fun i => key i * (Fintype.card α + 1) + (tie i).val
  have inj : Function.Injective f := by
    intro i j h
    change key i * _ + (tie i).val = key j * _ + (tie j).val at h
    have hi := (tie i).isLt
    have hj := (tie j).isLt
    have z := congrArg (· % (Fintype.card α + 1)) h
    simp only [Nat.add_mod, Nat.mul_mod_left, Nat.zero_add, Nat.mod_mod] at z
    apply tie.injective
    exact Fin.ext (by simpa [Nat.mod_eq_of_lt (show (tie i).val < Fintype.card α + 1 by omega),
      Nat.mod_eq_of_lt (show (tie j).val < Fintype.card α + 1 by omega)] using z)
  exact LinearOrder.lift' f inj

def ranks {α : Type} [Fintype α] (key : α → ℕ) : α ≃ Fin (Fintype.card α) := by
  letI := rankOrder key
  exact (monoEquivOfFin α rfl).symm.toEquiv

theorem ranks_lt {α : Type} [Fintype α] (key : α → ℕ) {i j} (lt : key i < key j) :
    ranks key i < ranks key j := by
  let := rankOrder key
  apply (monoEquivOfFin α rfl).symm.strictMono
  change key i * (Fintype.card α + 1) + _ < key j * (Fintype.card α + 1) + _
  have := ((Fintype.equivFin α) i).isLt
  have up' := Nat.mul_le_mul_right (Fintype.card α+1) (Nat.succ_le_of_lt lt)
  rw [Nat.succ_mul] at up'
  omega

def row (D : Data n m) := ranks (slot D false)
def rawCol (D : Data n m) := ranks (slot D true)
def pad (D : Data n m) : Perm (Token D) :=
  if Perm.sign ((row D).symm.trans (rawCol D))=1 then 1 else
    swap (.inr (.inr false)) (.inr (.inr true))
def col (D : Data n m) := (pad D).trans (rawCol D)
def turn (D : Data n m) (x : Fin n → Bool) : Perm (Token D) :=
  sumCongr (sigmaCongrRight fun v => if x v then Equiv.refl _ else finRotate _) (Equiv.refl _)
def perm (D : Data n m) (x : Fin n → Bool) : Perm (Fin (sz D)) :=
  ((row D).symm.trans (turn D x)).trans (col D)
def board (D : Data n m) : Matrix (Fin (sz D)) (Fin (sz D)) ℤ :=
  fun i j => if j=perm D (fun _ => true) i ∨ j=perm D (fun _ => false) i then 1 else 0
def av (D : Data n m) := AvoidanceClasses.avoids (@Fin.revPerm 3) (sz D)
def Target (D : Data n m) : Prop :=
  (∀ i j, board D i j=0 ∨ board D i j=1) ∧
  (∀ i, (univ.filter fun j => board D i j≠0).card≤2) ∧
  (∀ j, (univ.filter fun i => board D i j≠0).card≤2) ∧
  AvoidanceClasses.perC (av D) (board D) = (Nat.card {x // Independent D x} : ℤ) ∧
  AvoidanceClasses.detC (av D) (board D) = (Nat.card {x // Independent D x} : ℤ)
end
end Schedule321
