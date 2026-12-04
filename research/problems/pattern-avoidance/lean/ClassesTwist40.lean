import ClassesCounting40
namespace PermanentMod.Event40.Schedule
open Equiv Finset
noncomputable section
open scoped Classical
variable {v m : ℕ} (s : Schedule v m)

abbrev Carrier := s.Slot ⊕ Fin 2
def cell : s.Carrier → ℕ | .inl p => s.time p | .inr _ => 8*m+4
def placedOff (r : Bool) (x : Fin v → Bool) : s.Carrier → ℕ
  | .inl p => s.off x (axis r (s.time p)) p
  | .inr j => j.val

def raw (r : Bool) (x : Fin v → Bool) (p : s.Carrier) :=
  axis r (s.cell p)*radix v + s.placedOff r x p

def bound (v m : ℕ) := (8*m+8)*radix v
def twistKey (a z B : ℕ) := if a%4<2 then z else 2*B-z

def tw (r : Bool) (x : Fin v → Bool) (p : s.Carrier) :=
  twistKey (axis r (s.cell p)) (s.raw r x p) (bound v m)

private theorem cell_bound (p : s.Carrier) : s.cell p ≤ 8*m+4 := by
  rcases p with (⟨a,i⟩|g)|j
  · have := s.bounded a; have := s.span a; have hi := i.isLt
    change 8*s.first a+i.val ≤ _; unfold len at hi; omega
  · change g.val ≤ _; have := g.isLt; omega
  · rfl

private theorem off_bound (r x) (p : s.Carrier) : s.placedOff r x p<radix v := by
  rcases p with p|j
  · exact s.off_lt ..
  · change j.val<8*v+8; have := j.isLt; omega

private theorem raw_bound (r x) (p : s.Carrier) : s.raw r x p<bound v m := by
  have c := s.cell_bound p
  have off := s.off_bound r x p
  have a : axis r (s.cell p)+1 ≤ 8*m+8 := by cases r <;> dsimp [axis,rowAxis,colAxis] <;> omega
  have z := Nat.mul_le_mul_right (radix v) a
  rw [Nat.add_mul,one_mul] at z
  unfold raw bound; omega

theorem raw_before (r x) (p q : s.Carrier) (h : axis r (s.cell p)<axis r (s.cell q)) :
    s.raw r x p<s.raw r x q := by
  have := s.off_bound r x p
  have z := Nat.mul_le_mul_right (radix v) (show axis r (s.cell p)+1≤axis r (s.cell q) from h)
  rw [Nat.add_mul,one_mul] at z
  unfold raw; omega

theorem tw_earlier (r x) (p q : s.Carrier) (ab : axis r (s.cell p)<axis r (s.cell q)) :
    (s.tw r x p<s.tw r x q ↔ axis r (s.cell p)%4<2) ∧ s.tw r x p≠s.tw r x q := by
  have := s.raw_before r x p q ab
  have := s.raw_bound r x p
  have := s.raw_bound r x q
  unfold tw twistKey; split_ifs <;> omega

theorem tw_same (r x) (p q : s.Carrier) (ab : axis r (s.cell p)=axis r (s.cell q)) :
    (s.tw r x p<s.tw r x q ↔
      if axis r (s.cell p)%4<2 then s.raw r x p<s.raw r x q else s.raw r x q<s.raw r x p) ∧
    (s.tw r x p=s.tw r x q ↔ s.raw r x p=s.raw r x q) := by
  have := s.raw_bound r x p
  have := s.raw_bound r x q
  unfold tw twistKey; rw [←ab]; split_ifs <;> omega

def move' (r : Bool) (x : Fin v → Bool) : Perm s.Carrier := Equiv.sumCongr (s.shift r x) (Equiv.refl _)

private theorem move_axis (r x) (p : s.Carrier) :
    axis r (s.cell (s.move' r x p))=axis r (s.cell p) := by
  rcases p with (⟨a,i⟩|g)|j
  · cases h : x a <;> cases r <;> simp [move',shift,move,h,cell,time,axis] <;>
      dsimp [len,rowAxis,colAxis,cm,rm] <;> split_ifs <;> have := i.isLt <;> unfold len at * <;> omega
  · rfl
  · rfl

theorem tw_shift (r x) (p : s.Carrier) : s.tw r zeroBit (s.move' r x p)=s.tw r x p := by
  unfold tw; rw [s.move_axis]
  congr 1
  rcases p with p|j
  · exact s.coord_shift r x p
  · rfl

theorem slot_bound (p : s.Slot) : s.time p<8*m := by
  rcases p with ⟨a,i⟩|g
  · have := s.bounded a; have := s.span a; have hi := i.isLt
    change 8*s.first a+i.val < _; unfold len at hi; omega
  · exact g.isLt

theorem tw_injective (r : Bool) : Function.Injective (s.tw r zeroBit) := by
  intro p q h
  rcases lt_trichotomy (axis r (s.cell p)) (axis r (s.cell q)) with l|e|l
  · exact False.elim ((s.tw_earlier r zeroBit p q l).2 h)
  · have eq := (s.tw_same r zeroBit p q e).2.mp h
    rcases p with p|i <;> rcases q with q|j
    · exact congrArg Sum.inl (s.coord_injective r eq)
    · have := s.slot_bound p; cases r <;> dsimp [axis,rowAxis,colAxis,cell] at e <;> omega
    · have := s.slot_bound q; cases r <;> dsimp [axis,rowAxis,colAxis,cell] at e <;> omega
    · have z : i.val=j.val := Nat.add_left_cancel eq; exact congrArg Sum.inr (Fin.ext z)
  · exact False.elim ((s.tw_earlier r zeroBit q p l).2 h.symm)

abbrev nTw := Fintype.card s.Carrier
def orderTw (r : Bool) := (sorted _ (s.tw_injective r)).val
def placedTw (r x) := (s.move' r x).trans (s.orderTw r)

theorem placed_lt (r x) (p q : s.Carrier) :
    s.placedTw r x p<s.placedTw r x q ↔ s.tw r x p<s.tw r x q := by
  change s.orderTw r _<s.orderTw r _ ↔ _
  unfold orderTw; rw [(sorted _ (s.tw_injective r)).property,s.tw_shift,s.tw_shift]

def spiralPerm (x : Fin v → Bool) : Perm (Fin s.nTw) := (s.placedTw true x).symm.trans (s.placedTw false x)
theorem outputTw (x p) : s.spiralPerm x (s.placedTw true x p)=s.placedTw false x p := by simp [spiralPerm]

end
end PermanentMod.Event40.Schedule
