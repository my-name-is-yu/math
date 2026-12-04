import ClassesOrder40
import OrderStair38
import Mathlib.Logic.Equiv.Fin.Basic
namespace PermanentMod.Event40.Schedule
open Equiv Finset
noncomputable section
variable {v m : ℕ} (s : Schedule v m)

def sorted {α : Type*} [Fintype α] (f : α → ℕ) (inj : Function.Injective f) :
    {e : α ≃ Fin (Fintype.card α) // ∀ i j, e i < e j ↔ f i < f j} := by
  classical
  let t := univ.image f
  let e : α → t := fun a => ⟨f a, mem_image.mpr ⟨a,mem_univ _,rfl⟩⟩
  have bij : Function.Bijective e := by
    constructor
    · intro a b h; exact inj (congrArg Subtype.val h)
    · intro x
      obtain ⟨a,_,ha⟩ := mem_image.mp x.property
      exact ⟨a,Subtype.ext ha⟩
  let ord := t.orderIsoOfFin (by simpa [t] using (card_image_of_injective univ inj) :
    t.card=Fintype.card α)
  exact ⟨(Equiv.ofBijective e bij).trans ord.symm.toEquiv,fun i j => ord.symm.lt_iff_lt⟩

abbrev size := Fintype.card s.Slot
def numbering (r : Bool) : s.Slot ≃ Fin s.size :=
  (sorted _ (s.coord_injective r)).val

theorem numbering_lt (r) (i j : s.Slot) :
    s.numbering r i < s.numbering r j ↔ s.coord zeroBit (axis r) i < s.coord zeroBit (axis r) j :=
  (sorted _ (s.coord_injective r)).property i j

def baseline : Perm (Fin s.size) := (s.numbering true).symm.trans (s.numbering false)
def body (x : Fin v → Bool) : Perm (Fin s.size) :=
  ((s.numbering true).permCongr (s.flip x)).trans s.baseline

private theorem body_at (x) (i) : s.body x (s.numbering true i) = s.numbering false (s.flip x i) := by
  simp [body,baseline]
private theorem body_arc (x) (p) :
    s.body x (s.numbering true (s.shift true x p)) = s.numbering false (s.shift false x p) := by
  rw [s.body_at]; simp only [flip,Equiv.trans_apply]; have h : s.shift true x (s.shift true x p)=p := s.move_twice true x p; rw [h]

def placedRow (x) := (s.shift true x).trans (s.numbering true)

def crosses {n} (p : Perm (Fin n)) (i j : Fin n) :=
  (i < j ∧ p j < p i) ∨ (j < i ∧ p i < p j)

private theorem cross_arc (x) (i j) :
    crosses (s.body x) (s.placedRow x i) (s.placedRow x j) ↔ s.inv x i j := by
  simp only [crosses,placedRow,Equiv.trans_apply,s.body_arc,s.numbering_lt,s.coord_shift]
  rfl

def noTriangle {n} (p : Perm (Fin n)) := ¬∃ i j k,crosses p i j ∧ crosses p j k ∧ crosses p i k

private theorem triangle_body (x) : noTriangle (s.body x) ↔ s.clear x := by
  constructor
  · rintro ok ⟨i,j,k,h1,h2,h3⟩
    exact ok ⟨_,_,_,(s.cross_arc x i j).mpr h1,(s.cross_arc x j k).mpr h2,(s.cross_arc x i k).mpr h3⟩
  · rintro ok ⟨i,j,k,h1,h2,h3⟩
    obtain ⟨a,rfl⟩ := (s.placedRow x).surjective i
    obtain ⟨b,rfl⟩ := (s.placedRow x).surjective j
    obtain ⟨c,rfl⟩ := (s.placedRow x).surjective k
    exact ok ⟨a,b,c,(s.cross_arc ..).mp h1,(s.cross_arc ..).mp h2,(s.cross_arc ..).mp h3⟩

def padPerm {n} (p : Perm (Fin n)) (u : Perm (Fin 2)) : Perm (Fin (n+2)) :=
  finSumFinEquiv.permCongr (Equiv.sumCongr p u)

private theorem padAt {n} (p : Perm (Fin n)) (u : Perm (Fin 2)) (i : Fin n ⊕ Fin 2) :
    padPerm p u (finSumFinEquiv i) = finSumFinEquiv ((Equiv.sumCongr p u) i) := by
  simp [padPerm]

private theorem crossesLeft {n} (p : Perm (Fin n)) (u : Perm (Fin 2)) (i j : Fin n) :
    crosses (padPerm p u) (finSumFinEquiv (.inl i)) (finSumFinEquiv (.inl j)) ↔ crosses p i j := by
  unfold crosses; simp only [padAt]; rfl
private theorem crossesMix {n} (p : Perm (Fin n)) (u : Perm (Fin 2)) (i : Fin n) (j : Fin 2) :
    ¬crosses (padPerm p u) (finSumFinEquiv (.inl i)) (finSumFinEquiv (.inr j)) := by
  unfold crosses; simp only [padAt]
  change ¬(i.val < n+j.val ∧ n+(u j).val < (p i).val ∨ n+j.val < i.val ∧ (p i).val < n+(u j).val)
  have := i.isLt; have := (p i).isLt; omega
private theorem cross_symm {n} (p : Perm (Fin n)) (i j) : crosses p i j ↔ crosses p j i := or_comm

private theorem triangle_pad {n} (p : Perm (Fin n)) (u : Perm (Fin 2)) :
    noTriangle (padPerm p u) ↔ noTriangle p := by
  constructor
  · rintro ok ⟨i,j,k,h1,h2,h3⟩
    exact ok ⟨_,_,_,(crossesLeft p u i j).mpr h1,(crossesLeft p u j k).mpr h2,
      (crossesLeft p u i k).mpr h3⟩
  · rintro ok ⟨i,j,k,h1,h2,h3⟩
    obtain ⟨a,rfl⟩ := finSumFinEquiv.surjective i
    obtain ⟨b,rfl⟩ := finSumFinEquiv.surjective j
    obtain ⟨c,rfl⟩ := finSumFinEquiv.surjective k
    rcases a with a|a <;> rcases b with b|b <;> rcases c with c|c
    all_goals first
      | exact ok ⟨_,_,_,(crossesLeft ..).mp h1,(crossesLeft ..).mp h2,(crossesLeft ..).mp h3⟩
      | exact crossesMix _ _ _ _ h1
      | exact crossesMix _ _ _ _ h2
      | exact crossesMix _ _ _ _ h3
      | exact crossesMix _ _ _ _ ((cross_symm ..).mp h1)
      | exact crossesMix _ _ _ _ ((cross_symm ..).mp h2)
      | exact crossesMix _ _ _ _ ((cross_symm ..).mp h3)
      | skip
    have ne {i j : Fin 2} (h : crosses (padPerm p u) (finSumFinEquiv (.inr i)) (finSumFinEquiv (.inr j))) : i≠j := by
      rintro rfl; simp [crosses] at h
    have ab := ne h1; have bc := ne h2; have ac := ne h3
    omega

private theorem triangle_iff {n} (p : Perm (Fin n)) : noTriangle p ↔ Order38.free321 p := by
  constructor
  · rintro ok ⟨i,j,k,ij,jk,pk,pj⟩
    exact ok ⟨i,j,k,Or.inl ⟨ij,pj⟩,Or.inl ⟨jk,pk⟩,Or.inl ⟨lt_trans ij jk,lt_trans pk pj⟩⟩
  · rintro ok ⟨i,j,k,ij,jk,ik⟩
    rcases ij with a|a <;> rcases jk with b|b <;> rcases ik with c|c
    all_goals first
      | exact ok ⟨i,j,k,by omega,by omega,by omega,by omega⟩
      | exact ok ⟨i,k,j,by omega,by omega,by omega,by omega⟩
      | exact ok ⟨j,i,k,by omega,by omega,by omega,by omega⟩
      | exact ok ⟨j,k,i,by omega,by omega,by omega,by omega⟩
      | exact ok ⟨k,i,j,by omega,by omega,by omega,by omega⟩
      | exact ok ⟨k,j,i,by omega,by omega,by omega,by omega⟩

def correction : Perm (Fin 2) := if s.baseline.sign=1 then 1 else Equiv.swap 0 1
def ordered (x) := padPerm (s.body x) s.correction

theorem free_iff (x : Fin v → Bool) : Order38.free321 (s.ordered x) ↔ s.independent x :=
  (triangle_iff _).symm.trans ((triangle_pad ..).trans ((s.triangle_body x).trans (s.clear_iff x)))

theorem positive (x : Fin v → Bool) : (s.ordered x).sign=1 := by
  unfold ordered padPerm body
  rw [Perm.sign_permCongr,Perm.sign_sumCongr,Perm.sign_trans,Perm.sign_permCongr,s.sign_flip,mul_one]
  rcases Int.units_eq_one_or s.baseline.sign with h|h <;> simp [correction,h,Perm.sign_swap (by decide : (0:Fin 2)≠1)]

#print axioms free_iff
#print axioms positive
end
end PermanentMod.Event40.Schedule
