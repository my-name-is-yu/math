import ClassesSpiralMatrix40
namespace PermanentMod.Event40.Schedule
open Equiv Finset
noncomputable section
open scoped Classical
variable {v m : ℕ} (s : Schedule v m)

def avoids2143 {n : ℕ} (p : Perm (Fin n)) := ¬∃ i j k l,i<j ∧ j<k ∧ k<l ∧
  p j<p i ∧ p l<p k ∧ p i<p l

private theorem reverse_accept {n} (p : Perm (Fin n)) :
    avoids2143 (p.trans Fin.revPerm) ↔ avoids3412 p := by
  unfold avoids2143 avoids3412
  simp only [Equiv.trans_apply,Fin.revPerm_apply,Fin.rev_lt_rev]

private theorem padded_accept {n} (p : Perm (Fin n)) (u : Perm (Fin 2)) :
    avoids3412 (padPerm p u) ↔ avoids3412 p := by
  have lft (i : Fin n) : padPerm p u (Pad.left i)=Pad.left (p i) := by simp [padPerm,Pad.left]
  have rgt (i : Fin 2) : padPerm p u (Pad.right i)=Pad.right (u i) := by simp [padPerm,Pad.right]
  have cmp (i : Fin n) (j : Fin 2) : Pad.left i < Pad.right j := by
    change i.val<n+j.val; have := i.isLt; omega
  have small {i j : Fin n} : (Pad.left (k:=2) i<Pad.left j) ↔ i<j := Iff.rfl
  constructor
  · rintro ok ⟨i,j,k,l,h1,h2,h3,g1,g2,g3⟩
    apply ok; refine ⟨Pad.left i,Pad.left j,Pad.left k,Pad.left l,?_⟩
    simp only [lft,small]; exact ⟨h1,h2,h3,g1,g2,g3⟩
  · rintro ok ⟨i,j,k,l,ij,jk,kl,ab,cd,da⟩
    have classify (i : Fin (n+2)) : (∃ j : Fin n,i=Pad.left j) ∨ ∃ j : Fin 2,i=Pad.right j := by
      obtain ⟨a,rfl⟩ := finSumFinEquiv.surjective i
      rcases a with a|a
      · exact Or.inl ⟨a,rfl⟩
      · exact Or.inr ⟨a,rfl⟩
    rcases classify i with ⟨i,rfl⟩|⟨i,rfl⟩
    · rcases classify l with ⟨l,rfl⟩|⟨l,rfl⟩
      · rcases classify j with ⟨j,rfl⟩|⟨j,rfl⟩
        · rcases classify k with ⟨k,rfl⟩|⟨k,rfl⟩
          · simp only [lft,small] at *
            exact ok ⟨i,j,k,l,ij,jk,kl,ab,cd,da⟩
          · exact not_lt_of_gt (cmp l k) kl
        · exact not_lt_of_gt (cmp l j) (lt_trans jk kl)
      · rw [lft,rgt] at da; exact not_lt_of_gt (cmp (p i) (u l)) da
    · change n+i.val < j.val at ij
      have h1 : j.val<k.val := jk
      have h2 : k.val<l.val := kl
      have h3 := l.isLt
      omega

private def outer {n} (p : Perm (Fin n)) : Perm (Fin 2) :=
  if p.sign = (Fin.revPerm (n:=n+2)).sign then 1 else Equiv.swap 0 1

def final2143 (x : Fin v → Bool) : Perm (Fin (s.nTw+2)) :=
  (padPerm (s.spiralPerm x) (outer (s.spiralPerm zeroBit))).trans Fin.revPerm

theorem final_iff (x) : avoids2143 (s.final2143 x) ↔ s.independent x :=
  (reverse_accept _).trans ((padded_accept ..).trans (s.spiral_iff x))

theorem final_sign (x) : (s.final2143 x).sign=1 := by
  unfold final2143 padPerm
  rw [Perm.sign_trans,Perm.sign_permCongr,Perm.sign_sumCongr,s.spiral_common]
  rcases Int.units_eq_one_or (s.spiralPerm zeroBit).sign with h|h <;>
    rcases Int.units_eq_one_or (Fin.revPerm (n:=s.nTw+2)).sign with z|z <;>
    simp [outer,h,z,Perm.sign_swap (by decide : (0:Fin 2)≠1)]

private def columnChange {n} (u : Perm (Fin 2)) : Perm (Fin (n+2)) :=
  (padPerm (Fin.revPerm (n:=n)) (Fin.revPerm.trans u)).trans Fin.revPerm

private theorem factor {n} (p : Perm (Fin n)) (u : Perm (Fin 2)) :
    (padPerm p u).trans Fin.revPerm = (Pad.lift p 2).trans (columnChange u) := by
  apply Equiv.ext; intro i
  obtain ⟨a,rfl⟩ := finSumFinEquiv.surjective i
  cases a <;> simp [Pad.lift,padPerm,columnChange]

theorem final_injective : Function.Injective s.final2143 := by
  intro x y h; apply s.spiral_injective
  apply Equiv.ext; intro i
  have e := Equiv.congr_fun h (Pad.left (k:=2) i)
  simp only [final2143,factor,Equiv.trans_apply,Equiv.apply_eq_iff_eq,Pad.at_left] at e
  exact Fin.rev_inj.mp (Sum.inl.inj e)

theorem final_decode (p : Perm (Fin (s.nTw+2))) :
    Pad.union (s.final2143 zeroBit) (s.final2143 (fun _=>true)) p ↔ ∃ x,s.final2143 x=p := by
  let c : Perm (Fin (s.nTw+2)) := columnChange (outer (s.spiralPerm zeroBit))
  have eq (x) : s.final2143 x=(Pad.lift (s.spiralPerm x) 2).trans c := factor ..
  constructor
  · intro ok
    have h : Pad.union (Pad.lift (s.spiralPerm zeroBit) 2) (Pad.lift (s.spiralPerm (fun _=>true)) 2)
        (p.trans c.symm) := by
      intro i; have a := ok i; rw [eq,eq] at a
      rcases a with a|a
      · left; simp [a]
      · right; simp [a]
    obtain ⟨u,hu,he⟩ := (Pad.union_lift ..).mp h
    obtain ⟨x,rfl⟩ := (s.spiral_decode _).mp hu
    refine ⟨x,Equiv.ext fun i => ?_⟩
    rw [eq,he]; simp
  · rintro ⟨x,rfl⟩ i
    have hh := (s.spiral_decode _).mpr ⟨x,rfl⟩
    have h := (Pad.union_lift (k:=2) ..).mpr ⟨_,hh,rfl⟩ i
    rcases h with h|h
    · left; rw [eq,eq]; simp [h]
    · right; rw [eq,eq]; simp [h]

def matrix2143 := binaryUnion (s.final2143 zeroBit) (s.final2143 (fun _=>true))

theorem reduction2143 :
    SparseBinary s.matrix2143 ∧ perAvoid avoids2143 s.matrix2143=(s.count:ℤ) ∧
    detAvoid avoids2143 s.matrix2143=(s.count:ℤ) :=
  count_union _ _ _ _ _ s.final_injective s.final_decode s.final_iff s.final_sign
end
end PermanentMod.Event40.Schedule

namespace PermanentMod.Event40
theorem Bars.reduction2143 {v e w : ℕ} (b : Bars v e w) :
    SparseBinary b.schedule.matrix2143 ∧
    perAvoid Schedule.avoids2143 b.schedule.matrix2143=(b.count:ℤ) ∧
    detAvoid Schedule.avoids2143 b.schedule.matrix2143=(b.count:ℤ) := by
  simpa only [b.count_eq] using b.schedule.reduction2143

#print axioms Bars.reduction2143
end PermanentMod.Event40
