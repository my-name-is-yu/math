import ClassesReduction41
import Mathlib.GroupTheory.Perm.Fin
namespace PermanentMod.Frame41
open Equiv Event40
noncomputable section
open scoped Classical
variable {k n : ℕ}
/-- true puts the outside point before the inner positions on that axis. -/
def endGap (first : Bool) : Gap 1 := ⟨if first then 1 else 0,by cases first <;> decide⟩
def corner (rowFirst colFirst : Bool) : Frame 1 := ⟨endGap rowFirst,endGap colFirst,1⟩

private theorem diagonal (a : Bool) : (corner a a).fill (1:Perm (Fin n))=1 := by
  apply Equiv.ext; intro i; obtain ⟨j,rfl⟩ := ((endGap a).split n).surjective i
  cases j with
  | inl i => exact (corner a a).inner 1 i
  | inr i => exact (corner a a).outer 1 i

private theorem shift : (corner false true).fill (1:Perm (Fin n))=finRotate (n+1) := by
  apply Equiv.ext; intro i; obtain ⟨j,rfl⟩ := ((endGap false).split n).surjective i
  cases j with
  | inl i =>
    change (corner false true).fill (1:Perm (Fin n)) ((corner false true).row.inn i)=_
    rw [Frame.inner]; change _=finRotate (n+1) ⟨0+i.val,_⟩
    rw [finRotate_of_lt (by simpa using i.isLt)]; apply Fin.ext
    simp [corner,endGap,Gap.inn,Nat.add_comm]
  | inr j =>
    have e : j=0 := Subsingleton.elim _ _
    subst j
    change (corner false true).fill (1:Perm (Fin n)) ((corner false true).row.out n 0)=_
    rw [Frame.outer]; change _=finRotate (n+1) ⟨n+0,_⟩
    simpa [corner,endGap,Gap.out] using (finRotate_last' (n:=n)).symm

private theorem opposite : ((corner false true).fill (1:Perm (Fin n))).symm =
    (corner true false).fill (1:Perm (Fin n)) := by
  apply Equiv.ext; intro i; apply (((corner false true).fill (1:Perm (Fin n))).symm_apply_eq).mpr
  obtain ⟨j,rfl⟩ := ((endGap true).split n).surjective i
  cases j with
  | inl i =>
    change _=(corner false true).fill 1 ((corner true false).fill 1 ((corner true false).row.inn i))
    rw [Frame.inner]; exact ((corner false true).inner 1 i).symm
  | inr i =>
    change _=(corner false true).fill 1 ((corner true false).fill 1 ((corner true false).row.out n i))
    rw [Frame.outer]; exact ((corner false true).outer 1 i).symm

theorem corner_sign (a b : Bool) :
    ((corner a b).fill (1:Perm (Fin n))).sign = if a=b then 1 else (-1)^n := by
  cases a <;> cases b
  · simp [diagonal]
  · simp [shift,sign_finRotate]
  · rw [←opposite,shift]; simp [sign_finRotate]
  · simp [diagonal]

theorem four_corners (a b : Bool) (τ : Perm (Fin k)) (A : Matrix (Fin n) (Fin n) ℤ) :
    perAvoid (Avoid ((corner a b).fill τ)) ((corner a b).board A)=perAvoid (Avoid τ) A ∧
    detAvoid (Avoid ((corner a b).fill τ)) ((corner a b).board A)=
      (if a=b then 1 else (-1:ℤ)^n)*detAvoid (Avoid τ) A := by
  have t := (corner a b).transfer A (Avoid τ) (Avoid ((corner a b).fill τ))
    (fun p => not_congr ((corner a b).occ_iff τ p))
  rw [corner_sign] at t
  split_ifs at * <;> simpa using t

#print axioms four_corners
end
end PermanentMod.Frame41
