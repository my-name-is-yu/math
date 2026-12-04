import ClassesTransport41
namespace PermanentMod.Frame41
open Equiv Event40
noncomputable section
open scoped Classical
variable {k n : ℕ}

def guardFrame (asc : Bool) (tail : Perm (Fin 2)) : Frame 2 :=
  ⟨⟨0,by decide⟩,⟨if asc then 0 else 2,by cases asc <;> decide⟩,tail⟩

theorem guard_safe (τ : Perm (Fin k)) (hk : 3≤k) (p : Perm (Fin n)) (tail : Perm (Fin 2))
    (asc : Bool) (side : asc=decide (τ ⟨k-1,by omega⟩ < τ ⟨0,by omega⟩)) :
    Occ τ ((guardFrame asc tail).fill p) ↔ Occ τ p := by
  let F := guardFrame asc tail
  let lo : Fin k := ⟨0,by omega⟩
  let hi : Fin k := ⟨k-1,by omega⟩
  constructor
  · rintro ⟨u,mu,rel⟩
    have hilo : lo<hi := by change 0<k-1; omega
    have low : (u lo).val<n := by
      have a := mu (show lo<(⟨1,by omega⟩:Fin k) by change 0<1; decide)
      have b := mu (show (⟨1,by omega⟩:Fin k)<hi by change 1<k-1; omega)
      have c := (u hi).isLt; omega
    let x : Fin n := ⟨(u lo).val,low⟩
    have hx : F.row.inn x=u lo := Fin.ext (by simp [F,guardFrame,Gap.inn,x])
    have top : (u hi).val<n := by
      by_contra bad
      let y : Fin 2 := ⟨(u hi).val-n,by have := (u hi).isLt; omega⟩
      have hy : F.row.out n y=u hi := by apply Fin.ext; simp [F,guardFrame,Gap.out,y]; omega
      have a := rel lo hi
      have b := rel hi lo
      change _ ↔ F.fill p _ < F.fill p _ at a b
      rw [←hx,←hy,Frame.inner,Frame.outer,Gap.in_out] at a
      rw [←hx,←hy,Frame.inner,Frame.outer,Gap.out_in] at b
      change asc=decide (τ hi<τ lo) at side
      have ne := τ.injective.ne hilo.ne
      have hlt := (tail y).isLt
      cases asc
      · have z : ¬τ hi<τ lo := by simpa using side.symm
        exact z (b.mpr hlt)
      · have z : τ hi<τ lo := by simpa using side.symm
        exact (not_lt_of_gt z) (a.mpr (Nat.zero_le _))
    have allin (i : Fin k) : (u i).val<n := by
      have h := mu.monotone (show i≤hi by change i.val≤k-1; have := i.isLt; omega)
      exact lt_of_le_of_lt h top
    let w := fun i => (⟨(u i).val,allin i⟩ : Fin n)
    have hw (i) : F.row.inn (w i)=u i := Fin.ext (by simp [F,guardFrame,Gap.inn,w])
    refine ⟨w,fun _ _ ij => mu ij,fun i j => ?_⟩
    have z := rel i j; change _ ↔ F.fill p _ < F.fill p _ at z
    rwa [←hw,←hw,Frame.inner,Frame.inner,Gap.inn_lt] at z
  · rintro ⟨u,mu,rel⟩
    exact ⟨fun i => F.row.inn (u i),fun _ _ ij => (F.row.inn_lt ..).mpr (mu ij),
      fun i j => by change _ ↔ F.fill p _ < F.fill p _; rw [Frame.inner,Frame.inner,Gap.inn_lt]; exact rel i j⟩

theorem guard_choose (asc : Bool) (s : ℤˣ) : ∃ tail : Perm (Fin 2),
    ((guardFrame asc tail).fill (1:Perm (Fin n))).sign=s := by
  let F := guardFrame asc (1:Perm (Fin 2))
  let a := F.row.split n
  let b := F.col.split n
  let swapper := Equiv.swap (0:Fin 2) 1
  have eq : (guardFrame asc swapper).fill (1:Perm (Fin n))=
      (F.fill (1:Perm (Fin n))).trans (b.permCongr (Equiv.sumCongr (1:Perm (Fin n)) swapper)) := by
    ext i; obtain ⟨j,rfl⟩ := a.surjective i
    cases j <;> simp [F,a,b,guardFrame,Frame.fill,Equiv.permCongr_apply]
  by_cases h : (F.fill (1:Perm (Fin n))).sign=s
  · exact ⟨1,h⟩
  · refine ⟨swapper,?_⟩
    rw [eq,Perm.sign_trans,Perm.sign_permCongr,Perm.sign_sumCongr,
       show swapper.sign=(-1) from Perm.sign_swap (by decide : (0:Fin 2)≠1)]
    rcases Int.units_eq_one_or ((F.fill (1:Perm (Fin n))).sign) with e|e <;>
      rcases Int.units_eq_one_or s with z|z <;> simp_all

#print axioms guard_safe
#print axioms guard_choose
end
end PermanentMod.Frame41
