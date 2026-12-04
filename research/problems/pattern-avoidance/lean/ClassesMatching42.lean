import ClassesGeometry42
namespace PermanentMod.Cycle42.Geo
open Equiv Finset Event40 Event40.Schedule
noncomputable section
open scoped Classical
variable {v m : ℕ} (s : Schedule v m)

private def root (x : Fin v→Bool) : Perm (Slot s) :=
  Equiv.sumCongr (Equiv.sigmaCongrRight fun w =>
    if x w then (1:Perm (Fin (6*half s w+1))) else
    Equiv.addRight (⟨3*half s w+1,by have := half_pos s w; omega⟩ : Fin (6*half s w+1)))
    (1:Perm (Pin (m:=m)))

theorem rot_sign (x : Fin v→Bool) : (rot s x).sign=1 := by
  have sq : (root s x).trans (root s x)=rot s x := by
    ext z; rcases z with ⟨w,h⟩|pin
    · cases bit : x w
      · let d : Fin (6*half s w+1) := ⟨3*half s w+1,by have := half_pos s w; omega⟩
        have dd : d+d=1 := by
          apply Fin.ext; rw [Fin.val_add]; change (3*half s w+1+(3*half s w+1))%(6*half s w+1)=_
          rw [show 3*half s w+1+(3*half s w+1)=(6*half s w+1)+1 by omega,Nat.add_mod_left]
          rfl
        change Sum.inl (Sigma.mk w _) = Sum.inl (Sigma.mk w _)
        congr 2
        simpa [root,rot,bit,d,add_assoc] using (congrArg (h+·) dd)
      · simp [rot,root,bit]
    · rfl
  rw [←sq,Perm.sign_trans,Int.units_mul_self]

theorem rot_inj : Function.Injective (rot s) := by
  intro x y eq; funext w
  let h : Fin (6*half s w+1) := 0
  have rel := Equiv.congr_fun eq (.inl ⟨w,h⟩)
  have ne : (0:Fin (6*half s w+1)) ≠ 1 := by
    intro e; have z := congrArg Fin.val e; have hh := half_pos s w
    simp [Fin.val_one',Nat.mod_eq_of_lt (show 1<6*half s w+1 by omega)] at z
  change (Sum.inl ⟨w,(if x w then (1:Perm (Fin (6*half s w+1))) else finRotate _) h⟩ : Slot s) =
    .inl ⟨w,(if y w then (1:Perm (Fin (6*half s w+1))) else finRotate _) h⟩ at rel
  have hh := congrArg (fun z : Wire s => z.2.val) (Sum.inl.inj rel)
  cases xx : x w <;> cases yy : y w <;> first | rfl | (exfalso; apply ne; apply Fin.ext; simpa [xx,yy,h] using hh) | (exfalso; apply ne; apply Fin.ext; simpa [xx,yy,h] using hh.symm)

theorem decode (p : Perm (Slot s)) (ok : ∀ i,p i=i ∨ p i=rot s zeroBit i) :
    ∃ x, rot s x=p := by
  let T := rot s zeroBit
  let b (i : Slot s) := decide (p i≠i)
  have val : EvenPair37.successor T b=p := by
    funext i; rcases ok i with h|h
    · simp [EvenPair37.successor,b,h]
    · by_cases z : p i=i <;> simp [EvenPair37.successor,b,T,h.symm,z]
  have fx := (EvenPair37.successor_bijective T b).mp (val ▸ p.bijective)
  let x (w : Fin v) := !(b (.inl ⟨w,0⟩))
  have fixed (w : Fin v) (i : Fin (6*half s w+1)) : b (.inl ⟨w,i⟩)=b (.inl ⟨w,0⟩) := by
    induction i using Fin.induction with
    | zero => rfl
    | succ i ih =>
      have he := fx (.inl ⟨w,i.castSucc⟩)
      have step : finRotate _ i.castSucc=i.succ := finRotate_of_lt i.isLt
      change b (.inl ⟨w,finRotate _ i.castSucc⟩)=_ at he
      rw [step] at he; exact he.trans ih
  refine ⟨x,Equiv.ext fun i => ?_⟩
  rw [←congrFun val i]
  rcases i with ⟨w,h⟩|pin
  · simp only [EvenPair37.successor,fixed]
    cases bit : b (.inl ⟨w,0⟩) <;> simp [rot,x,T,zeroBit,bit]
  · cases bit : b (.inr pin) <;> simp [EvenPair37.successor,rot,T,bit]

def pos (T : Template) (x : Fin v→Bool) (r : Bool) (p : Slot s) :=
  rank s T r (atSide s x r p)
def placed (T : Template) (x : Fin v→Bool) (r : Bool) : Slot s ≃ Fin (Fintype.card (Slot s)) :=
  (if r then rot s x else (1:Perm (Slot s))).trans (rank s T r)
theorem placed_apply (T x r p) : placed s T x r p=pos s T x r p := by cases r <;> rfl

def perm (T : Template) (x : Fin v→Bool) := (placed s T x true).symm.trans (placed s T x false)
theorem reads (T x p) : perm s T x (pos s T x true p)=pos s T x false p := by
  change (placed s T x false) ((placed s T x true).symm ((placed s T x true) p))=_
  rw [Equiv.symm_apply_apply]; rfl

theorem matching_iff (T : Template) (p : Perm (Fin (Fintype.card (Slot s)))) :
    Pad.union (perm s T zeroBit) (perm s T (fun _=>true)) p ↔ ∃ x,perm s T x=p := by
  let R := rank s T true
  let C := rank s T false
  let D := (C.trans p.symm).trans R.symm
  have atp (x i) : perm s T x i=C ((rot s x).symm (R.symm i)) := rfl
  have all (i : Slot s) : rot s (fun _=>true) i=i := by rcases i with ⟨w,h⟩|g <;> rfl
  constructor
  · intro hp
    have h (i : Slot s) : D i=i ∨ D i=rot s zeroBit i := by
      let j := p.symm (C i)
      have back : p j=C i := p.apply_symm_apply _
      change R.symm j=i ∨ R.symm j=_
      rcases hp j with e|e <;> rw [atp,back] at e
      · right; exact (rot s zeroBit).symm_apply_eq.mp (C.injective e).symm
      · left; have ee := C.injective e
        exact ((rot s (fun _=>true)).symm_apply_eq.mp ee.symm).trans (all i)
    obtain ⟨x,eq⟩ := decode s D h
    refine ⟨x,Equiv.ext fun j => ?_⟩
    have hh := Equiv.congr_fun eq (C.symm (p j))
    change rot s x (C.symm (p j))=R.symm (p.symm (C (C.symm (p j)))) at hh
    simp only [Equiv.apply_symm_apply,Equiv.symm_apply_apply] at hh
    rw [atp,←hh,Equiv.symm_apply_apply,Equiv.apply_symm_apply]
  · rintro ⟨x,rfl⟩ j
    let i := (rot s x).symm (R.symm j)
    have eq : R.symm j=rot s x i := ((rot s x).apply_symm_apply _).symm
    have step : rot s x i=rot s zeroBit i ∨ rot s x i=i := by
      rcases i with ⟨w,h⟩|pin
      · cases b : x w <;> simp [rot,b,zeroBit]
      · exact Or.inr rfl
    change C i=C ((rot s zeroBit).symm (R.symm j)) ∨ C i=C ((rot s (fun _=>true)).symm (R.symm j))
    rw [eq]; rcases step with b|b
    · left; rw [b,Equiv.symm_apply_apply]
    · right; apply congrArg C; apply ((rot s (fun _=>true)).eq_symm_apply).mpr; rw [b,all]

end
end PermanentMod.Cycle42.Geo
