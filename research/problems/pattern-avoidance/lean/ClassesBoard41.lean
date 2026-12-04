import ClassesAxes41
namespace PermanentMod.Frame41.Lanes
open Equiv Finset Event40 Event40.Schedule
noncomputable section
open scoped Classical
variable {v m k : ℕ} (s : Schedule v m) (τ : Perm (Fin k)) (owner : Fin k → Bool)
abbrev size := Fintype.card (Cell s k)
private def tie := Fintype.equivFin (Cell s k)
private def numbered (r : Bool) (p : Cell s k) :=
  bigKey s τ owner zeroBit r p*(size (k:=k) s+1)+(tie s p).val
private theorem packed_lt {a b c d L : ℕ} (ac : a<c) (bl : b<L) :
    a*L+b<c*L+d := by
  have h := Nat.mul_le_mul_right L (show a+1≤c from ac)
  rw [Nat.add_mul,one_mul] at h; omega

private theorem numbered_inj (r : Bool) : Function.Injective (numbered s τ owner r) := by
  intro p q eq
  have z := (tie s p).isLt; have w := (tie s q).isLt
  change _*(size s+1)+(tie s p).val=_*(size s+1)+(tie s q).val at eq
  have hp : (tie s p).val<size s+1 := Nat.lt_succ_of_lt z
  have hq : (tie s q).val<size s+1 := Nat.lt_succ_of_lt w
  rcases lt_trichotomy (bigKey s τ owner zeroBit r p) (bigKey s τ owner zeroBit r q) with lt|h|gt
  · exact False.elim ((packed_lt (d:=(tie s q).val) lt hp).ne eq)
  · apply (tie s).injective; apply Fin.ext; rw [h] at eq; exact Nat.add_left_cancel eq
  · exact False.elim ((packed_lt (d:=(tie s p).val) gt hq).ne eq.symm)
def ranker (r : Bool) := (Schedule.sorted _ (numbered_inj s τ owner r)).val

def selectedPerm (x : Fin v → Bool) : Perm (Fin (size (k:=k) s)) := ((ranker s τ owner true).symm.trans (turn s x)).trans (ranker s τ owner false)
def pos (x : Fin v → Bool) (r : Bool) (p : Cell s k) := ranker s τ owner r (physical s x r p)
theorem reads (x p) : selectedPerm s τ owner x (pos s τ owner x true p)=pos s τ owner x false p := by
  simp only [selectedPerm,pos,Equiv.trans_apply,Equiv.symm_apply_apply,turn_physical]

theorem pos_lt (x r p q) (h : bigKey s τ owner x r p<bigKey s τ owner x r q) :
    pos s τ owner x r p<pos s τ owner x r q := by
  apply (Schedule.sorted _ (numbered_inj s τ owner r)).property .. |>.mpr
  apply packed_lt
  · simpa only [transport_key] using h
  · exact Nat.lt_succ_of_lt (tie s _).isLt

def rowMap (x : Fin v → Bool) :=
  (Equiv.prodCongr (s.shift true x) (Equiv.refl (Lane k))).trans (ranker s τ owner true)
theorem row_at (x) (p : Cell s k) : rowMap s τ owner x p=pos s τ owner x true p := rfl

theorem perm_inj : Function.Injective (selectedPerm s τ owner) := by
  intro x y eq; apply injective s (k:=k)
  apply Equiv.ext; intro p
  have h := Equiv.congr_fun eq (ranker s τ owner true p)
  simpa [selectedPerm] using h

private theorem turn_zero (p : Cell s k) : turn s zeroBit p=p := by
  rcases p with ⟨(⟨a,i⟩|g),l⟩ <;> simp [turn_at,Schedule.flip,shift,move,rotor,zeroBit]

theorem perm_decode (r : Perm (Fin (size (k:=k) s))) :
    Pad.union (selectedPerm s τ owner zeroBit) (selectedPerm s τ owner (fun _=>true)) r ↔
      ∃ x,selectedPerm s τ owner x=r := by
  constructor
  · intro h
    let g := ((ranker s τ owner true).trans r).trans (ranker s τ owner false).symm
    have ok (p) : g p=p ∨ g p=turn s (fun _=>true) p := by
      rcases h (ranker s τ owner true p) with t|t
      · left; simpa [g,selectedPerm,turn_zero] using congrArg (ranker s τ owner false).symm t
      · right; simpa [g,selectedPerm] using congrArg (ranker s τ owner false).symm t
    obtain ⟨x,ex⟩ := decode s g ok
    exact ⟨x,by ext i; simp [selectedPerm,ex,g]⟩
  · rintro ⟨x,rfl⟩ i
    obtain ⟨p,rfl⟩ := (ranker s τ owner true).surjective i
    simp only [selectedPerm,Equiv.trans_apply,Equiv.symm_apply_apply,turn_zero,Equiv.apply_eq_iff_eq]
    exact supports s x p

theorem common_sign (x) : (selectedPerm s τ owner x).sign=(selectedPerm s τ owner zeroBit).sign := by
  let a := ranker s τ owner true
  let b := ranker s τ owner false
  have e (y) : selectedPerm s τ owner y=(a.permCongr (turn s y)).trans (a.symm.trans b) := by
    ext i; simp [selectedPerm,a,b,Equiv.permCongr_apply]
  rw [e x,e zeroBit,Perm.sign_trans,Perm.sign_permCongr,sign_turn,
     Perm.sign_trans,Perm.sign_permCongr,sign_turn]

end
end PermanentMod.Frame41.Lanes
