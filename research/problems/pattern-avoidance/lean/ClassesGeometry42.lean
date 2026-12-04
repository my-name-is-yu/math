import ClassesWalk42
import ClassesOrders42
import Mathlib.GroupTheory.Perm.Fin
namespace PermanentMod.Cycle42.Geo
open Equiv Finset Event40 Event40.Schedule
noncomputable section
open scoped Classical
variable {v m : ℕ} (s : Schedule v m)

def start (w : Fin v) := 8*s.first w
def half (w : Fin v) := 4*(s.last w-s.first w+1)
theorem stop (w : Fin v) : start s w+2*half s w=8*(s.last w+1) := by
  have := s.span w; unfold start half; omega
theorem half_pos (w : Fin v) : 0<half s w := by unfold half; omega
abbrev Wire := Σ w : Fin v, Fin (6*half s w+1)
abbrev Pin := Fin m × Bool × Fin 3
abbrev Slot := Wire s ⊕ Pin (m:=m)

def rot (x : Fin v→Bool) : Perm (Slot s) := Equiv.sumCongr
  (Equiv.sigmaCongrRight fun w => if x w then (1:Perm (Fin (6*half s w+1))) else finRotate (6*half s w+1)) (1:Perm (Pin (m:=m)))

theorem fr (w : Fin v) (h : Fin (6*half s w+1)) :
    (finRotate (6*half s w+1) h).val=Walk.step (half s w) h := by
  induction h using Fin.lastCases with
  | last => simp [Walk.step,finRotate_last]
  | cast h =>
    rw [coe_finRotate_of_ne_last (Fin.castSucc_ne_last h)]
    have := h.isLt; simp [Walk.step,show h.val≠6*half s w by omega]

def arc (x : Fin v→Bool) (p : Slot s) : ℕ := match p with
  | .inl ⟨w,h⟩ => (Walk.trace (start s w) (half s w) h (x w)).t
  | .inr (j,right,_) => 8*j.val+(if right then 4 else 2)

def groupKey (T : Template) (ax w port : ℕ) : ℕ :=
  if 2≤ax%8 ∧ ax%8≤5 then match s.edge (ax/8) with
    | some (a,b) =>
      wireKey T (decide (4≤ax%8)) a b w port
    | none => 16*w+port
  else 16*w+port

def pinKey (T : Template) (j : Fin m) (right : Bool) (l : Fin 3) :=
  16*(match s.edge j.val with | some (a,_) => a.val | none => v)+
    (T.key right ⟨12+l.val,by have := l.isLt; omega⟩).val

def raw (T : Template) (r : Bool) (p : Slot s) : ℕ :=
  match p with
    | .inl ⟨w,h⟩ =>
      let u := Walk.node (start s w) (half s w) h r
      u.1*(16*(v+1))+groupKey s T u.1 w.val u.2
    | .inr (j,side,l) =>
      axis r (8*j.val+(if side then 4 else 2))*(16*(v+1))+pinKey s T j side l

def atSide (x : Fin v→Bool) (r : Bool) (p : Slot s) : Slot s :=
  if r then rot s x p else p

def inner (T : Template) (x : Fin v→Bool) (r : Bool) (p : Slot s) : ℕ :=
  match p with
    | .inl ⟨w,h⟩ =>
      let a := Walk.trace (start s w) (half s w) h (x w)
      let ax := axis r a.t
      groupKey s T ax w.val (Walk.port (start s w) (half s w) ax a.lane a.rail)
    | .inr (j,side,l) => pinKey s T j side l

theorem raw_side (T : Template) (x : Fin v→Bool) (r : Bool) (p : Slot s) :
    raw s T r (atSide s x r p)=axis r (arc s x p)*(16*(v+1))+inner s T x r p := by
  rcases p with ⟨w,h⟩|⟨j,side,l⟩
  · have ep := Walk.endpoints (A:=start s w) (H:=half s w) (h:=h.val)
      (by unfold start; omega) (by have := h.isLt; omega) (half_pos s w) (x w) r
    cases r <;> cases bit : x w <;>
      simp [atSide,rot,arc,inner,raw,bit,fr,-finRotate_succ_apply] <;>
      simp [bit] at ep <;> rw [ep]
  · cases r <;> rfl

def rank (T : Template) (r : Bool) : Slot s ≃ Fin (Fintype.card (Slot s)) :=
  let num := Fintype.equivFin (Slot s)
  let n := Fintype.card (Slot s)
  let key (p : Slot s) := raw s T r p*n + (num p).val
  (sorted key (by
    intro a b eq
    have ha := (num a).isLt; have hb := (num b).isLt
    change (num a).val<n at ha; change (num b).val<n at hb
    apply num.injective; apply Fin.ext
    have hm := congrArg (·%n) eq
    change (raw s T r a*n+(num a).val)%n=(raw s T r b*n+(num b).val)%n at hm
    simpa only [Nat.mul_add_mod_self_right,Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt hb] using hm)).val
end
end PermanentMod.Cycle42.Geo
