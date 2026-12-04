import ClassesLocal42
namespace PermanentMod.Cycle42.Walk
open Equiv Event40.Schedule
set_option maxHeartbeats 1200000
structure Arc where
  t : ℕ
  lane : ℕ
  rail : Bool
deriving DecidableEq, Repr

/-- Six legs, three lanes. The outer cap returns to the first leg. -/
structure Leg where
  lane : ℕ
  up : Bool
  offset : ℕ
deriving Repr

def leg (H h : ℕ) : Leg :=
  if h<H then ⟨0,false,h⟩ else if h<2*H then ⟨0,true,h-H⟩ else
  if h<3*H then ⟨1,false,h-2*H⟩ else if h<4*H then ⟨1,true,h-3*H⟩ else
  if h<5*H then ⟨2,false,h-4*H⟩ else ⟨2,true,h-5*H⟩

def trace (A H h : ℕ) (x : Bool) : Arc :=
  if h=6*H then ⟨A+2*H,if x then 2 else 0,x⟩ else
  let z := leg H h
  let b := if x then 0 else 1
  ⟨if z.up then A+2*z.offset+b else A+2*H-1-2*z.offset-b,z.lane,z.up⟩

def port (A H ax lane : ℕ) (b : Bool) :=
  if ax=A then 2*lane else if ax=A+2*H then 2*(lane+b.toNat)
  else if ax=A+2*H+1 then 0 else 2*lane+b.toNat

def node (A H h : ℕ) (row : Bool) : ℕ × ℕ :=
  let b := if row then 0 else 1
  if h=6*H then (A+2*H+b, if row then 6 else 0) else
  let z := leg H h
  let a := if z.up then A+2*z.offset+b else A+2*H-2*z.offset-b
  (a,port A H a z.lane z.up)

def step (H h : ℕ) := if h=6*H then 0 else h+1

theorem bounds {A H h : ℕ} (hh : h≤6*H) (pos : 0<H) (x : Bool) :
    let a := trace A H h x
    A ≤ a.t ∧ a.t ≤ A+2*H ∧ a.lane < 3 := by
  cases x <;> simp only [trace,leg] <;> split_ifs <;> dsimp <;> omega

theorem phase {A H h : ℕ} (even : A%2=0) (hh : h≤6*H) (pos : 0<H) (x : Bool) :
    let a := trace A H h x
    a.rail = xor x (decide (a.t%2=1)) := by
  cases x <;> unfold trace leg <;> split_ifs <;> dsimp <;> simp_all <;> omega

private theorem leg_at (H : ℕ) (i : Fin 6) (u : ℕ) (lt : u<H) :
    leg H (i.val*H+u) = ⟨i.val/2,decide (i.val%2=1),u⟩ := by
  fin_cases i <;> dsimp [leg] <;> split_ifs <;>
    first | omega | exact congrArg (Leg.mk _ _) (by omega)

def dirT (A H u : ℕ) (up x : Bool) :=
  let b := if x then 0 else 1
  if up then A+2*u+b else A+2*H-1-2*u-b

def dirN (A H u : ℕ) (up r : Bool) :=
  let b := if r then 0 else 1
  if up then A+2*u+b else A+2*H-2*u-b

private theorem smallAt (H : ℕ) (i : Fin 6) (u : ℕ) (lt : u<H) : i.val*H+u<6*H := by
  fin_cases i <;> dsimp <;> omega
theorem trace_at (A H : ℕ) (i : Fin 6) (u : ℕ) (lt : u<H) (x : Bool) :
    trace A H (i.val*H+u) x=⟨dirT A H u (decide (i.val%2=1)) x,i.val/2,decide (i.val%2=1)⟩ := by
  simp only [trace,if_neg (smallAt H i u lt).ne,leg_at _ _ _ lt]; rfl
theorem node_at (A H : ℕ) (i : Fin 6) (u : ℕ) (lt : u<H) (r : Bool) :
    node A H (i.val*H+u) r =
      let up := decide (i.val%2=1)
      let ax := dirN A H u up r
      (ax,port A H ax (i.val/2) up) := by
  simp only [node,if_neg (smallAt H i u lt).ne,leg_at _ _ _ lt]; rfl

private theorem rep {H h : ℕ} (lt : h<6*H) : ∃ (i : Fin 6) (u : ℕ), u<H ∧ h=i.val*H+u := by
  by_cases h0 : h<H
  · exact ⟨0,h,h0,by simp⟩
  by_cases h1 : h<2*H
  · exact ⟨1,h-1*H,by omega,by change h=1*H+(h-1*H); omega⟩
  by_cases h2 : h<3*H
  · exact ⟨2,h-2*H,by omega,by change h=2*H+(h-2*H); omega⟩
  by_cases h3 : h<4*H
  · exact ⟨3,h-3*H,by omega,by change h=3*H+(h-3*H); omega⟩
  by_cases h4 : h<5*H
  · exact ⟨4,h-4*H,by omega,by change h=4*H+(h-4*H); omega⟩
  exact ⟨5,h-5*H,by omega,by change h=5*H+(h-5*H); omega⟩

private theorem local_node (A H u : ℕ) (ev : A%2=0) (lt : u<H) (up x r : Bool)
    (h : (r && !x)=false) :
    dirN A H u up r=axis r (dirT A H u up x) := by
  cases r <;> cases x <;> cases up <;> simp_all [dirT,dirN,axis,colAxis,rowAxis] <;> omega

private theorem next_axis (A H u : ℕ) (ev : A%2=0) (lt : u+1<H) (up : Bool) :
    dirN A H (u+1) up true=axis true (dirT A H u up false) := by
  cases up <;> dsimp [dirT,dirN,axis,rowAxis] <;> omega

private theorem node_end (A H : ℕ) r : node A H (6*H) r =
    (A+2*H+(if r then 0 else 1),if r then 6 else 0) := by simp [node]
private theorem trace_end (A H : ℕ) x : trace A H (6*H) x =
    ⟨A+2*H,if x then 2 else 0,x⟩ := by simp [trace]

private theorem cross (A H : ℕ) (even : A%2=0) (pos : 0<H) (i : Fin 6) :
    let h := i.val*H+(H-1)
    let a := trace A H h false
    node A H (step H h) true=
      (axis true a.t,port A H (axis true a.t) a.lane a.rail) := by
  dsimp only
  have lt : H-1 < H := by omega
  rw [trace_at _ _ _ _ lt]
  rw [step,if_neg (smallAt H i (H-1) lt).ne]
  have eq : i.val*H+(H-1)+1=(i.val+1)*H+0 := by rw [Nat.add_mul]; omega
  rw [eq]
  by_cases last : i.val+1=6
  · rw [last,Nat.add_zero,node_end]
    have e : i=5 := Fin.ext (by change i.val=5; omega)
    subst i
    change (A+2*H+0,6)=(rowAxis (A+2*(H-1)+1),port A H (rowAxis (A+2*(H-1)+1)) 2 true)
    rw [show rowAxis (A+2*(H-1)+1)=A+2*H by unfold rowAxis; omega]
    simp [port,show A+2*H≠A by omega,Nat.ne_of_gt pos]
  · let j : Fin 6 := ⟨i.val+1, by have := i.isLt; omega⟩
    rw [show i.val+1=j.val from rfl,node_at _ _ _ _ pos]
    dsimp only [j]
    fin_cases i
    · change (A+2*0+0,port A H (A+2*0+0) 0 true)=(rowAxis (A+2*H-1-2*(H-1)-1),port A H (rowAxis (A+2*H-1-2*(H-1)-1)) 0 false)
      simp only [rowAxis,port,Bool.toNat_true,Bool.toNat_false,Prod.mk.injEq]; split_ifs <;> omega
    · change (A+2*H-2*0-0,port A H (A+2*H-2*0-0) 1 false)=(rowAxis (A+2*(H-1)+1),port A H (rowAxis (A+2*(H-1)+1)) 0 true)
      simp only [rowAxis,port,Bool.toNat_true,Bool.toNat_false,Prod.mk.injEq]; split_ifs <;> omega
    · change (A+2*0+0,port A H (A+2*0+0) 1 true)=(rowAxis (A+2*H-1-2*(H-1)-1),port A H (rowAxis (A+2*H-1-2*(H-1)-1)) 1 false)
      simp only [rowAxis,port,Bool.toNat_true,Bool.toNat_false,Prod.mk.injEq]; split_ifs <;> omega
    · change (A+2*H-2*0-0,port A H (A+2*H-2*0-0) 2 false)=(rowAxis (A+2*(H-1)+1),port A H (rowAxis (A+2*(H-1)+1)) 1 true)
      simp only [rowAxis,port,Bool.toNat_true,Bool.toNat_false,Prod.mk.injEq]; split_ifs <;> omega
    · change (A+2*0+0,port A H (A+2*0+0) 2 true)=(rowAxis (A+2*H-1-2*(H-1)-1),port A H (rowAxis (A+2*H-1-2*(H-1)-1)) 2 false)
      simp only [rowAxis,port,Bool.toNat_true,Bool.toNat_false,Prod.mk.injEq]; split_ifs <;> omega
    · exact False.elim (last rfl)

theorem endpoints {A H h : ℕ} (even : A%2=0) (hh : h≤6*H) (pos : 0<H) (x r : Bool) :
    let a := trace A H h x
    node A H (if r && !x then step H h else h) r =
      (axis r a.t,port A H (axis r a.t) a.lane a.rail) := by
  dsimp only
  rcases lt_or_eq_of_le hh with hs|rfl
  · obtain ⟨i,u,lt,rfl⟩ := rep hs
    by_cases z : (r && !x)=true
    · have rx : r=true ∧ x=false := by cases r <;> cases x <;> simp_all
      obtain ⟨rfl,rfl⟩ := rx
      simp only [Bool.not_false,Bool.true_and,ite_true]
      by_cases last : u=H-1
      · subst u; exact cross A H even pos i
      have nu : u+1<H := by omega
      rw [step,if_neg hs.ne,Nat.add_assoc,node_at _ _ _ _ nu,trace_at _ _ _ _ lt]; dsimp only; rw [next_axis _ _ _ even nu]
    · rw [if_neg z,node_at _ _ _ _ lt,trace_at _ _ _ _ lt]; dsimp only; rw [local_node _ _ _ even lt _ x r (Bool.eq_false_iff.mpr z)]
  · rw [trace_end]
    cases r <;> cases x <;> simp only [Bool.false_and,Bool.not_false,Bool.true_and,Bool.not_true,
      Bool.false_eq_true,ite_true,ite_false,step,if_pos rfl] <;>
      first | rw [node_end] | rw [show (0:ℕ)=(0:Fin 6).val*H+0 by simp,node_at _ _ _ _ pos]
    all_goals norm_num [dirN,axis,rowAxis,colAxis,port,Fin.val_zero,Prod.mk.injEq] <;>
      (try split_ifs) <;> norm_num <;> omega

def index (H l t : ℕ) (up : Bool) := (if l=0 then 0 else if l=1 then 2*H else 4*H) +
  (if up then H+t/2 else H-1-t/2)

theorem inverse_trace {A H h : ℕ} (hh : h≤6*H) (pos : 0<H) (x : Bool) :
    let a := trace A H h x
    (if a.t=A+2*H then 6*H else index H a.lane (a.t-A) a.rail) = h := by
  dsimp only
  rcases lt_or_eq_of_le hh with hs|rfl
  · obtain ⟨i,u,lt,rfl⟩ := rep hs
    rw [trace_at _ _ _ _ lt]; fin_cases i <;> cases x <;> norm_num [dirT,index,Fin.val_zero] <;> (try split_ifs) <;> norm_num <;> omega
  · simp [trace]

theorem regular {A H l t : ℕ} (ht : t<2*H) (hl : l<3) (x : Bool) :
    let b := xor x (decide (t%2=1))
    index H l t b < 6*H ∧ trace A H (index H l t b) x = ⟨A+t,l,b⟩ := by
  let b := xor x (decide (t%2=1))
  let i : Fin 6 := ⟨2*l+b.toNat,by cases h : b <;> simp [h] <;> omega⟩
  let u := if b then t/2 else H-1-t/2
  have lt : u<H := by dsimp [u]; split <;> omega
  have ii : index H l t b=i.val*H+u := by
    have hL : l=0 ∨ l=1 ∨ l=2 := by omega
    rcases hL with rfl|rfl|rfl <;> cases h : b <;> simp [index,i,u,h] <;> omega
  change _ ∧ trace A H (index H l t b) x=⟨A+t,l,b⟩
  rw [ii]; refine ⟨smallAt _ _ _ lt,?_⟩
  rw [trace_at _ _ _ _ lt]
  cases x <;> by_cases bt : t%2=1 <;> simp [b,i,u,bt,dirT] <;> omega

#print axioms endpoints
end PermanentMod.Cycle42.Walk
