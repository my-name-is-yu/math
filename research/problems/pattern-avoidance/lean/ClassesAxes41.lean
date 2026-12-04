import ClassesLanes41
namespace PermanentMod.Frame41.Lanes
open Equiv Finset Event40 Event40.Schedule
noncomputable section
open scoped Classical
variable {v m k : ℕ} (s : Schedule v m) (τ : Perm (Fin k)) (owner : Fin k → Bool)

def portOwner (edge : Option (Fin v × Fin v)) (w : Fin v) : Option Bool :=
  match edge with
  | none => none
  | some (a,b) => if w=a then some false else if w=b then some true else none

def selected (x : Fin v → Bool) (p : s.Slot) (l : Lane k) : Option (Fin k) :=
  if hl : l.val<k then
    match p with
    | .inr _ => none
    | .inl ⟨w,i⟩ =>
      let t := 8*s.first w+i.val
      if t/8≠s.last w ∧ digit x w t=false ∧ portOwner (s.edge (t/8)) w=some (owner ⟨l,hl⟩)
        then some ⟨l,hl⟩ else none
  else none

def active (a : ℕ) := 2≤a%8 ∧ a%8≤7
def score (a : ℕ) (i : Fin k) : Fin k := if 4≤a%8 ∧ a%8≤5 then τ i else i
def laneAt (x : Fin v → Bool) (r : Bool) (p : s.Slot) (l : Lane k) :=
  if r then l else rotor s x p l

def localKey (x : Fin v → Bool) (r : Bool) (p : s.Slot) (l : Lane k) :=
  let a := axis r (s.time p)
  let old := s.off x a p*(2*k+1)+(laneAt s x r p l).val
  if active a then match selected s owner x p l with
    | some i => radix v*(2*k+1)+(score τ a i).val
    | none => old
  else old

def stride (v k : ℕ) := radix v*(2*k+1)+k+1
def bigKey (x : Fin v → Bool) (r : Bool) (p : Cell s k) :=
  axis r (s.time p.1)*stride v k+localKey s τ owner x r p.1 p.2

theorem local_bound (x r p l) : localKey s τ owner x r p l<stride v k := by
  let a := axis r (s.time p)
  have o := s.off_lt x a p
  have old := Nat.mul_le_mul_right (2*k+1) (show s.off x a p+1≤radix v from o)
  rw [Nat.add_mul,one_mul] at old
  have le := (laneAt s x r p l).isLt
  change s.off x (axis r (s.time p)) p*(2*k+1)+(2*k+1)≤_ at old
  have H : s.off x (axis r (s.time p)) p*(2*k+1)+(laneAt s x r p l).val < stride v k := by
    unfold stride; exact lt_of_lt_of_le (lt_of_lt_of_le (Nat.add_lt_add_left le _) old) (by omega)
  unfold localKey; dsimp only
  by_cases on : active (axis r (s.time p))
  · rw [if_pos on]; cases selected s owner x p l with
    | none => exact H
    | some i =>
      dsimp only; unfold stride; exact lt_trans (Nat.add_lt_add_left (score τ _ i).isLt _) (Nat.lt_succ_self _)
  · rw [if_neg on]; exact H

theorem big_before (x r p q) (ax : axis r (s.time p.1)<axis r (s.time q.1)) :
    bigKey s τ owner x r p<bigKey s τ owner x r q := by
  have u := local_bound s τ owner x r p.1 p.2
  have b := Nat.mul_le_mul_right (stride v k) (show axis r (s.time p.1)+1≤axis r (s.time q.1) from ax)
  rw [Nat.add_mul,one_mul] at b; unfold bigKey; omega

theorem local_lt (x r p q) (eq : axis r (s.time p.1)=axis r (s.time q.1)) :
    bigKey s τ owner x r p<bigKey s τ owner x r q ↔
    localKey s τ owner x r p.1 p.2<localKey s τ owner x r q.1 q.2 := by
  simp only [bigKey,eq,Nat.add_lt_add_iff_left]

private theorem shifted_axis (x r i) :
    axis r (s.time (s.shift r x i))=axis r (s.time i) := by
  have h := s.coord_shift r x i
  let a := axis r (s.time (s.shift r x i)); let b := axis r (s.time i)
  have ha := s.off_lt zeroBit a (s.shift r x i)
  have hb := s.off_lt x b i
  change a*radix v+s.off zeroBit a (s.shift r x i) = b*radix v+s.off x b i at h
  change a=b
  rcases lt_trichotomy a b with lt|eq|gt
  · have hh := Nat.mul_le_mul_right (radix v) (show a+1≤b from lt)
    rw [Nat.add_mul,one_mul] at hh; omega
  · exact eq
  · have hh := Nat.mul_le_mul_right (radix v) (show b+1≤a from gt)
    rw [Nat.add_mul,one_mul] at hh; omega

private theorem shifted_off (x r i) :
    s.off zeroBit (axis r (s.time (s.shift r x i))) (s.shift r x i)=s.off x (axis r (s.time i)) i := by
  have h := s.coord_shift r x i; unfold coord at h; rw [shifted_axis] at h ⊢; exact Nat.add_left_cancel h

private theorem rotor_shift (x) (p : s.Slot) : rotor (k:=k) s x (s.shift true x p)=rotor s x p := by
  rcases p with ⟨w,i⟩|g
  · cases h : x w
    · simp [rotor,shift,move,h]
    · have small (z : ℕ) : rm z=0 ↔ z=0 := by
        by_cases h : z=0 ∨ z=1
        · rcases h with rfl|rfl <;> decide
        · have hz : 1<z := by omega
          have zne : z≠0 := by omega
          unfold rm; split_ifs <;> simp [zne,Nat.sub_ne_zero_iff_lt.mpr hz]
      have ne := small i.val
      simp [rotor,shift,move,h,ne]
  · rfl

theorem rotor_default (x r) (p : s.Slot) (l : Lane k) (h : s.time p%8≠0) :
    laneAt s x r p l=l := by
  cases r
  · rcases p with ⟨w,i⟩|g
    · have ne : i.val≠0 := by intro z; apply h; simp [time,z]
      simp [laneAt,rotor,ne]
    · rfl
  · rfl

private theorem selected_shift (x r p l)
    (h : active (axis r (s.time p))) :
    selected s owner zeroBit (s.shift r x p) (laneAt s x r p l) = selected s owner x p l := by
  have bo : s.time p≤axis r (s.time p) ∧ axis r (s.time p)≤s.time p+1 := by
    cases r <;> dsimp [axis,rowAxis,colAxis] <;> omega
  have tg := shifted_axis s x r p
  have act := h; unfold active at act
  rw [rotor_default _ _ _ _ _ (by omega)]
  rcases p with ⟨w,i⟩|g
  · cases hx : x w
    · simp [selected,shift,move,hx,digit,zeroBit]
    · let t := 8*s.first w+i.val
      let i' : Fin (s.len w) := (if r then ⟨rm i,by have := i.isLt; have := (s.odd_len w).1; unfold rm; split_ifs <;> omega⟩
        else ⟨cm (s.len w) i,by have := i.isLt; unfold cm; split_ifs <;> omega⟩)
      let t' := 8*s.first w+i'.val
      have move' : s.shift r x (.inl ⟨w,i⟩)=.inl ⟨w,i'⟩ := by cases r <;> simp [i',shift,move,hx]
      rw [move'] at tg ⊢
      change axis r t'=axis r t at tg
      change active (axis r t) at h
      have act' := h; unfold active at act'
      have ab (z : ℕ) : z≤axis r z ∧ axis r z≤z+1 := by cases r <;> dsimp [axis,colAxis,rowAxis] <;> omega
      have a1 := ab t; have a2 := ab t'
      have same : t'/8=t/8 := by omega
      by_cases done : t/8=s.last w
      · unfold selected; split <;> simp [same,done,t,t',i'] at *
      have different : t'%2≠t%2 := by
        have inside : (0 < i.val) ∧ (i.val + 1 < s.len w) := by
          have ii := i.isLt; have ds := s.span w
          have endmod : s.len w%8=7 := by unfold len; omega
          have act2 : 2 ≤ (axis r t)%8 ∧ (axis r t)%8 ≤ 7 := act'
          have last := s.span w; dsimp [t] at done; unfold len at ii ⊢
          cases r <;> simp only [t,axis,rowAxis,colAxis] at act2 <;> omega
        have H (z h : ℕ) (p : 0<z) (q : z+1<h) :
            (rm z)%2≠z%2 ∧ (cm h z)%2≠z%2 := by
          unfold rm cm; rw [Nat.min_eq_left (by omega)]; split_ifs <;> omega
        have hz := H i.val (s.len w) inside.1 inside.2
        cases r <;> dsimp [t,t',i'] <;> omega
      have dig : digit zeroBit w t'=digit x w t := by
        rcases (show t%2=0 ∨ t%2=1 by omega) with h|h <;>
          simp [digit,zeroBit,hx,h,show t'%2=1-t%2 by omega]
      unfold selected; split
      · change (if t'/8≠s.last w ∧ digit zeroBit w t'=false ∧ portOwner (s.edge (t'/8)) w=_ then _ else _)=
            (if t/8≠s.last w ∧ digit x w t=false ∧ portOwner (s.edge (t/8)) w=_ then _ else _)
        rw [same,dig]
      · rfl
  · rfl

def physical (x : Fin v → Bool) (r : Bool) (p : Cell s k) : Cell s k :=
  (s.shift r x p.1,laneAt s x r p.1 p.2)

theorem transport_key (x r p) : bigKey s τ owner zeroBit r (physical s x r p)=bigKey s τ owner x r p := by
  rcases p with ⟨p,l⟩
  have z (r) (a : s.Slot) (l : Lane k) : laneAt s zeroBit r a l=l := by
    cases r <;> rcases a with ⟨w,i⟩|g <;> simp [laneAt,rotor,zeroBit]
  simp only [bigKey,physical,localKey,shifted_axis,shifted_off,z]
  by_cases h : active (axis r (s.time p))
  · simp only [if_pos h,selected_shift _ _ _ _ _ _ h,shifted_axis]
    have hh := shifted_off s x r p; rw [shifted_axis] at hh; rw [hh]
  · simp only [if_neg h]; have hh := shifted_off s x r p; rw [shifted_axis] at hh; rw [hh]

theorem turn_physical (x p) : turn (k:=k) s x (physical s x true p)=physical s x false p := by
  rcases p with ⟨p,l⟩; change (s.flip x (s.shift true x p),rotor s x (s.shift true x p) l)=_
  have h : s.shift true x (s.shift true x p)=p := s.move_twice true x p
  simp only [Schedule.flip,Equiv.trans_apply,h,rotor_shift]; rfl
end
end PermanentMod.Frame41.Lanes
