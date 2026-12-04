import ClassesBounds42
import ClassesMatching42
namespace PermanentMod.Cycle42.Geo
open Equiv Event40 Event40.Schedule
noncomputable section
open scoped Classical
variable {v m k : ℕ} (s : Schedule v m)

private theorem live {j : ℕ} {w : Fin v} (lo : s.first w≤j) (hi : j≤s.last w) :
    8*j+3-start s w<2*half s w ∧ start s w+(8*j+3-start s w)=8*j+3 := by
  unfold start half; omega

private def center (x : Fin v→Bool) (j : ℕ) (w : Fin v) (l : Fin 3)
    (lo : s.first w≤j) (hi : j≤s.last w) : Slot s :=
  let t := 8*j+3-start s w
  let b := xor (x w) (decide (t%2=1))
  .inl ⟨w,⟨Walk.index (half s w) l t b,by
    have bd := (Walk.regular (A:=0) (live s lo hi).1 l.isLt (x w)).1; exact Nat.lt_succ_of_lt bd⟩⟩

private theorem center_trace (x : Fin v→Bool) {j w} (l : Fin 3) (lo : s.first w≤j) (hi : j≤s.last w)
    (yes : x w=true) :
    let t := 8*j+3-start s w
    Walk.trace (start s w) (half s w) (Walk.index (half s w) l t (xor (x w) (decide (t%2=1)))) (x w)=
        ⟨8*j+3,l,false⟩ := by
  dsimp only
  rw [(Walk.regular (A:=start s w) (live s lo hi).1 l.isLt (x w)).2,(live s lo hi).2,yes]
  have z : (8*j+3-start s w)%2=1 := by unfold start; omega
  rw [z]; rfl

private theorem scale_lt (j a k1 k2 : ℕ) (av : a<v) (lt : k1<k2) :
    (8*j+k1/16)*(16*(v+1))+16*a+k1%16 < (8*j+k2/16)*(16*(v+1))+16*a+k2%16 := by
  rcases lt_or_eq_of_le (Nat.div_le_div_right lt.le : k1/16≤k2/16) with d|d
  · have b := Nat.mul_le_mul_right (16*(v+1)) (show 8*j+k1/16+1≤8*j+k2/16 by omega)
    rw [Nat.add_mul,one_mul] at b; omega
  · rw [d]; omega

private theorem center_raw (T : Template) (x : Fin v→Bool) {j a b} (ev : s.edge j=some (a,b))
    (r : Bool) (w : Fin v) (l : Fin 3) (own : w=a ∨ w=b) (lo hi) (yes : x w=true) :
    raw s T r (atSide s x r (center s x j w l lo hi)) =
    (8*j+(if r then 4 else 3))*(16*(v+1))+16*a.val+
      (T.key r (Fin.ofNat' 15 ((if w=a then 0 else 6)+2*l.val))).val := by
  rw [raw_side]; dsimp only [arc,inner,center]; rw [center_trace s x l lo hi yes]
  have ax : axis r (8*j+3)=8*j+(if r then 4 else 3) := by cases r <;> dsimp [axis,rowAxis,colAxis] <;> omega
  rw [ax]
  have on : testAxis (8*j+(if r then 4 else 3)) := by cases r <;> dsimp [testAxis] <;> omega
  rw [uncap s w on,on_group s T on,show (8*j+(if r then 4 else 3))/8=j by cases r <;> dsimp <;> omega,ev]
  have ab := (s.valid _ _ _ ev).1
  have dn : a.val≠b.val := fun h => ab.ne (Fin.ext h)
  have dn' := dn.symm
  rcases own with rfl|rfl <;> cases r <;>
    simp [wireKey,grp,Cycle42.digit,ab.ne,ab.ne.symm,dn,dn',Nat.add_assoc]

private theorem pin_raw (T : Template) (x : Fin v→Bool) {j : Fin m} {a b} (ev : s.edge j=some (a,b))
    (r side : Bool) (l : Fin 3) :
    raw s T r (atSide s x r (.inr (j,side,l)))=
    (8*j.val+(if side then (if r then 4 else 5) else (if r then 2 else 3)))*(16*(v+1))+
      16*a.val+(T.key side ⟨12+l.val,by have := l.isLt; omega⟩).val := by
  rw [raw_side]; cases side <;> cases r <;> simp [inner,pinKey,ev,arc,axis,rowAxis,colAxis,Nat.add_assoc] <;> omega

theorem realizes (T : Template) (x : Fin v→Bool) {j a b} (ev : s.edge j=some (a,b))
    (ha : x a=true) (hb : x b=true) :
    ∃ place : Fin 12→Slot s, ∀ (r : Bool) (p : Fin 12),
      raw s T r (atSide s x r (place p))=
      (8*j+localCoordinate T r p/16)*(16*(v+1))+16*a.val+localCoordinate T r p%16 := by
  obtain ⟨ab,la,ra,lb,rb⟩ := s.valid j a b ev
  let jj : Fin m := ⟨j,by have := s.bounded a; omega⟩
  let pt (p : Fin 12) : Slot s :=
    if h : p.val<3 then .inr (jj,false,⟨p.val,h⟩) else if h' : p.val<6 then
      center s x j a ⟨p.val-3,by omega⟩ la ra else if hh : p.val<9 then
      center s x j b ⟨p.val-6,by omega⟩ lb rb else .inr (jj,true,⟨p.val-9,by have := p.isLt; omega⟩)
  refine ⟨pt,fun r p => ?_⟩
  have mods (base : ℕ) (i : Fin 15) : (base*16+i.val)/16=base ∧ (base*16+i.val)%16=i.val := by have := i.isLt; omega
  by_cases l : p.val<3
  · simp only [pt,dif_pos l,localCoordinate,mods, Nat.mul_add_mod_self_right]
    rw [pin_raw s T x (j:=jj) ev]
    rfl
  by_cases c : p.val<6
  · have nine : p.val<9 := by omega
    simp only [pt,dif_neg l,dif_pos c,localCoordinate,dif_pos nine]
    rw [center_raw s T x ev r a _ (Or.inl rfl) la ra ha]
    have eq : Fin.ofNat' 15 ((if a=a then 0 else 6)+2*(p.val-3))=(⟨2*(p.val-3),by omega⟩:Fin 15) := by
      apply Fin.ext; simp only [ite_true,if_pos rfl,Nat.zero_add,Fin.val_ofNat']; change (2*(p.val-3))%15=2*(p.val-3); omega
    rw [eq,(mods _ _).1,(mods _ _).2]
  by_cases nine : p.val<9
  · simp only [pt,dif_neg l,dif_neg c,dif_pos nine,localCoordinate]
    rw [center_raw s T x ev r b _ (Or.inr rfl) lb rb hb]
    have eq : Fin.ofNat' 15 ((if b=a then 0 else 6)+2*(p.val-6))=(⟨2*(p.val-3),by omega⟩:Fin 15) := by
      apply Fin.ext; simp only [if_neg ab.ne.symm,Fin.val_ofNat']; omega
    rw [eq,(mods _ _).1,(mods _ _).2]
  · simp only [pt,dif_neg l,dif_neg c,dif_neg nine,localCoordinate]
    rw [pin_raw s T x (j:=jj) ev,(mods _ _).1,(mods _ _).2]; rfl

theorem forced {τ : Perm (Fin k)} {T : Template} {w : Fin k→Fin 12}
    (P : works T w (fun i => (τ i).val)) (x : Fin v→Bool) {j a b} (ev : s.edge j=some (a,b))
    (ha : x a=true) (hb : x b=true) : Frame41.Occ τ (perm s T x) := by
  obtain ⟨f,keys⟩ := realizes s T x ev ha hb
  have comp (r p q) (lt : localCoordinate T r p<localCoordinate T r q) :
      pos s T x r (f p)<pos s T x r (f q) := by
    apply rank_before; rw [keys,keys]; exact scale_lt _ _ _ _ a.isLt lt
  refine ⟨fun i=>pos s T x true (f (w i)),fun i j lt=>comp _ _ _ (P.2.2.1 lt),?_⟩
  intro i j; rw [reads,reads]
  constructor
  · intro lt; exact comp _ _ _ ((P.2.2.2 i j).mp lt)
  · intro lt; rcases lt_trichotomy (τ i) (τ j) with pos|eq|neg
    · exact pos
    · exact (lt.ne (congrArg (fun i=>pos s T x false (f (w i))) (τ.injective eq))).elim
    · exact ((not_lt_of_gt lt) (comp _ _ _ ((P.2.2.2 j i).mp neg))).elim
end
end PermanentMod.Cycle42.Geo
