import ClassesGeometry40
namespace PermanentMod.Event40.Schedule
open Equiv Finset
noncomputable section
open scoped Classical
variable {v m : ℕ} (s : Schedule v m)

private theorem inside_rise (x j) (p q : s.Slot) (tp : s.time p=8*j+3) (tq : s.time q=8*j+3)
    (r : s.row x p<s.row x q) (c : s.col x q<s.col x p) :
    s.tw true x (.inl p)<s.tw true x (.inl q) ∧ s.tw false x (.inl p)<s.tw false x (.inl q) := by
  have same : s.cell (.inl p)=s.cell (.inl q) := tp.trans tq.symm
  have hr := (s.tw_same true x (.inl p) (.inl q) (congrArg _ same)).1
  have hc := (s.tw_same false x (.inl p) (.inl q) (congrArg _ same)).1
  rw [hr,hc]
  dsimp [axis,cell] ; rw [tp]; simp only [rowAxis,colAxis]
  rw [if_pos (by omega),if_neg (by omega)]
  exact ⟨r,c⟩

private theorem towards_middle (x j) (p : s.Slot) (tp : s.time p=8*j+3) (i : Fin 2) :
    s.tw true x (.inl p)<s.tw true x (.inr i) ∧
    s.tw false x (.inr i)<s.tw false x (.inl p) := by
  have bd := s.slot_bound p
  have r : rowAxis (s.time p)<rowAxis (8*m+4) := by unfold rowAxis; omega
  have c : colAxis (s.time p)<colAxis (8*m+4) := by unfold colAxis; omega
  have hr := (s.tw_earlier true x (.inl p) (.inr i) r)
  have hc := (s.tw_earlier false x (.inl p) (.inr i) c)
  dsimp [axis,cell,rowAxis,colAxis] at hr hc
  rw [tp] at hr hc
  exact ⟨hr.1.mpr (by omega),lt_of_le_of_ne (le_of_not_gt (fun h => by have := hc.1.mp h; omega)) (Ne.symm hc.2)⟩

private theorem middle_rise (x) (r : Bool) :
    s.tw r x (.inr 0)<s.tw r x (.inr 1) := by
  rw [(s.tw_same r x (.inr 0) (.inr 1) rfl).1]
  cases r <;> dsimp [axis,cell,rowAxis,colAxis,raw,placedOff] <;> split_ifs <;> omega

private theorem fails_inside (x j) (p q : s.Slot) (tp : s.time p=8*j+3) (tq : s.time q=8*j+3)
    (r : s.row x p<s.row x q) (c : s.col x q<s.col x p) : ¬avoids3412 (s.spiralPerm x) := by
  intro ok
  have hr := s.inside_rise x j p q tp tq r c
  have ma := s.towards_middle x j p tp 1
  have mb := s.towards_middle x j q tq 0
  apply ok
  refine ⟨s.placedTw true x (.inl p),s.placedTw true x (.inl q),
    s.placedTw true x (.inr 0),s.placedTw true x (.inr 1),?_⟩
  simp only [s.outputTw,s.placed_lt]
  exact ⟨hr.1,mb.1,s.middle_rise x true,hr.2,s.middle_rise x false,ma.2⟩

theorem spiral_iff (x) : avoids3412 (s.spiralPerm x) ↔ s.independent x := by
  refine ⟨?_,s.accepts x⟩
  rintro ok j a b e ⟨ha,hb⟩
  obtain ⟨p,q,tp,tq,rev,_,_⟩ := s.internal_bad x j a b e ha hb
  rcases rev with ⟨r,c⟩|⟨r,c⟩
  · exact s.fails_inside x j p q tp tq r c ok
  · exact s.fails_inside x j q p tq tp r c ok

private def fromR := (s.orderTw true).symm.trans s.rr
private def toC := s.cc.symm.trans (s.orderTw false)

theorem spiral_transport (x) :
    s.spiralPerm x = (s.fromR.trans (s.ordered x)).trans s.toC := by
  apply Equiv.ext; intro i
  obtain ⟨a,rfl⟩ := (s.placedTw true x).surjective i
  rw [s.outputTw]
  simp only [Equiv.trans_apply,fromR,toC,placedTw,Equiv.symm_apply_apply]
  cases a with
  | inl p =>
    change s.orderTw false (.inl (s.shift false x p))=_
    change _=s.orderTw false (s.cc.symm (s.ordered x (s.rr (.inl (s.shift true x p)))))
    rw [s.on_left,Equiv.symm_apply_apply]
    unfold flip; simp; exact (s.move_twice true x p).symm
  | inr j =>
    change s.orderTw false (.inr j)=s.orderTw false (s.cc.symm (s.ordered x (s.rr (.inr j))))
    rw [s.on_right,Equiv.symm_apply_apply]

theorem spiral_injective : Function.Injective s.spiralPerm := by
  intro x y h; apply s.ordered_injective
  apply Equiv.ext; intro i
  have z := Equiv.congr_fun h (s.fromR.symm i)
  simpa only [s.spiral_transport,Equiv.trans_apply,Equiv.apply_symm_apply,Equiv.apply_eq_iff_eq] using z

theorem spiral_decode (r : Perm (Fin s.nTw)) :
    Pad.union (s.spiralPerm zeroBit) (s.spiralPerm (fun _=>true)) r ↔ ∃ x,s.spiralPerm x=r := by
  let g := (s.fromR.symm.trans r).trans s.toC.symm
  constructor
  · intro ok
    have su : s.respects g := by
      intro i
      have h := ok (s.fromR.symm i)
      rw [s.spiral_transport,s.spiral_transport] at h
      rcases h with h|h
      · left; simp [g,h]
      · right; simp [g,h]
    obtain ⟨x,eq⟩ := (s.respects_iff _).mp su
    refine ⟨x,Equiv.ext fun i => ?_⟩
    rw [s.spiral_transport,eq]; simp [g]
  · rintro ⟨x,rfl⟩ i
    have h := s.ordered_respects x (s.fromR i)
    rcases h with h|h
    · left; rw [s.spiral_transport,s.spiral_transport]; simp [h]
    · right; rw [s.spiral_transport,s.spiral_transport]; simp [h]

theorem spiral_common (x) : (s.spiralPerm x).sign=(s.spiralPerm zeroBit).sign := by
  rw [s.spiral_transport,s.spiral_transport]
  -- Transport between potentially different Fin types introduces the same sign on both sides.
  let a := s.fromR
  let b := s.toC
  have eq (p : Perm (Fin s.N)) :
      (a.trans p).trans b=(a.symm.permCongr p).trans (a.trans b) := by ext i; simp
  rw [eq,eq,Perm.sign_trans,Perm.sign_trans,Perm.sign_permCongr,Perm.sign_permCongr,s.positive,s.positive]

#print axioms spiral_iff
end
end PermanentMod.Event40.Schedule
