import ClassesTwist40
namespace PermanentMod.Event40.Schedule
open Equiv Finset Classes39.Spiral
noncomputable section
open scoped Classical
variable {v m : ℕ} (s : Schedule v m)

private theorem forward_keys {a b : ℕ} (ab : a<b) (r c : Bool)
    (row : rowAxis a<rowAxis b → (r=true ↔ rowAxis a%4<2))
    (col : colAxis a<colAxis b → (c=true ↔ colAxis a%4<2)) :
    forward (a%4) r c (decide (b=a+1))=true := by
  have phases : a%4=0 ∨ a%4=1 ∨ a%4=2 ∨ a%4=3 := by omega
  rcases phases with h|h|h|h <;> cases r <;> cases c <;> simp_all [rowAxis,colAxis,forward] <;> omega

private theorem different (x) (p q : s.Carrier) (h : s.cell p<s.cell q) :
    forward (s.cell p%4) (decide (s.tw true x p<s.tw true x q))
      (decide (s.tw false x p<s.tw false x q)) (decide (s.cell q=s.cell p+1))=true := by
  apply forward_keys h <;> intro a
  · simpa [axis] using (s.tw_earlier true x p q a).1
  · simpa [axis] using (s.tw_earlier false x p q a).1

private theorem raw_inj (r x) : Function.Injective (s.raw r x) := by
  intro p q h
  have axes : axis r (s.cell p)=axis r (s.cell q) := by
    rcases lt_trichotomy (axis r (s.cell p)) (axis r (s.cell q)) with l|e|g
    · exact False.elim ((s.raw_before r x p q l).ne h)
    · exact e
    · exact False.elim ((s.raw_before r x q p g).ne h.symm)
  have e := (s.tw_same r x p q axes).2.mpr h
  apply (s.placedTw r x).injective
  apply le_antisymm <;> apply le_of_not_gt
  · intro lt; have := (s.placed_lt r x q p).mp lt; omega
  · intro lt; have := (s.placed_lt r x p q).mp lt; omega

private theorem same_good (x) (ok : s.independent x) (p q : s.Carrier) (tm : s.cell p=s.cell q) :
    s.raw true x p<s.raw true x q ↔ s.raw false x p<s.raw false x q := by
  rcases p with p|i <;> rcases q with q|j
  · have ni := s.internal_good x ok p q tm
    by_cases eq : p=q
    · subst q; simp
    have a := s.raw_inj true x |>.ne (show (Sum.inl p : s.Carrier)≠.inl q from fun z => eq (Sum.inl.inj z))
    have b := s.raw_inj false x |>.ne (show (Sum.inl p : s.Carrier)≠.inl q from fun z => eq (Sum.inl.inj z))
    change s.row x p≠s.row x q at a
    change s.col x p≠s.col x q at b
    change s.row x p<s.row x q ↔ s.col x p<s.col x q
    unfold inv at ni; omega
  · have := s.slot_bound p; dsimp [cell] at tm; omega
  · have := s.slot_bound q; dsimp [cell] at tm; omega
  · simp [raw,cell,placedOff]

private theorem same_rule (x) (ok : s.independent x) (p q : s.Carrier)
    (t : s.cell p=s.cell q) (row : s.tw true x p<s.tw true x q) :
    (s.tw false x p<s.tw false x q ↔ s.cell p%2=0) := by
  have ab := s.same_good x ok p q t
  have ba := s.same_good x ok q p t.symm
  have hr := (s.tw_same true x p q (congrArg _ t)).1.mp row
  have hc := (s.tw_same false x p q (congrArg _ t)).1
  dsimp [axis,rowAxis,colAxis] at hr hc
  rw [hc]
  split_ifs at hr ⊢ <;> omega

theorem pair_rule (x) (ok : s.independent x) (p q : s.Carrier)
    (rw' : s.tw true x p<s.tw true x q) :
    pairOK (s.cell p) (s.cell q) (decide (s.tw false x p<s.tw false x q))=true := by
  by_cases eq : s.cell p=s.cell q
  · simp only [pairOK,if_pos eq,beq_iff_eq]
    simp only [s.same_rule x ok p q eq rw']
  · rw [pairOK,if_neg eq]
    split_ifs with t
    · simpa [rw'] using s.different x p q t
    · have ne : s.tw false x p≠s.tw false x q := by
        rintro h
        have : s.placedTw false x p=s.placedTw false x q := by
          apply le_antisymm <;> apply le_of_not_gt
          · intro l; have := (s.placed_lt false x q p).mp l; omega
          · intro l; have := (s.placed_lt false x p q).mp l; omega
        have := (s.placedTw false x).injective this
        subst q; omega
      have comp : decide (s.tw false x q<s.tw false x p)= !decide (s.tw false x p<s.tw false x q) := by
        rcases lt_or_gt_of_ne ne with h|h <;> simp [h,not_lt_of_gt h]
      simpa [not_lt_of_gt rw',comp] using s.different x q p (by omega)

def avoids3412 {k : ℕ} (f : Perm (Fin k)) := ¬∃ i j l h, i<j ∧ j<l ∧ l<h ∧
  f i<f j ∧ f l<f h ∧ f h<f i

theorem accepts (x) (ok : s.independent x) : avoids3412 (s.spiralPerm x) := by
  rintro ⟨i,j,k,l,ij,jk,kl,a,b,c⟩
  obtain ⟨i,rfl⟩ := (s.placedTw true x).surjective i
  obtain ⟨j,rfl⟩ := (s.placedTw true x).surjective j
  obtain ⟨k,rfl⟩ := (s.placedTw true x).surjective k
  obtain ⟨l,rfl⟩ := (s.placedTw true x).surjective l
  simp only [s.outputTw,s.placed_lt] at ij jk kl a b c
  have ac := lt_trans b c
  have cd := lt_trans c a
  have h12 := s.pair_rule x ok i j ij
  have h13 := s.pair_rule x ok i k (lt_trans ij jk)
  have h14 := s.pair_rule x ok i l (lt_trans ij (lt_trans jk kl))
  have h23 := s.pair_rule x ok j k jk
  have h24 := s.pair_rule x ok j l (lt_trans jk kl)
  have h34 := s.pair_rule x ok k l kl
  have no := no_spiral_conflict (s.cell i) (s.cell j) (s.cell k) (s.cell l)
  simp only [a,b,not_lt_of_gt ac,not_lt_of_gt c,not_lt_of_gt (lt_trans ac a),not_lt_of_gt cd,
    decide_true,decide_false] at h12 h13 h14 h23 h24 h34
  simp [conflict,allowed,h12,h13,h14,h23,h24,h34] at no

end
end PermanentMod.Event40.Schedule
