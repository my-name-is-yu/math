import ClassesDrawing40
namespace PermanentMod.Frame41
open Event40 Event40.Schedule
noncomputable section
open scoped Classical
variable {v m : ℕ} (s : Schedule v m)

/-- Only steps 3j+1 carry constraints. The two blank phases separate synchronized wire caps from tests. -/
def stretch : Schedule v (3*m) where
  first w := 3*s.first w
  last w := 3*s.last w+2
  span w := by have := s.span w; omega
  bounded w := by have := s.bounded w; omega
  edge j := if j%3=1 then s.edge (j/3) else none
  valid j a b ev := by
    split at ev
    · obtain ⟨ab,al,ar,bl,br⟩ := s.valid _ _ _ ev
      exact ⟨ab,by omega,by omega,by omega,by omega⟩
    · contradiction
  visible j a b w ev aw wb atw := by
    split at ev
    · exact s.visible _ _ _ _ ev aw wb ⟨by omega,by omega⟩
    · contradiction

theorem stretch_count : (stretch s).count=s.count := by
  apply Fintype.card_congr
  refine Equiv.subtypeEquivRight (fun x => ⟨?_,?_⟩)
  · intro a j u w ev
    apply a (3*j+1) u w
    simpa [stretch,show (3*j+1)%3=1 by omega,show (3*j+1)/3=j by omega] using ev
  · intro a j u w ev
    change (if j%3=1 then s.edge (j/3) else none)=_ at ev
    split at ev
    · exact a _ _ _ ev
    · contradiction

theorem stretch_size : (stretch s).size ≤ 4*(s.N+2) := by
  have eql := (stretch s).size321
  have eqb := s.size321
  unfold Schedule.N at eql eqb ⊢
  have bound (a : Fin v) : 8*((stretch s).last a-(stretch s).first a)+7 ≤ 4*(8*(s.last a-s.first a)+7) := by
    have := s.span a; change 8*(3*s.last a+2-3*s.first a)+7≤_; omega
  have hl := Finset.sum_le_sum (s:=Finset.univ) (fun a _ => bound a)
  rw [←Finset.mul_sum] at hl
  omega

def Buffered : Prop := (∀ w, s.first w%3=0) ∧ (∀ w,s.last w%3=2) ∧
  ∀ j a b,s.edge j=some (a,b) → j%3=1

theorem stretch_buffered : Buffered (stretch s) := by
  refine ⟨fun w => by change (3*s.first w)%3=0; omega,
    fun w => by change (3*s.last w+2)%3=2; omega,?_⟩
  intro j a b ev
  change (if j%3=1 then s.edge (j/3) else none)=_ at ev
  split at ev <;> simp_all
end
end PermanentMod.Frame41
