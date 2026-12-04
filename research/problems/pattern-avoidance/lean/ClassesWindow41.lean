import ClassesSeeds41
import ClassesStretch41
namespace PermanentMod.Frame41.Window
open Equiv Event40 Event40.Schedule
noncomputable section
open scoped Classical
variable {v m k : ℕ}
abbrev Pt := Fin 6 × Fin 3
def dt (p : Pt) := p.1.val+1
def ax (r : Bool) (p : Pt) := axis r (dt p)
def token (r : Bool) (p : Pt) : Fin 7 :=
  if p.2=2 then if dt p%2=1 then 6 else 5
  else if p.2=0 then if dt p%2=1 then 2 else 0
  else if dt p%2=0 then 3 else if ax r p=4 ∨ ax r p=5 then 1 else 4
def key (r : Bool) (p : Pt) := ax r p*8+(token r p).val
def Fits (τ : Perm (Fin k)) := ∃ u : Fin k → Pt, StrictMono (key true ∘ u) ∧
  ∀ i j,τ i<τ j ↔ key false (u i)<key false (u j)

section Local
variable (s : Schedule v m) (j : ℕ) (a b : Fin v) (ev : s.edge j=some (a,b))
include ev in
private theorem times (w : Fin v) (h : w=a ∨ w=b) (p : Pt) :
    8*s.first w ≤ 8*j+dt p ∧ 8*j+dt p < 8*s.first w+s.len w := by
  obtain ⟨_,la,ra,lb,rb⟩ := s.valid j a b ev
  have n := p.1.isLt; unfold dt len; rcases h with rfl|rfl <;> omega

def point (p : Pt) : s.Slot :=
  if p.2=2 then .inr ⟨8*j+dt p,by have := (s.valid j a b ev).2.2.1; have := s.bounded a; have := p.1.isLt; unfold dt; omega⟩
  else let w := if p.2=0 then a else b
       have hw : w=a ∨ w=b := by dsimp [w]; split <;> simp
       .inl ⟨w,⟨8*j+dt p-8*s.first w,by have := times s j a b ev w hw p; omega⟩⟩

theorem timestamp (p : Pt) : s.time (point s j a b ev p)=8*j+dt p := by
  unfold point; split
  · rfl
  · dsimp only [time]; have h : (if p.2=0 then a else b)=a ∨ (if p.2=0 then a else b)=b := by split <;> simp
    have := times s j a b ev _ h p; omega

private def scale (i : Fin 7) := (![8*a.val+1,8*a.val+3,8*a.val+4,8*b.val+1,8*b.val+4,8*v+5,8*v+6] : Fin 7 → ℕ) i
private theorem scale_mono (ab : a<b) : StrictMono (scale a b) := by
  apply Fin.strictMono_iff_lt_succ.mpr; intro i; fin_cases i <;> simp [scale] <;>
    have := a.isLt <;> have := b.isLt <;> change a.val<b.val at ab <;> omega

theorem shifted (r : Bool) (p : Pt) : axis r (8*j+dt p)=8*j+ax r p := by
  cases r <;> dsimp [axis,ax,colAxis,rowAxis] <;> omega

private theorem offset (bf : Buffered s) (x : Fin v → Bool) (ha : x a=true) (hb : x b=true) (r : Bool) (p : Pt) :
    s.off x (8*j+ax r p) (point s j a b ev p)=scale a b (token r p) := by
  have axb : 1≤ax r p ∧ ax r p≤7 := by
    have z := p.1.isLt; cases r <;> dsimp [ax,axis,dt,rowAxis,colAxis] <;> omega
  have timeb := p.1.isLt
  have mod8 : (8*j+ax r p)%8=ax r p := by omega
  have div8 : (8*j+ax r p)/8=j := by omega
  have sw : s.swapAt (8*j+ax r p)=(if ax r p=4 ∨ ax r p=5 then some (a,b) else none) := by
    simp [swapAt,mod8,div8,ev]
  have wireval (w : Fin v) (hw : w=a ∨ w=b) (on : x w=true) :
      s.wire x w (8*j+dt p) (8*j+ax r p)=decide (dt p%2=0) := by
    obtain ⟨_,la,ra,lb,rb⟩ := s.valid j a b ev
    have h1 : 8*j+ax r p≠8*s.first w := by rcases hw with rfl|rfl <;> omega
    have wlast := bf.2.1 w
    have ej := bf.2.2 _ _ _ ev
    have h2 : 8*j+ax r p≠8*s.last w+7 := by rcases hw with rfl|rfl <;> omega
    rcases (show dt p%2=0 ∨ dt p%2=1 by omega) with h|h <;> simp [wire,h1,h2,digit,on,h,show (8*j+dt p)%2=dt p%2 by omega]
  have ab := (s.valid j a b ev).1
  have odd : dt p%2=0 ∨ dt p%2=1 := by omega
  by_cases g : p.2=2
  · simp only [point,if_pos g,off,token]
    rcases odd with h|h <;> simp [h,g,scale,show (8*j+dt p)%2=dt p%2 by omega]
  · by_cases l : p.2=0
    · have ix : 8*s.first a+(8*j+dt p-8*s.first a)=8*j+dt p := by have := times s j a b ev a (Or.inl rfl) p; omega
      simp only [point,if_neg g,if_pos l,off,ix,wireval a (Or.inl rfl) ha,sw]
      rcases odd with h|h <;> by_cases test : ax r p=4 ∨ ax r p=5 <;> simp [h,g,l,token,scale,test,rail,ab.ne]
    · have ix : 8*s.first b+(8*j+dt p-8*s.first b)=8*j+dt p := by have := times s j a b ev b (Or.inr rfl) p; omega
      simp only [point,if_neg g,if_neg l,off,ix,wireval b (Or.inr rfl) hb,sw]
      rcases odd with h|h <;> by_cases test : ax r p=4 ∨ ax r p=5 <;> simp [h,g,l,token,scale,test,rail]

theorem compare_key (bf : Buffered s) (x : Fin v → Bool) (ha : x a=true) (hb : x b=true) (r : Bool) (p q : Pt) :
    s.coord x (axis r) (point s j a b ev p)<s.coord x (axis r) (point s j a b ev q) ↔ key r p<key r q := by
  have tp := timestamp s j a b ev p
  have tq := timestamp s j a b ev q
  have xp := shifted j r p
  have xq := shifted j r q
  have bp := (token r p).isLt
  have bq := (token r q).isLt
  rcases lt_trichotomy (ax r p) (ax r q) with h|h|h
  · exact iff_of_true (s.coord_before _ _ _ _ (by rw [tp,tq,xp,xq]; omega)) (by unfold key; omega)
  · unfold coord key; rw [tp,tq,xp,xq,offset s j a b ev bf x ha hb,offset s j a b ev bf x ha hb,h]
    simp only [Nat.add_lt_add_iff_left]; exact (scale_mono a b (s.valid j a b ev).1).lt_iff_lt
  · exact iff_of_false (not_lt_of_gt (s.coord_before _ _ _ _ (by rw [tq,tp,xq,xp]; omega))) (by unfold key; omega)
private def embed (x : Fin v → Bool) (z : Pt) :=
  s.rr (.inl (s.shift true x (point s j a b ev z)))

private theorem axis_order (r : Bool) (x : Fin v → Bool) (p q : s.Slot) :
    s.numbering r (s.shift r x p)<s.numbering r (s.shift r x q) ↔
      s.coord x (axis r) p<s.coord x (axis r) q := by
  rw [s.numbering_lt,s.coord_shift,s.coord_shift]

private theorem image_at (x : Fin v → Bool) (p : s.Slot) :
    s.ordered x (s.rr (.inl (s.shift true x p)))=s.cc (.inl (s.shift false x p)) := by
  rw [s.on_left]; unfold Schedule.flip; simp only [Equiv.trans_apply]
  have h : s.shift true x (s.shift true x p)=p := s.move_twice true x p
  rw [h]

include ev in
theorem violation_contains (bf : Buffered s) {τ : Perm (Fin k)} (fits : Fits τ) (x : Fin v → Bool)
    (ha : x a=true) (hb : x b=true) : Occ τ (s.ordered x) := by
  obtain ⟨u,hr,hc⟩ := fits
  refine ⟨fun i => embed s j a b ev x (u i),?_,?_⟩
  · intro i l il
    change s.numbering true _ < s.numbering true _
    rw [axis_order,compare_key s j a b ev bf x ha hb]; exact hr il
  · intro i l; dsimp only [embed]; rw [image_at,image_at]
    change _ ↔ s.numbering false _ < s.numbering false _
    rw [axis_order,compare_key s j a b ev bf x ha hb]; exact hc i l
end Local

theorem trans {h n} {η : Perm (Fin h)} {τ : Perm (Fin k)} {p : Perm (Fin n)}
    (a : Occ η τ) (b : Occ τ p) : Occ η p := by
  obtain ⟨u,mu,hu⟩ := a; obtain ⟨w,mw,hw⟩ := b
  exact ⟨w ∘ u,mw.comp mu,fun i j => (hu i j).trans (hw (u i) (u j))⟩

theorem reduction {τ : Perm (Fin k)} (contains : Occ dec3 τ) (fits : Fits τ)
    (s : Schedule v m) (bf : Buffered s) : SparseBinary s.matrix ∧ perAvoid (Avoid τ) s.matrix=(s.count:ℤ) ∧
      detAvoid (Avoid τ) s.matrix=(s.count:ℤ) := by
  have accept (x) : Avoid τ (s.ordered x) ↔ s.independent x := by
    constructor
    · intro h j a b ev both
      exact h (violation_contains s j a b ev bf fits x both.1 both.2)
    · intro ok hit
      exact (seed321 _).mpr ((s.free_iff x).mpr ok) (trans contains hit)
  exact count_union s.ordered _ _ _ _ s.ordered_injective s.respects_iff accept s.positive

#print axioms violation_contains
#print axioms reduction

end
end PermanentMod.Frame41.Window
