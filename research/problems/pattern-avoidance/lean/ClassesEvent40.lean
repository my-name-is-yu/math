import Classes39
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum

namespace PermanentMod.Event40

/-- Ordered horizontal bars, inclusive lifetimes, and vertical edge events.
An empty event can give an isolated vertex a private nonempty lifetime. -/
structure Schedule (v m : ℕ) where
  first : Fin v → ℕ
  last : Fin v → ℕ
  span : ∀ a, first a ≤ last a
  bounded : ∀ a, last a < m
  edge : ℕ → Option (Fin v × Fin v)
  valid : ∀ j a b, edge j = some (a,b) →
    a<b ∧ first a ≤ j ∧ j ≤ last a ∧ first b ≤ j ∧ j ≤ last b
  visible : ∀ j a b w, edge j = some (a,b) → a<w → w<b →
    ¬ (first w ≤ j ∧ j ≤ last w)

namespace Schedule
variable {v m : ℕ} (s : Schedule v m)

def independent (x : Fin v → Bool) : Prop :=
  ∀ j a b, s.edge j=some (a,b) → ¬(x a=true ∧ x b=true)

def len (a : Fin v) := 8*(s.last a-s.first a)+7
abbrev Slot := (Σ a : Fin v, Fin (s.len a)) ⊕ Fin (8*m)

def time : s.Slot → ℕ
  | .inl ⟨a,i⟩ => 8*s.first a+i
  | .inr t => t

-- A double change of rail order is made on axes 8j+4 and 8j+5.
def swapAt (axis : ℕ) := if axis%8=4 ∨ axis%8=5 then s.edge (axis/8) else none

def rail (ev : Option (Fin v × Fin v)) (w : Fin v) (b : Bool) : ℕ :=
  if b then 8*w.val+1 else
  match ev with
  | some (a,z) => if w=z then 8*a.val+3 else 8*w.val+4
  | none => 8*w.val+4

def digit (x : Fin v → Bool) (w : Fin v) (t : ℕ) := xor (x w) (decide (t%2=1))
def wire (x : Fin v → Bool) (w : Fin v) (t ax : ℕ) :=
  if ax=8*s.first w ∨ ax=8*s.last w+7 then false else digit x w t

private theorem wire_live {ax : ℕ} {a b} (sw : s.swapAt ax = some (a,b)) (x w t) :
    s.wire x w t ax = digit x w t := by
  unfold swapAt at sw
  split at sw
  · rename_i phase
    unfold wire; rw [if_neg (by omega)]
  · contradiction

def radix (v : ℕ) := 8*v+8

def off (x : Fin v → Bool) (axis : ℕ) : s.Slot → ℕ
  | .inl ⟨w,i⟩ => rail (s.swapAt axis) w (s.wire x w (8*s.first w+i) axis)
  | .inr t => 8*v+5+t.val%2

def rowAxis (t : ℕ) := t+t%2
def colAxis (t : ℕ) := t+(1-t%2)
def coord (x : Fin v → Bool) (axis : ℕ → ℕ) (p : s.Slot) :=
  axis (s.time p)*radix v+s.off x (axis (s.time p)) p
abbrev row (x : Fin v → Bool) := s.coord x rowAxis
abbrev col (x : Fin v → Bool) := s.coord x colAxis

def inv (x : Fin v → Bool) (p q : s.Slot) :=
  (s.row x p < s.row x q ∧ s.col x q < s.col x p) ∨
  (s.row x q < s.row x p ∧ s.col x p < s.col x q)

def clear (x : Fin v → Bool) := ¬∃ p q r : s.Slot,
  s.inv x p q ∧ s.inv x q r ∧ s.inv x p r

theorem rail_lt {ev : Option (Fin v × Fin v)} {w : Fin v} {b} :
    rail ev w b < 8*v+5 := by
  have := w.isLt
  cases b <;> cases ev with
  | none => simp [rail]; omega
  | some z =>
    obtain ⟨a,c⟩ := z
    have := a.isLt
    simp [rail]; (first | split_ifs | skip) <;> omega

theorem off_lt (x axis p) : s.off x axis p < radix v := by
  cases p with
  | inl z => obtain ⟨a,i⟩ := z; exact lt_trans rail_lt (by unfold radix; omega)
  | inr t => dsimp [off,radix]; omega

theorem coord_before (x axis p q) (lt : axis (s.time p)<axis (s.time q)) :
    s.coord x axis p < s.coord x axis q := by
  have o := s.off_lt x (axis (s.time p)) p
  have h : (axis (s.time p)+1)*radix v ≤ axis (s.time q)*radix v :=
    Nat.mul_le_mul_right _ lt
  unfold coord; rw [Nat.add_mul,one_mul] at h; omega

theorem remote (x p q) (h : s.time p+1<s.time q) : ¬s.inv x p q := by
  have hr := s.coord_before x rowAxis p q (by unfold rowAxis; omega)
  have hc := s.coord_before x colAxis p q (by unfold colAxis; omega)
  unfold inv row col; omega

private theorem lives (a : Fin v) (i : Fin (s.len a)) :
    s.first a ≤ (8*s.first a+i.val)/8 ∧ (8*s.first a+i.val)/8 ≤ s.last a := by
  have hi := i.isLt
  have hs := s.span a
  unfold len at hi; omega

private theorem rail_order {a b : Fin v} {aa bb : Bool} {ev : Option (Fin v × Fin v)}
    (lt : a<b)
    (allowed : ∀ l h, ev=some (l,h) → l<h ∧ ¬(l<a ∧ a<h))
    (safe : ¬(ev=some (a,b) ∧ aa=false ∧ bb=false)) :
    rail ev a aa < rail ev b bb := by
  have ab : a.val < b.val := lt
  cases ev with
  | none => cases aa <;> cases bb <;> simp [rail] <;> omega
  | some z =>
    obtain ⟨l,h⟩ := z
    obtain ⟨lh, gap⟩ := allowed l h rfl
    have lv : l.val < h.val := lh
    by_cases isB : b=h
    · subst h
      by_cases isA : a=l
      · subst l
        cases aa <;> cases bb <;> simp_all [rail,ne_of_lt lt]; omega
      · have al : a.val < l.val := by
          have hna : ¬ l.val<a.val := fun hl => gap ⟨hl,lt⟩
          have ne : l.val ≠ a.val := fun eq => isA (Fin.ext eq.symm)
          omega
        cases aa <;> cases bb <;> simp [rail,ne_of_lt lt] <;> omega
    · cases aa <;> cases bb <;> simp [rail,isB] <;> (first | split_ifs | skip) <;> subst_vars <;> omega

private theorem same_axis {axis : ℕ → ℕ} {p q : s.Slot} {x : Fin v → Bool}
    (ht : s.time p=s.time q) :
    s.coord x axis p < s.coord x axis q ↔
      s.off x (axis (s.time p)) p < s.off x (axis (s.time q)) q := by
  simp [coord,ht]

private theorem swap_source {ax t : ℕ} {a b} (range : t≤ax ∧ ax≤t+1)
    (sw : s.swapAt ax = some (a,b)) : s.edge (t/8) = some (a,b) := by
  unfold swapAt at sw
  split at sw
  · rename_i test
    have : ax/8=t/8 := by omega
    rwa [this] at sw
  · contradiction

private theorem order_regular (x : Fin v → Bool) (ok : s.independent x)
    {a b : Fin v} (lt : a<b) (i : Fin (s.len a)) {t ax : ℕ}
    (time : t=8*s.first a+i) (odd : t%2=1) (range : t≤ax ∧ ax≤t+1) :
    rail (s.swapAt ax) a (s.wire x a t ax) < rail (s.swapAt ax) b (s.wire x b t ax) := by
  apply rail_order lt
  · intro l r sw
    have e := s.swap_source range sw
    exact ⟨(s.valid _ _ _ e).1,fun ⟨u,v⟩ => s.visible _ _ _ _ e u v (time ▸ s.lives a i)⟩
  · rintro ⟨sw,ha,hb⟩
    rw [s.wire_live sw] at ha hb
    have ex := ok _ _ _ (s.swap_source range sw)
    cases hx : x a <;> cases hy : x b <;> simp_all [digit]

private theorem even_sw (t : ℕ) (even : t%2=0) :
    s.swapAt (rowAxis t)=s.swapAt (colAxis t) := by
  unfold swapAt rowAxis colAxis
  split_ifs <;> first | rfl | (congr 1; omega)

private theorem regular_no_inv (x : Fin v → Bool) (ok : s.independent x)
    (a b : Fin v) (i : Fin (s.len a)) (j : Fin (s.len b))
    (ht : 8*s.first a+i.val=8*s.first b+j.val) (lt : a<b) :
    ¬s.inv x (.inl ⟨a,i⟩) (.inl ⟨b,j⟩) := by
  let t := 8*s.first a+i.val
  have tm : s.time (.inl ⟨a,i⟩)=s.time (.inl ⟨b,j⟩) := ht
  unfold inv row col
  simp only [s.same_axis tm,s.same_axis tm.symm,off,time,←ht]
  change ¬((_ < _ ∧ _ < _) ∨ (_ < _ ∧ _ < _))
  by_cases ev : t%2=0
  · have h := s.even_sw t ev
    dsimp [t] at h
    cases ee : s.swapAt (colAxis t) with
    | some z =>
      obtain ⟨u,v⟩ := z
      have rr : s.swapAt (rowAxis t)=some (u,v) := h.trans ee
      dsimp [t] at rr ee
      simp only [s.wire_live rr,s.wire_live ee,rr,ee]; omega
    | none =>
      have rr := h.trans ee
      dsimp [t] at rr ee
      simp only [rr,ee]
      have nn (e f : Bool) : rail none a e < rail none b f := by
        have ab : a.val < b.val := lt
        cases e <;> cases f <;> simp [rail] <;> omega
      exact fun hh => hh.elim (fun hh => (not_lt_of_gt (nn _ _)) hh.2)
        (fun hh => (not_lt_of_gt (nn _ _)) hh.1)
  · have h1 := s.order_regular x ok lt i (t:=t) (ax:=rowAxis t) rfl (by omega)
      (by unfold rowAxis; omega)
    have h2 := s.order_regular x ok lt i (t:=t) (ax:=colAxis t) rfl (by omega)
      (by unfold colAxis; omega)
    dsimp [t] at h1 h2
    omega

theorem internal_good (x : Fin v → Bool) (ok : s.independent x) (p q : s.Slot)
    (tm : s.time p=s.time q) : ¬s.inv x p q := by
  rcases p with ⟨a,i⟩|g <;> rcases q with ⟨b,j⟩|k
  · rcases lt_trichotomy a b with h|h|h
    · exact s.regular_no_inv x ok a b i j tm h
    · subst b
      have ti : i.val=j.val := by change 8*s.first a+i.val=8*s.first a+j.val at tm; omega
      have := Fin.ext ti; subst j; simp [inv]
    · have h' := s.regular_no_inv x ok b a j i tm.symm h
      unfold inv at *; tauto
  · unfold inv row col
    simp only [s.same_axis tm,s.same_axis tm.symm,off]
    have h1 := @rail_lt v (s.swapAt (colAxis (s.time (.inl ⟨a,i⟩)))) a (s.wire x a (8*s.first a+i) (colAxis (s.time (.inl ⟨a,i⟩))))
    have h2 := @rail_lt v (s.swapAt (rowAxis (s.time (.inl ⟨a,i⟩)))) a (s.wire x a (8*s.first a+i) (rowAxis (s.time (.inl ⟨a,i⟩))))
    omega
  · unfold inv row col
    simp only [s.same_axis tm,s.same_axis tm.symm,off]
    have h1 := @rail_lt v (s.swapAt (colAxis (s.time (.inl ⟨b,j⟩)))) b (s.wire x b (8*s.first b+j) (colAxis (s.time (.inl ⟨b,j⟩))))
    have h2 := @rail_lt v (s.swapAt (rowAxis (s.time (.inl ⟨b,j⟩)))) b (s.wire x b (8*s.first b+j) (rowAxis (s.time (.inl ⟨b,j⟩))))
    omega
  · have : g=k := Fin.ext tm
    subst k; simp [inv]

theorem clear_of_independent (x : Fin v → Bool) (ok : s.independent x) : s.clear x := by
  rintro ⟨a,b,c,ab,bc,ac⟩
  have near (p q) (h : s.inv x p q) : s.time p ≤ s.time q+1 ∧ s.time q ≤ s.time p+1 := by
    have h' : s.inv x q p := by unfold inv at *; tauto
    exact ⟨by by_contra! no; exact s.remote x q p no h',
           by by_contra! no; exact s.remote x p q no h⟩
  have n1 := near _ _ ab
  have n2 := near _ _ bc
  have n3 := near _ _ ac
  have u : s.time a≠s.time b := fun eq => s.internal_good x ok a b eq ab
  have v : s.time b≠s.time c := fun eq => s.internal_good x ok b c eq bc
  exact s.internal_good x ok a c (by omega) ac

private def port (a : Fin v) (j : ℕ) (l : s.first a≤j) (r : j≤s.last a) : Fin (s.len a) :=
  ⟨8*j+3-8*s.first a,by unfold len; omega⟩

private theorem port_time (a : Fin v) (j : ℕ) (l r) :
    s.time (.inl ⟨a,s.port a j l r⟩)=8*j+3 := by
  dsimp [time,port]; omega

private theorem prior_inv (x : Fin v → Bool) (j : ℕ) (a : Fin v) (l r) (gj : 8*j+2<8*m) :
    s.inv x (.inr ⟨8*j+2,gj⟩) (.inl ⟨a,s.port a j l r⟩) := by
  left
  constructor
  · apply s.coord_before
    rw [s.port_time]
    change rowAxis (8*j+2)<rowAxis (8*j+3)
    unfold rowAxis; omega
  · unfold col coord
    rw [s.port_time]
    change colAxis (8*j+3)*radix v + rail _ a _ <
      colAxis (8*j+2)*radix v + (8*v+5+(8*j+2)%2)
    have eq : colAxis (8*j+3)=colAxis (8*j+2) := by unfold colAxis; omega
    rw [eq,Nat.add_lt_add_iff_left]
    exact lt_of_lt_of_le rail_lt (Nat.le_add_right _ _)

theorem internal_bad (x : Fin v → Bool) (j : ℕ) (a b : Fin v)
    (e : s.edge j=some (a,b)) (ha : x a=true) (hb : x b=true) :
    ∃ p q, s.time p=8*j+3 ∧ s.time q=8*j+3 ∧ s.inv x p q ∧
      (.inl ⟨a,s.port a j (s.valid _ _ _ e).2.1 (s.valid _ _ _ e).2.2.1⟩ : s.Slot)=p ∧
      (.inl ⟨b,s.port b j (s.valid _ _ _ e).2.2.2.1 (s.valid _ _ _ e).2.2.2.2⟩ : s.Slot)=q := by
  obtain ⟨ab,la,ra,lb,rb⟩ := s.valid _ _ _ e
  let p : s.Slot := .inl ⟨a,s.port a j la ra⟩
  let q : s.Slot := .inl ⟨b,s.port b j lb rb⟩
  have tp : s.time p=8*j+3 := s.port_time ..
  have tq : s.time q=8*j+3 := s.port_time ..
  have tm := tp.trans tq.symm
  have gj : 8*j+2<8*m := by have := s.bounded a; omega
  have eqa : digit x a (8*j+3)=false := by simp [digit,ha,show (8*j+3)%2=1 by omega]
  have eqb : digit x b (8*j+3)=false := by simp [digit,hb,show (8*j+3)%2=1 by omega]
  have sr : s.swapAt (rowAxis (8*j+3))=some (a,b) := by
    unfold swapAt rowAxis
    simp [show (8*j+3)%2=1 by omega,show (8*j+3+1)%8=4 by omega,
      show (8*j+3+1)/8=j by omega,e]
  have sc : s.swapAt (colAxis (8*j+3))=none := by
    unfold swapAt colAxis
    simp [show (8*j+3)%2=1 by omega,show (8*j+3)%8=3 by omega]
  have rev : s.inv x p q := by
    right
    unfold row col
    rw [s.same_axis tm.symm,s.same_axis tm]
    change rail (s.swapAt (rowAxis (s.time q))) b (s.wire x b (s.time q) (rowAxis (s.time q))) <
        rail (s.swapAt (rowAxis (s.time p))) a (s.wire x a (s.time p) (rowAxis (s.time p))) ∧
      rail (s.swapAt (colAxis (s.time p))) a (s.wire x a (s.time p) (colAxis (s.time p))) <
        rail (s.swapAt (colAxis (s.time q))) b (s.wire x b (s.time q) (colAxis (s.time q)))
    rw [tp,tq,s.wire_live sr,s.wire_live sr,sr,sc,eqa,eqb]
    have nn (e f : Bool) : rail none a e < rail none b f := by
      have lt : a.val < b.val := ab
      cases e <;> cases f <;> simp [rail] <;> omega
    refine ⟨?_,nn _ _⟩
    simp [rail,ne_of_lt ab]
  exact ⟨p,q,tp,tq,rev,rfl,rfl⟩

theorem violation_forces (x : Fin v → Bool) (j : ℕ) (a b : Fin v)
    (e : s.edge j=some (a,b)) (ha : x a=true) (hb : x b=true) : ¬s.clear x := by
  obtain ⟨ab,la,ra,lb,rb⟩ := s.valid _ _ _ e
  have gj : 8*j+2<8*m := by have := s.bounded a; omega
  obtain ⟨p,q,tp,tq,rev,pa,qb⟩ := s.internal_bad x j a b e ha hb
  exact fun no => no ⟨.inr ⟨8*j+2,gj⟩,p,q,pa ▸ s.prior_inv x j a la ra gj,
     rev,qb ▸ s.prior_inv x j b lb rb gj⟩

theorem clear_iff (x : Fin v → Bool) : s.clear x ↔ s.independent x := by
  refine ⟨?_,s.clear_of_independent x⟩
  rintro ok j a b e ⟨ha,hb⟩
  exact s.violation_forces x j a b e ha hb ok

#print axioms clear_iff

end Schedule
end PermanentMod.Event40
