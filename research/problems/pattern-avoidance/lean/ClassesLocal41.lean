import ClassesBoard41
namespace PermanentMod.Frame41.Lanes
open Equiv Finset Event40 Event40.Schedule
noncomputable section
open scoped Classical
variable {v m k : ℕ} (s : Schedule v m) (τ : Perm (Fin k)) (owner : Fin k → Bool)

def plain (x : Fin v → Bool) (r : Bool) (z : Cell s k) :=
  s.off x (axis r (s.time z.1)) z.1*(2*k+1)+(laneAt s x r z.1 z.2).val
def wrap (x : Fin v → Bool) (z : Cell s k) := decide (laneAt s x false z.1 z.2 < z.2)

def Aligned (u w : Bool → ℕ) := (∀ r,u r<w r) ∨ (∀ r,w r<u r)

private theorem pack {a b c d L : ℕ} (h : a<c) (t : b<L) : a*L+b<c*L+d := by
  have e := Nat.mul_le_mul_right L (show a+1≤c from h)
  rw [Nat.add_mul,one_mul] at e; omega

private theorem old_inj (x r) : Function.Injective (s.coord x (axis r)) := by
  intro p q eq; apply (s.shift r x).injective; apply s.coord_injective r
  simpa only [s.coord_shift] using eq

private theorem old_aligned (x) (ok : s.independent x) (p q : s.Slot) (ne : p≠q) (eq : s.time p=s.time q) :
    Aligned (fun r => s.off x (axis r (s.time p)) p) (fun r => s.off x (axis r (s.time q)) q) := by
  have dr := (old_inj s x true).ne ne
  have dc := (old_inj s x false).ne ne
  have ng := s.internal_good x ok p q eq
  unfold inv row col at ng
  rcases lt_or_gt_of_ne dr with h|h
  · left; intro r
    have c : s.col x p<s.col x q := by rcases lt_or_gt_of_ne dc with c|c; exact c; exact False.elim (ng (Or.inl ⟨h,c⟩))
    cases r <;> first | simpa only [col,coord,eq,Nat.add_lt_add_iff_left] using c
                        | simpa only [coord,eq,Nat.add_lt_add_iff_left] using h
  · right; intro r
    have c : s.col x q<s.col x p := by rcases lt_or_gt_of_ne dc with c|c; exact False.elim (ng (Or.inr ⟨h,c⟩)); exact c
    cases r <;> first | simpa only [col,coord,eq,Nat.add_lt_add_iff_left] using c
                        | simpa only [coord,eq,Nat.add_lt_add_iff_left] using h

private theorem lane_mono (x) (p : s.Slot) (l t : Lane k) (h : l<t)
    (same : wrap s x (p,l)=wrap s x (p,t)) (r : Bool) : laneAt s x r p l < laneAt s x r p t := by
  cases r
  · have rot : rotor (k:=k) s x p=1 ∨ rotor (k:=k) s x p=finRotate _ := by
      rcases p with ⟨a,i⟩|g <;> simp only [rotor] <;> (try split) <;> simp
    rcases rot with eq|eq
    · simpa only [laneAt,Bool.false_eq_true,if_false,eq,Perm.one_apply] using h
    · change rotor s x p l<rotor s x p t
      simp only [wrap,laneAt,Bool.false_eq_true,if_false,eq] at same
      rw [eq]; change ((finRotate _ l).val)<((finRotate _ t).val)
      have last : l≠Fin.last (2*k) := by intro e; rw [e] at h; exact (not_lt_of_ge (Fin.le_last t)) h
      have lt' := finRotate_of_lt (Fin.val_lt_last last)
      have tne : t≠Fin.last (2*k) := by
        rintro rfl
        have pos : 0<2*k := by have := Fin.val_lt_last last; omega
        have un : ¬finRotate _ l<l := by change ¬(finRotate _ l).val<l.val; rw [coe_finRotate_of_ne_last last]; omega
        have wn : finRotate _ (Fin.last (2*k))<Fin.last (2*k) := by rw [finRotate_last]; exact pos
        simp only [un,wn,decide_false,decide_true] at same; contradiction
      rw [coe_finRotate_of_ne_last last,coe_finRotate_of_ne_last tne]; exact Nat.add_lt_add_right h 1
  · exact h

theorem plain_aligned (x) (ok : s.independent x) (p q : Cell s k) (ne : p≠q)
    (eq : s.time p.1=s.time q.1) (w : wrap s x p=wrap s x q) :
    Aligned (fun r => plain s x r p) (fun r => plain s x r q) := by
  rcases p with ⟨p,l⟩; rcases q with ⟨q,t⟩
  by_cases e : p=q
  · subst q; have d : l≠t := by intro a; exact ne (by rw [a])
    rcases lt_or_gt_of_ne d with h|h
    · left; intro r; exact Nat.add_lt_add_left (lane_mono s x p l t h w r) _
    · right; intro r; exact Nat.add_lt_add_left (lane_mono s x p t l h w.symm r) _
  · rcases old_aligned s x ok p q e eq with a|a
    · left; intro r; exact pack (a r) (laneAt s x r p l).isLt
    · right; intro r; exact pack (a r) (laneAt s x r q t).isLt

theorem plain_bound (x r) (z : Cell s k) : plain s x r z < radix v*(2*k+1) := by
  simpa [plain] using (pack (d:=0) (s.off_lt x (axis r (s.time z.1)) z.1) (laneAt s x r z.1 z.2).isLt)

def mark (x : Fin v → Bool) (r : Bool) (z : Cell s k) :=
  if active (axis r (s.time z.1)) then selected s owner x z.1 z.2 else none

theorem local_mark (x r z) : localKey s τ owner x r z.1 z.2 =
    match mark s owner x r z with
    | some i => radix v*(2*k+1)+(score τ (axis r (s.time z.1)) i).val
    | none => plain s x r z := by
  cases eq : selected s owner x z.1 z.2 <;> by_cases h : active (axis r (s.time z.1)) <;> simp [mark,localKey,plain,h,eq]

theorem selected_info {x z} {i : Fin k} (yes : selected s owner x z.1 z.2=some i) :
    (z : Cell s k).2.val=i.val ∧ ∃ w j, z.1=.inl ⟨w,j⟩ ∧ digit x w (s.time z.1)=false ∧
      portOwner (s.edge (s.time z.1/8)) w=some (owner i) := by
  rcases z with ⟨(⟨w,j⟩|g),l⟩ <;> unfold selected at yes <;> split_ifs at yes <;>
    simp_all [time]
  exact congrArg Fin.val yes.2

theorem owner_inj {ev : Option (Fin v×Fin v)} {w u : Fin v} {b : Bool}
    (a : portOwner ev w=some b) (c : portOwner ev u=some b) : w=u := by
  cases ev with
  | none => contradiction
  | some x =>
    dsimp [portOwner] at a c
    split_ifs at a c <;> simp_all

/-- Two marked lane points with the same owner and the same time come from one physical rail. -/
theorem same_slot {x p q i j} (a : selected s owner x p.1 p.2=some i)
    (b : selected s owner x q.1 q.2=some j) (t : s.time p.1=s.time q.1)
    (e : owner i=owner j) : (p : Cell s k).1=(q : Cell s k).1 := by
  obtain ⟨_,w,u,eq,_,c⟩ := selected_info s owner a
  obtain ⟨_,w',u',eq',_,c'⟩ := selected_info s owner b
  rw [t,e] at c
  have h := owner_inj c c'; subst w'
  rw [eq,eq'] at t ⊢
  have ii : u=u' := Fin.ext (Nat.add_left_cancel t)
  rw [ii]

theorem owner_good {x} {p q : Cell s k} {i j} (a : selected s owner x p.1 p.2=some i)
    (b : selected s owner x q.1 q.2=some j) (eq : s.time p.1=s.time q.1)
    (odd : s.time (p : Cell s k).1%2=1) (ok : s.independent x) : owner i=owner j := by
  obtain ⟨_,w,_,_,d,c⟩ := selected_info s owner a
  obtain ⟨_,u,_,_,d',c'⟩ := selected_info s owner b
  rw [←eq] at d' c'
  simp only [digit,odd,decide_true,Bool.xor_true,Bool.not_eq_false'] at d d'
  cases ev : s.edge (s.time p.1/8) with
  | none => rw [ev] at c; contradiction
  | some ab =>
    rw [ev] at c c'; have no := ok _ _ _ ev
    dsimp [portOwner] at c c'
    split_ifs at c c' <;> simp_all
end
end PermanentMod.Frame41.Lanes
