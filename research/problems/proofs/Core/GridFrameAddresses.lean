import Core.GridFrameClean
import Core.GridFrameInsert
namespace CyclicGrid.Frame
open Finset Equiv Pins
noncomputable section
open Classical
variable {k q : ℕ}

abbrev Loc (k q : ℕ) := Ends k × Fin q × Fin 4
abbrev Count (k q : ℕ) := k*(8*q)
def off (s : Bool) (l : Fin q) (z : Fin 4) : Fin (8*q) :=
  ⟨if s then 8*q-1-(4*l.val+z.val) else 4*l.val+z.val,by
    have := l.isLt;have := z.isLt;split <;> omega⟩
def addr (e : Ends k) (l : Fin q) (z : Fin 4) : Fin (Count k q) := finProdFinEquiv (e.1,off e.2 l z)

theorem strip_lt {e f : Ends k} (lt : e.1<f.1) (i j : Fin q) (u v : Fin 4) :
    addr e i u<addr f j v := by
  change (off e.2 i u).val+8*q*e.1.val < (off f.2 j v).val+8*q*f.1.val
  have h := Nat.mul_le_mul_left (8*q) lt
  rw [Nat.mul_succ] at h
  have l := (off e.2 i u).isLt;omega
theorem same_strip {e f : Ends k} (eq : e.1=f.1) (i j : Fin q) (u v : Fin 4) :
    addr e i u<addr f j v ↔ off e.2 i u<off f.2 j v := by
  change (off e.2 i u).val+8*q*e.1.val < (off f.2 j v).val+8*q*f.1.val ↔ (off e.2 i u).val < (off f.2 j v).val
  rw [eq,Nat.add_lt_add_iff_right]

def place (k q : ℕ) : Loc k q ≃ Fin (Count k q) := Equiv.ofBijective (fun p => addr p.1 p.2.1 p.2.2) (by
  have inj : Function.Injective (fun p : Loc k q => addr p.1 p.2.1 p.2.2) := by
    rintro ⟨⟨r,s⟩,i,u⟩ ⟨⟨v,b⟩,j,w⟩ eq
    have e := finProdFinEquiv.injective eq
    change (r,off s i u)=(v,off b j w) at e
    obtain ⟨rfl,f⟩ := Prod.mk.inj e
    have h := congrArg Fin.val f
    have := i.isLt;have := j.isLt;have := u.isLt;have := w.isLt
    cases s <;> cases b <;> simp only [off,Fin.val_mk,Bool.false_eq_true,↓reduceIte] at h
    all_goals first | (congr 3 <;> apply Fin.ext <;> omega) | omega
  have hc : Fintype.card (Loc k q)=Fintype.card (Fin (Count k q)) := by simp [Loc,Ends,Count];ring
  exact (Fintype.bijective_iff_injective_and_card ..).mpr ⟨inj,hc⟩)

theorem blocks_separate {i j : Fin q} (ne : i≠j) (e f : Ends k) :
    (∀ u v,addr e i u<addr f j v) ∨ (∀ u v,addr f j v<addr e i u) := by
  rcases lt_trichotomy e.1 f.1 with lt|eq|gt
  · exact Or.inl (strip_lt lt i j)
  · have ii:=i.isLt;have jj:=j.isLt
    have lo (s s' : Bool) (v : Fin 4) := (off s i v).isLt
    have nn : i.val≠j.val := fun z => ne (Fin.ext z)
    cases a : e.2 <;> cases b : f.2 <;> rcases lt_or_gt_of_ne nn with h|h
    all_goals first | (left;intro u v;apply (same_strip eq ..).mpr;change (off _ _ _).val < (off _ _ _).val;
                       have := u.isLt;have := v.isLt;simp [off,a,b];omega) |
                      (right;intro u v;apply (same_strip eq.symm ..).mpr;change (off _ _ _).val < (off _ _ _).val;
                       have := u.isLt;have := v.isLt;simp [off,a,b];omega)
  · exact Or.inr (fun u v => strip_lt gt j i v u)
def blocks (k q : ℕ) : Blocks k q (Count k q) where
  atPos := fun i e => addr e i
  disjoint := fun _ _ e f ne => blocks_separate ne e f

def slots (k q : ℕ) : Slots k (Count k q) where
  band := fun i => (finProdFinEquiv.symm i : Fin k × Fin (8*q)).1
  mono := fun _ _ h => Nat.div_le_div_right h
  gap := fun r => 8*q*r.val+4*q
  ordered := fun i j h => Nat.add_le_add_right (Nat.mul_le_mul_left _ h) _
  before := by
    intro z r h;obtain ⟨⟨i,u⟩,rfl⟩ := finProdFinEquiv.surjective z
    change (finProdFinEquiv.symm (finProdFinEquiv (i,u))).1<r at h
    simp only [Equiv.symm_apply_apply] at h
    change u.val+8*q*i.val < 8*q*r.val+4*q
    have le := Nat.mul_le_mul_left (8*q) h;rw [Nat.mul_succ] at le
    have := u.isLt;omega
  afterG := by
    intro z r h;obtain ⟨⟨i,u⟩,rfl⟩ := finProdFinEquiv.surjective z
    change r<(finProdFinEquiv.symm (finProdFinEquiv (i,u))).1 at h
    simp only [Equiv.symm_apply_apply] at h
    change 8*q*r.val+4*q ≤ u.val+8*q*i.val
    have le := Nat.mul_le_mul_left (8*q) h;rw [Nat.mul_succ] at le;omega

@[simp] theorem band_addr (e : Ends k) (i : Fin q) (u : Fin 4) : (slots k q).band (addr e i u)=e.1 :=
  congrArg Prod.fst (finProdFinEquiv.symm_apply_apply _)
theorem before_gap (e : Ends k) (i : Fin q) (u : Fin 4) :
    decide ((addr e i u).val<(slots k q).gap e.1)= !e.2 := by
  have := i.isLt;have := u.isLt
  change decide ((off e.2 i u).val+8*q*e.1.val<8*q*e.1.val+4*q)=_
  cases b : e.2 <;> simp [off] <;> omega

end
end CyclicGrid.Frame
