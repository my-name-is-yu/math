import Core.GridHostAdjacent
namespace CyclicGrid.HostMarks
open Equiv Finset Pins GridCycleWalls
noncomputable section
open Classical
variable {a b q : ℕ}

abbrev Cell (M : Fin a → Fin b → Option Bool) := {z : Fin a × Fin b // (M z.1 z.2).isSome}
abbrev Mark (M : Fin a → Fin b → Option Bool) (q : ℕ) := Cell M × Bool × Fin q × Fin 2

def pack (b : ℕ) (l pulse peer : ℕ) := (2*l+pulse)*(b+1)+peer
def lane (q b : ℕ) := 2*(q+1)*(b+1)
def key (q b r : ℕ) (s : Bool) (l pulse peer : ℕ) :=
  let x:=pack b l pulse peer
  let w:=lane q b
  if s then r*(2*w)+(2*w-1-x) else r*(2*w)+x

theorem pk (b : ℕ) {l z j m v h : ℕ} (hz : z<2) (hv : v<2) (hj : j<b) (hh : h<b) :
    pack b l z j < pack b m v h ↔ l<m ∨ l=m ∧ (z<v ∨ z=v ∧ j<h) := by
  unfold pack
  have aux (x y : ℕ) (lt : x<y) : (x+1)*(b+1)≤y*(b+1) := Nat.mul_le_mul_right _ lt
  by_cases lt : 2*l+z < 2*m+v
  · have := aux _ _ lt;rw [Nat.add_mul,one_mul] at this;omega
  · by_cases gt : 2*m+v < 2*l+z
    · have := aux _ _ gt;rw [Nat.add_mul,one_mul] at this;omega
    · have eq : 2*l+z=2*m+v := by omega
      rw [eq];omega

private theorem pk_bound (b : ℕ) {l z j : ℕ} (hl : l<q) (hz : z<2) (hj : j<b) :
    pack b l z j < lane q b := by
  unfold pack lane
  have h:=Nat.mul_le_mul_right (b+1) (show (2*l+z)+1≤2*(q+1) by omega)
  rw [Nat.add_mul,one_mul] at h;omega

def level (r : ℕ) (s : Bool) := 2*r+s.toNat
theorem key_cmp {l m : Fin q} {z v : Fin 2} {j h : Fin b} (r t : ℕ) (s w : Bool) :
    key q b r s l z j < key q b t w m v h ↔
    level r s < level t w ∨ (level r s=level t w ∧
      (if s then pack b m v h < pack b l z j else pack b l z j < pack b m v h)) := by
  have h1:=pk_bound b l.isLt z.isLt j.isLt
  have h2:=pk_bound b m.isLt v.isLt h.isLt
  have mul (i j : ℕ) (lt : i<j) : i*(2*lane q b)+2*lane q b≤j*(2*lane q b) := by
    simpa [Nat.succ_mul] using Nat.mul_le_mul_right (2*lane q b) lt
  by_cases x:r<t
  · have := mul _ _ x;cases s <;> cases w <;> simp [key,level] <;> omega
  by_cases y:t<r
  · have := mul _ _ y;cases s <;> cases w <;> simp [key,level] <;> omega
  have e:r=t:=by omega
  subst t;cases s <;> cases w <;> simp [key,level] <;> omega

private theorem raw_inj {l m : Fin q} {z v : Fin 2} {j h : Fin b} {r t : ℕ} {s w : Bool}
    (eq : key q b r s l z j=key q b t w m v h) : r=t ∧ s=w ∧ l=m ∧ z=v ∧ j=h := by
  have x := (key_cmp (l:=l) (m:=m) (z:=z) (v:=v) (j:=j) (h:=h) r t s w).not.mp (not_lt_of_ge eq.ge)
  have y := (key_cmp (l:=m) (m:=l) (z:=v) (v:=z) (j:=h) (h:=j) t r w s).not.mp (not_lt_of_ge eq.le)
  have le : level r s=level t w := by omega
  have e : r=t ∧ s=w := by cases s <;> cases w <;> simp_all [level] <;> omega
  obtain ⟨rfl,rfl⟩:=e
  have p := pk b z.isLt v.isLt j.isLt h.isLt (l:=l.val) (m:=m.val)
  have p' := pk b v.isLt z.isLt h.isLt j.isLt (l:=m.val) (m:=l.val)
  refine ⟨rfl,rfl,Fin.ext ?_,Fin.ext ?_,Fin.ext ?_⟩ <;> cases s <;> simp_all <;> omega

structure Side (α : Type*) (a b q : ℕ) where
  band : α → Fin a
  endBit : α → Bool
  layer : α → Fin q
  pulse : α → Fin 2
  peer : α → Fin b
  unique : ∀ x y,band x=band y → endBit x=endBit y → layer x=layer y → pulse x=pulse y → peer x=peer y → x=y

namespace Side
variable {α : Type*} [Fintype α] (S : Side α a b q)
def code (x : α) := key q b (S.band x) (S.endBit x) (S.layer x) (S.pulse x) (S.peer x)
theorem inj : Function.Injective S.code := by
  intro x y h
  obtain ⟨r,s,l,z,j⟩:=raw_inj h
  exact S.unique _ _ (Fin.ext r) s l z j

def index : α ≃ Fin (Fintype.card α) :=
  let e:=Fintype.equivFin α
  e.trans (Tuple.sort (S.code ∘ e.symm)).symm

theorem index_lt (x y : α) : S.index x<S.index y ↔ S.code x<S.code y := by
  let e:=Fintype.equivFin α
  let f:=S.code ∘ e.symm
  have h:=(Tuple.monotone_sort f).strictMono_of_injective
    ((S.inj.comp e.symm.injective).comp (Tuple.sort f).injective)
  simpa [index,e,f,Function.comp_def] using
    (h.lt_iff_lt (a:=(Tuple.sort f).symm (e x)) (b:=(Tuple.sort f).symm (e y))).symm

theorem compare (x y : α) :
    S.index x<S.index y ↔
    level (S.band x) (S.endBit x)<level (S.band y) (S.endBit y) ∨
      (level (S.band x) (S.endBit x)=level (S.band y) (S.endBit y) ∧
      (if S.endBit x then pack b (S.layer y) (S.pulse y) (S.peer y)<pack b (S.layer x) (S.pulse x) (S.peer x)
       else pack b (S.layer x) (S.pulse x) (S.peer x)<pack b (S.layer y) (S.pulse y) (S.peer y))) :=
  (S.index_lt ..).trans (key_cmp ..)

theorem level_mono : Monotone (fun i => level (S.band (S.index.symm i)) (S.endBit (S.index.symm i))) := by
  intro i j h;by_contra! lt
  have rev := (S.compare (S.index.symm j) (S.index.symm i)).mpr (.inl lt)
  simpa [not_lt_of_ge h] using rev

def gap (r : Fin a) : ℕ := ((univ : Finset (Fin (Fintype.card α))).filter
  (fun i => level (S.band (S.index.symm i)) (S.endBit (S.index.symm i))≤2*r.val)).card

theorem gap_iff (x : α) (r : Fin a) :
    (S.index x).val<S.gap r ↔ level (S.band x) (S.endBit x)≤2*r.val := by
  let f (i : Fin (Fintype.card α)) := level (S.band (S.index.symm i)) (S.endBit (S.index.symm i))
  let J:=univ.filter (fun i=> f i≤2*r.val)
  change _ < J.card ↔ _
  have val : f (S.index x)=level (S.band x) (S.endBit x) := by simp [f]
  rw [←val]
  constructor
  · intro lt;by_contra! bad
    have sub : J ⊆ Iio (S.index x) := by
      intro i hi;have le: f i≤2*r.val := (mem_filter.mp hi).2
      exact mem_Iio.mpr (lt_of_not_ge (fun h => bad.not_ge ((S.level_mono h).trans le)))
    have z := card_le_card sub;rw [Fin.card_Iio] at z;exact z.not_gt lt
  · intro hx
    have sub : Iic (S.index x) ⊆ J := by
      intro i hi;exact mem_filter.mpr ⟨mem_univ _,(S.level_mono (mem_Iic.mp hi)).trans hx⟩
    have := card_le_card sub
    simpa using this

def slots : Slots a (Fintype.card α) where
  band := fun i=>S.band (S.index.symm i)
  mono := by
    intro i j h;have z:=S.level_mono h
    change level _ _ ≤ level _ _ at z
    unfold level at z
    have u:=(S.endBit (S.index.symm i)).toNat_le
    have v:=(S.endBit (S.index.symm j)).toNat_le
    change (S.band (S.index.symm i)).val ≤ (S.band (S.index.symm j)).val;omega
  gap := S.gap
  ordered := by
    intro i j h;apply card_le_card;intro x hx
    exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hx).2.trans (Nat.mul_le_mul_left 2 h)⟩
  before := by
    intro i r lt;obtain ⟨x,rfl⟩ := S.index.surjective i
    apply (S.gap_iff x r).mpr
    simp only [Equiv.symm_apply_apply] at lt
    have := (S.endBit x).toNat_le
    unfold level;omega
  afterG := by
    intro i r lt;obtain ⟨x,rfl⟩ := S.index.surjective i
    apply not_lt.mp;rw [S.gap_iff]
    simp only [Equiv.symm_apply_apply] at lt
    unfold level;omega
end Side
end
end CyclicGrid.HostMarks
