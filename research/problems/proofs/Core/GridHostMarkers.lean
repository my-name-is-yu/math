import Core.GridHostCoordinates
namespace CyclicGrid.HostMarks
open Equiv Finset Pins GridCycleWalls
noncomputable section
open Classical
variable {a b q : ℕ} (M : Fin a → Fin b → Option Bool)
def sign (e : Cell M) := (M e.val.1 e.val.2).getD false
theorem occupied (e : Cell M) : M e.val.1 e.val.2=some (sign M e) := by
  have := e.property
  unfold sign;cases h : M e.val.1 e.val.2 <;> simp_all
def rowSide : Side (Mark M q) a b q where
  band := fun x=>x.1.val.1
  peer := fun x=>x.1.val.2
  endBit := fun x=>x.2.1
  layer := fun x=>x.2.2.1
  pulse := fun x=>x.2.2.2
  unique := by rintro ⟨⟨⟨r,c⟩,h⟩,s,l,z⟩ ⟨⟨⟨r',c'⟩,h'⟩,s',l',z'⟩ rfl rfl rfl rfl rfl;rfl
def colSide : Side (Mark M q) b a q where
  band := fun x=>x.1.val.2
  peer := fun x=>x.1.val.1
  endBit := fun x=>x.2.1 ^^ sign M x.1
  layer := fun x=>x.2.2.1
  pulse := fun x=>x.2.2.2
  unique := by
    rintro ⟨⟨⟨r,c⟩,h⟩,s,l,z⟩ ⟨⟨⟨r',c'⟩,h'⟩,s',l',z'⟩ rfl eq rfl rfl rfl
    simp only [Bool.xor_left_inj] at eq;subst s';rfl

abbrev size (q : ℕ) := Fintype.card (Mark M q)
def mark (q : ℕ) : Equiv.Perm (Fin (size M q)) := (rowSide (q:=q) M).index.symm.trans (colSide (q:=q) M).index
@[simp] theorem at_row (x : Mark M q) : mark M q ((rowSide (q:=q) M).index x)=(colSide (q:=q) M).index x := by
  simp [mark]
@[simp] theorem slot_row (x : Mark M q) : (rowSide (q:=q) M).slots.band ((rowSide (q:=q) M).index x)=x.1.val.1 := by simp [Side.slots,rowSide]
@[simp] theorem slot_col (x : Mark M q) : (colSide (q:=q) M).slots.band ((colSide (q:=q) M).index x)=x.1.val.2 := by simp [Side.slots,colSide]

private theorem alignedBits (r : ℕ) (s : Bool) : decide (level r s≤2*r)= !s := by
  cases s <;> simp [level]
theorem aligned (x : Fin (size M q)) (s : Bool)
    (h : M ((rowSide (q:=q) M).slots.band x) ((colSide (q:=q) M).slots.band (mark M q x))=some s) :
    (decide (x.val<(rowSide (q:=q) M).slots.gap ((rowSide (q:=q) M).slots.band x)) ^^
      decide ((mark M q x).val<(colSide (q:=q) M).slots.gap ((colSide (q:=q) M).slots.band (mark M q x))))=s := by
  obtain ⟨x,rfl⟩ := (rowSide (q:=q) M).index.surjective x
  simp only [at_row,slot_row,slot_col] at h ⊢
  rw [occupied M x.1] at h
  change (_ ^^ _) = s
  simp only [show (rowSide M (q:=q)).slots.gap=(rowSide (q:=q) M).gap from rfl,
    show (colSide M (q:=q)).slots.gap=(colSide (q:=q) M).gap from rfl,Side.gap_iff]
  change (decide (level _ _≤_) ^^ decide (level _ _≤_))=s
  change (decide (level x.1.val.1.val x.2.1≤2*x.1.val.1.val) ^^ decide (level x.1.val.2.val (x.2.1 ^^ sign M x.1)≤2*x.1.val.2.val))=s
  rw [alignedBits,alignedBits,←Option.some.inj h];generalize x.2.1=b;generalize sign M x.1=d;cases b <;> cases d <;> rfl

theorem cmp_cell {u v : Mark M q} (e : u.1=v.1) :
    ((colSide (q:=q) M).index u < (colSide (q:=q) M).index v) ↔
    (if sign M u.1 then (rowSide (q:=q) M).index v < (rowSide (q:=q) M).index u
     else (rowSide (q:=q) M).index u < (rowSide (q:=q) M).index v) := by
  rcases u with ⟨c,s,l,z⟩;rcases v with ⟨c',s',l',z'⟩;change c=c' at e;subst c'
  have p (b : ℕ) (j : Fin b) (l l' : Fin q) (z z' : Fin 2) :
      pack b l z j<pack b l' z' j ↔ l<l' ∨ l=l' ∧ z<z' := by
    rw [pk b z.isLt z'.isLt j.isLt j.isLt];simp only [lt_self_iff_false,and_false,or_false,Fin.val_fin_lt,Fin.val_inj]
  cases h : sign M c <;> simp only [Side.compare,colSide,rowSide,h,level] <;>
    cases s <;> cases s' <;> simp [h,p]

theorem valid : Fits M (mark M q) (rowSide (q:=q) M).slots.band (colSide (q:=q) M).slots.band := by
  refine ⟨(rowSide (q:=q) M).slots.mono,(colSide (q:=q) M).slots.mono,?_⟩
  intro i j
  obtain ⟨x,rfl⟩:=(rowSide (q:=q) M).index.surjective i
  obtain ⟨y,rfl⟩:=(rowSide (q:=q) M).index.surjective j
  simp only [at_row,slot_row,slot_col]
  intro r c
  have eq : x.1=y.1 := Subtype.ext (Prod.ext r c)
  refine ⟨_,occupied M _,?_⟩
  intro h
  have xy:=cmp_cell M eq
  have yx:=cmp_cell M eq.symm
  cases s : sign M x.1 <;> simp_all

end
end CyclicGrid.HostMarks
