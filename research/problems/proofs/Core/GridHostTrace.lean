import Core.GridHostClean
namespace CyclicGrid.HostMarks
open Equiv Finset Pins GridCycleWalls AvoidanceClasses
noncomputable section
open Classical
variable {a b q : ℕ} {M : Fin a → Fin b → Option Bool}

def point (e : Cell M) (s : Bool) (l : Fin q) (z : Fin 2) : Mark M q := (e,s,l,z)
def revpoint (e : Cell M) (s : Bool) (l : Fin q) (z : Fin 2) : Mark M q := (e,s ^^ sign M e,l,z)

structure OccupiedBands (M : Fin a → Fin b → Option Bool) where
  row : Fin a → Cell M
  col : Fin b → Cell M
  row_eq : ∀ r,(row r).val.1=r
  col_eq : ∀ c,(col c).val.2=c

/-- What a free gridding does to the two ends of every strip on one clean layer. -/
structure Trace (M : Fin a → Fin b → Option Bool) where
  f : Fin a → Bool → Fin a
  g : Fin b → Bool → Fin b
  rowOrd : ∀ {r t},r<t → ∀ s w,f r s≤f t w
  colOrd : ∀ {r t},r<t → ∀ s w,g r s≤g t w
  edge : ∀ (e : Cell M) s,M (f e.val.1 s) (g e.val.2 (s ^^ sign M e))=some (sign M e)
  diffCol : ∀ (e d : Cell M),e.val.1=d.val.1 → e.val.2≠d.val.2 → ∀ s,
    g e.val.2 (s ^^ sign M e) ≠ g d.val.2 (s ^^ sign M d)
  diffRow : ∀ (e d : Cell M),e.val.2=d.val.2 → e.val.1≠d.val.1 → ∀ s,
    f e.val.1 (s ^^ sign M e) ≠ f d.val.1 (s ^^ sign M d)

namespace Side
variable {α : Type*} [Fintype α] (S : Side α a b q)
theorem by_band {x y : α} (h:S.band x<S.band y) : S.index x<S.index y := by
  apply (S.compare ..).mpr;left
  have z:=(S.endBit x).toNat_le;have w:=(S.endBit y).toNat_le
  change (S.band x).val<(S.band y).val at h;unfold level;omega
end Side

private theorem zig {α : Type*} [Fintype α] {S : Side α a b q}
    (p : PermN (Fintype.card α)) {x : Fin _ → Fin a} {y : Fin _ → Fin b}
    (h : Fits M p x y) (old : Fin (Fintype.card α) → Fin b) (mo : Monotone old)
    (l : Fin q) (cx : S.Clean x l) (i j t : α)
    (gi : S.group i=S.group j) (gt : S.group t=S.group j)
    (li : S.layer i=l) (lj : S.layer j=l) (lt' : S.layer t=l)
    (pi : S.pulse i=0) (pj : S.pulse j=0) (pt : S.pulse t=1)
    (ij : S.peer i<S.peer j)
    (ot : old (p (S.index i))=old (p (S.index t)))
    (oj : old (p (S.index i))≠old (p (S.index j)))
    (dst : y (p (S.index i))=y (p (S.index t))) :
    y (p (S.index i))≠y (p (S.index j)) := by
  intro eq
  have xi:=cx _ _ li lj gi
  have xt:=cx _ _ lt' lj gt
  have e₁ : S.endBit i=S.endBit j := by
    unfold Side.group level at gi;cases h:S.endBit i <;> cases h':S.endBit j <;> simp_all <;> omega
  have e₂ : S.endBit t=S.endBit j := by
    unfold Side.group level at gt;cases h:S.endBit t <;> cases h':S.endBit j <;> simp_all <;> omega
  have ij' : pack b (S.layer i) (S.pulse i) (S.peer i)<pack b (S.layer j) (S.pulse j) (S.peer j) := by
    rw [li,lj,pi,pj];apply (pk b (by decide) (by decide) (S.peer i).isLt (S.peer j).isLt).mpr;exact .inr ⟨rfl,.inr ⟨rfl,ij⟩⟩
  have jt' : pack b (S.layer j) (S.pulse j) (S.peer j)<pack b (S.layer t) (S.pulse t) (S.peer t) := by
    rw [lj,lt',pj,pt];apply (pk b (by decide) (by decide) (S.peer j).isLt (S.peer t).isLt).mpr;exact .inr ⟨rfl,.inl (by decide)⟩
  cases s:S.endBit j
  · have u: S.index i<S.index j := (S.compare ..).mpr (.inr ⟨gi,by simpa [e₁,s]⟩)
    have v: S.index j<S.index t := (S.compare ..).mpr (.inr ⟨gt.symm,by simpa [s]⟩)
    exact oj (CyclicGrid.Frame.middle h old mo u v xi xt.symm eq (eq.symm.trans dst) ot)
  · have u: S.index t<S.index j := (S.compare ..).mpr (.inr ⟨gt,by simpa [e₂,s]⟩)
    have v: S.index j<S.index i := (S.compare ..).mpr (.inr ⟨gi.symm,by simpa [s]⟩)
    exact oj (ot.trans (CyclicGrid.Frame.middle h old mo u v xt xi.symm (dst.symm.trans eq) eq.symm ot.symm))

variable (H : OccupiedBands M) {x : Fin (size M q) → Fin a} {y : Fin (size M q) → Fin b}
    {l : Fin q}

def rf (r : Fin a) (s : Bool) := x ((rowSide M).index (point (H.row r) s l 0))
def cf (c : Fin b) (s : Bool) := y ((colSide M).index (revpoint (H.col c) s l 0))

theorem row_at (cx : (rowSide M).Clean x l) (e : Cell M) (s : Bool) (z : Fin 2) :
    x ((rowSide M).index (point e s l z))=rf (x:=x) (l:=l) H e.val.1 s := by
  apply cx _ _ rfl rfl
  simp [Side.group,rowSide,point,H.row_eq]
theorem col_at (cy : (colSide M).Clean y l) (e : Cell M) (s : Bool) (z : Fin 2) :
    y ((colSide M).index (point e s l z))=cf (y:=y) (l:=l) H e.val.2 (s ^^ sign M e) := by
  apply cy _ _ rfl rfl
  simp [Side.group,colSide,point,revpoint,H.col_eq]

private theorem cell_col_sep (fit : Fits M (mark M q) x y)
    (cx : (rowSide M).Clean x l) (cy : (colSide M).Clean y l)
    (e d : Cell M) (r : e.val.1=d.val.1) (c : e.val.2<d.val.2) (s : Bool) :
    cf (y:=y) (l:=l) H e.val.2 (s ^^ sign M e)≠cf (y:=y) (l:=l) H d.val.2 (s ^^ sign M d) := by
  let i := point e s l 0
  let j := point d s l 0
  let t := point e s l 1
  have z := zig (S:=rowSide M) _ fit (colSide M).slots.band (colSide M).slots.mono l cx i j t
    (congrArg (fun v : Fin a => level v.val s) r) (congrArg (fun v : Fin a => level v.val s) r)
    rfl rfl rfl rfl rfl rfl c (by simp [i,t,point]) (by simpa [i,j,point] using c.ne)
    (by simp only [at_row];exact (col_at H cy e s 0).trans (col_at H cy e s 1).symm)
  simpa only [i,j,at_row,col_at H cy] using z

@[simp] theorem at_col (z : Mark M q) : (mark M q).symm ((colSide M).index z)=(rowSide M).index z := by
  simp [mark]

private theorem cell_row_sep (fit : Fits M (mark M q) x y)
    (cx : (rowSide M).Clean x l) (cy : (colSide M).Clean y l)
    (e d : Cell M) (c : e.val.2=d.val.2) (r : e.val.1<d.val.1) (s : Bool) :
    rf (x:=x) (l:=l) H e.val.1 (s ^^ sign M e)≠rf (x:=x) (l:=l) H d.val.1 (s ^^ sign M d) := by
  let i := revpoint e s l 0
  let j := revpoint d s l 0
  let t := revpoint e s l 1
  have gi : (colSide M).group i=(colSide M).group j := by
    simp [Side.group,colSide,i,j,revpoint,c]
  have z := zig (S:=colSide M) _ (CyclicGrid.Frame.fits_inv fit) (rowSide M).slots.band
    (rowSide M).slots.mono l cy i j t gi gi rfl rfl rfl rfl rfl rfl r
    (by simp [i,t,revpoint]) (by simpa [i,j,revpoint] using r.ne)
    (by simp only [at_col];exact (row_at H cx e _ 0).trans (row_at H cx e _ 1).symm)
  simpa only [i,j,at_col,show ∀ e s z,revpoint e s l z=point e (s ^^ sign M e) l z from fun _ _ _=>rfl,row_at H cx] using z

private theorem edge_kept (fit : Fits M (mark M q) x y)
    (cx : (rowSide M).Clean x l) (cy : (colSide M).Clean y l) (e : Cell M) (s : Bool) :
    M (rf (x:=x) (l:=l) H e.val.1 s) (cf (y:=y) (l:=l) H e.val.2 (s ^^ sign M e))=some (sign M e) := by
  let i := point e s l 0
  let j := point e s l 1
  have neq : i≠j := fun h => by have z:=congrArg (fun x : Mark M q=>x.2.2.2) h;exact (by decide : (0:Fin 2)≠1) z
  have test (i j : Mark M q) (same : i.1=j.1) (lt : (rowSide M).index i<(rowSide M).index j)
      (ri : x ((rowSide M).index i)=rf (x:=x) (l:=l) H e.val.1 s)
      (rj : x ((rowSide M).index j)=rf (x:=x) (l:=l) H e.val.1 s)
      (yi : y ((colSide M).index i)=cf (y:=y) (l:=l) H e.val.2 (s ^^ sign M e))
      (yj : y ((colSide M).index j)=cf (y:=y) (l:=l) H e.val.2 (s ^^ sign M e))
      (first : i.1=e) :
      M (rf (x:=x) (l:=l) H e.val.1 s) (cf (y:=y) (l:=l) H e.val.2 (s ^^ sign M e))=some (sign M e) := by
    obtain ⟨d,hd,ord⟩:=fit.2.2 _ _ (ri.trans rj.symm) (by simpa only [at_row] using yi.trans yj.symm)
    have z:=ord lt
    simp only [at_row,ri,yi] at z hd
    have base:=cmp_cell M same
    rw [first] at base
    have cn := (colSide M).index.injective.ne (fun eq => lt.ne (congrArg (rowSide M).index eq))
    cases h:sign M e <;> cases d
    · simpa only [h] using hd
    · simp only [h,Bool.false_eq_true,↓reduceIte] at base z;exact False.elim ((base.mpr lt).not_gt z)
    · simp only [h,↓reduceIte] at base z;exact False.elim (lt.not_gt (base.mp z))
    · simpa only [h] using hd
  rcases lt_or_gt_of_ne ((rowSide M).index.injective.ne neq) with u|u
  · exact test i j rfl u (row_at H cx ..) (row_at H cx ..) (col_at H cy ..) (col_at H cy ..) rfl
  · exact test j i rfl u (row_at H cx ..) (row_at H cx ..) (col_at H cy ..) (col_at H cy ..) rfl

def trace (fit : Fits M (mark M q) x y)
    (cx : (rowSide M).Clean x l) (cy : (colSide M).Clean y l) : Trace M where
  f := rf (x:=x) (l:=l) H
  g := cf (y:=y) (l:=l) H
  rowOrd := fun {r t} h s w => fit.1 ((rowSide M).by_band
    (x:=point (H.row r) s l 0) (y:=point (H.row t) w l 0) (by change (H.row r).val.1<(H.row t).val.1;simpa [H.row_eq])).le
  colOrd := fun {r t} h s w => fit.2.1 ((colSide M).by_band
    (x:=revpoint (H.col r) s l 0) (y:=revpoint (H.col t) w l 0) (by change (H.col r).val.2<(H.col t).val.2;simpa [H.col_eq])).le
  edge := edge_kept H fit cx cy
  diffCol := by
    intro e d r c s;rcases lt_or_gt_of_ne c with h|h
    · exact cell_col_sep H fit cx cy e d r h s
    · exact (cell_col_sep H fit cx cy d e r.symm h s).symm
  diffRow := by
    intro e d c r s;rcases lt_or_gt_of_ne r with h|h
    · exact cell_row_sep H fit cx cy e d c h s
    · exact (cell_row_sep H fit cx cy d e c.symm h s).symm

end
end CyclicGrid.HostMarks
