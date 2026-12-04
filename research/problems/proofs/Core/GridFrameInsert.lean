import Core.GridCyclePadding

namespace CyclicGrid.Pins
open Finset Equiv AvoidanceClasses GridCycleWalls
noncomputable section
open Classical
variable {a b n t : ℕ}

/-- A coordinate for a payload element sits strictly between the marker
with index gap-1 and the marker with index gap. -/
structure Slots (a t : ℕ) where
  band : Fin t → Fin a
  mono : Monotone band
  gap : Fin a → ℕ
  ordered : Monotone gap
  before : ∀ i r,band i<r → i.val<gap r
  afterG : ∀ i r,r<band i → gap r ≤ i.val

def key (S : Slots a t) (x : Fin n → Fin a) : Fin n ⊕ Fin t → ℕ
  | .inl i => (2*S.gap (x i))*(n+1)+i.val
  | .inr j => (2*j.val+1)*(n+1)

private theorem encodeLT {i j r s : ℕ} (hi : i<n+1) (hj : j<n+1) :
    r*(n+1)+i < s*(n+1)+j ↔ r<s ∨ r=s ∧ i<j := by
  rcases lt_trichotomy r s with h|h|h
  · have H := Nat.mul_le_mul_right (n+1) h; rw [Nat.succ_mul] at H;omega
  · subst s;omega
  · have H := Nat.mul_le_mul_right (n+1) h; rw [Nat.succ_mul] at H;omega

private theorem data_lt (S : Slots a t) (x : Fin n → Fin a) (mx : Monotone x) (i j : Fin n) :
    key S x (.inl i)<key S x (.inl j) ↔ i<j := by
  unfold key;rw [encodeLT (by have := i.isLt;omega) (by have := j.isLt;omega)]
  rcases lt_trichotomy i j with h|h|h
  · have z := S.ordered (mx h.le);change i.val < j.val at h
    change _ ↔ i.val < j.val;omega
  · subst j;simp
  · have z := S.ordered (mx h.le);change j.val < i.val at h
    change _ ↔ i.val < j.val;omega

private theorem marker_lt (S : Slots a t) (x : Fin n → Fin a) (i j : Fin t) :
    key S x (.inr i)<key S x (.inr j) ↔ i<j := by
  simp only [key,Nat.mul_lt_mul_right (Nat.succ_pos _)];change _ ↔ i.val < j.val;omega
private theorem left_lt (S : Slots a t) (x : Fin n → Fin a) (i : Fin n) (j : Fin t) :
    key S x (.inl i)<key S x (.inr j) ↔ S.gap (x i) ≤ j.val := by
  change _ < (2*j.val+1)*(n+1)+0 ↔ _
  simp only [key];rw [encodeLT (by have := i.isLt;omega) (by omega)];omega
private theorem right_lt (S : Slots a t) (x : Fin n → Fin a) (i : Fin n) (j : Fin t) :
    key S x (.inr j)<key S x (.inl i) ↔ j.val<S.gap (x i) := by
  change (2*j.val+1)*(n+1)+0 < _ ↔ _
  simp only [key];rw [encodeLT (by omega) (by have := i.isLt;omega)];omega

def pos (S : Slots a t) (x : Fin n → Fin a) : Fin n ⊕ Fin t ≃ Fin (n+t) :=
  finSumFinEquiv.trans (Tuple.sort (key S x ∘ finSumFinEquiv.symm)).symm

theorem pos_lt (S : Slots a t) (x : Fin n → Fin a) (mx : Monotone x) (i j : Fin n ⊕ Fin t) :
    pos S x i<pos S x j ↔ key S x i<key S x j := by
  have inj : Function.Injective (key S x) := by
    rintro (i|i) (j|j) e
    · congr 1;apply le_antisymm <;> apply le_of_not_gt <;> intro v
      · exact (data_lt S x mx _ _ |>.mpr v).ne e.symm
      · exact (data_lt S x mx _ _ |>.mpr v).ne e
    · by_cases h : S.gap (x i) ≤ j.val
      · exact False.elim (((left_lt ..).mpr h).ne e)
      · exact False.elim (((right_lt ..).mpr (lt_of_not_ge h)).ne e.symm)
    · by_cases h : S.gap (x j) ≤ i.val
      · exact False.elim (((left_lt ..).mpr h).ne e.symm)
      · exact False.elim (((right_lt ..).mpr (lt_of_not_ge h)).ne e)
    · congr 1;apply le_antisymm <;> apply le_of_not_gt <;> intro v
      · exact (marker_lt S x _ _ |>.mpr v).ne e.symm
      · exact (marker_lt S x _ _ |>.mpr v).ne e
  let f := key S x ∘ finSumFinEquiv.symm
  have h := (Tuple.monotone_sort f).strictMono_of_injective
    ((inj.comp finSumFinEquiv.symm.injective).comp (Tuple.sort f).injective)
  simpa [pos,f,Function.comp_def] using
    (h.lt_iff_lt (a:=(Tuple.sort f).symm (finSumFinEquiv i)) (b:=(Tuple.sort f).symm (finSumFinEquiv j))).symm

def bandOn (S : Slots a t) (x : Fin n → Fin a) : Fin n ⊕ Fin t → Fin a := Sum.elim x S.band
theorem bandOn_mono (S : Slots a t) (x : Fin n → Fin a) (mx : Monotone x) :
    Monotone (bandOn S x ∘ (pos S x).symm) := by
  intro i j le;obtain ⟨i,rfl⟩ := (pos S x).surjective i;obtain ⟨j,rfl⟩ := (pos S x).surjective j
  simp only [Function.comp_apply,Equiv.symm_apply_apply]
  by_contra! h;apply le.not_gt;apply (pos_lt _ _ mx _ _).mpr
  rcases i with i|i <;> rcases j with j|j
  · exact (data_lt S x mx _ _).mpr (lt_of_not_ge (fun e => h.not_ge (mx e)))
  · exact (right_lt ..).mpr (S.before _ _ h)
  · exact (left_lt ..).mpr (S.afterG _ _ h)
  · exact (marker_lt S x _ _).mpr (lt_of_not_ge (fun e => h.not_ge (S.mono e)))

def Locks (S : Slots a t) (u : Fin t → Fin a) : Prop :=
  ∀ r, (∃ i,i.val<S.gap r ∧ u i=r) ∧ (∃ j,S.gap r ≤ j.val ∧ u j=r)

abbrev LockRule (a b t : ℕ) := Slots a t → Slots b t → (Fin t → Fin a) → (Fin t → Fin b) → Prop
structure Marking {a b : ℕ} (M : Fin a → Fin b → Option Bool) (t : ℕ) (L : LockRule a b t) where
  X : Slots a t
  Y : Slots b t
  mark : PermN t
  valid : Fits M mark X.band Y.band
  align : ∀ j s,M (X.band j) (Y.band (mark j))=some s →
    (decide (j.val<X.gap (X.band j)) ^^ decide ((mark j).val<Y.gap (Y.band (mark j))))=s
  lock : ∀ u v,Fits M mark u v → L X Y u v

abbrev Frame {a b : ℕ} (M : Fin a → Fin b → Option Bool) (t : ℕ) :=
  Marking M t (fun X Y u v => Locks X u ∧ Locks Y v)

def Brackets (S : Slots a t) (u : Fin t → Fin a) (r : Fin a) : Prop :=
  (∃ i,i.val<S.gap r ∧ u i=r) ∧ (∃ j,S.gap r ≤ j.val ∧ u j=r)

def pad {M : Fin a → Fin b → Option Bool} {L : LockRule a b t} (F : Marking M t L) (x : Fin n → Fin a) (y : Fin n → Fin b)
    (p : PermN n) : PermN (n+t) :=
  (pos F.X x).symm.trans ((p.sumCongr F.mark).trans (pos F.Y y))

theorem pad_app {M : Fin a → Fin b → Option Bool} {L : LockRule a b t} (F : Marking M t L)
    (x : Fin n → Fin a) (y : Fin n → Fin b) (p : PermN n) (j) :
    pad F x y p (pos F.X x j)=pos F.Y y (p.sumCongr F.mark j) := by simp [pad]

private theorem pin_slot (S : Slots a t) (x : Fin n → Fin a) (mx : Monotone x)
    (u : Fin (n+t) → Fin a) (mu : Monotone u)
    (i : Fin n) (H : Brackets S (fun j => u (pos S x (.inr j))) (x i)) :
    u (pos S x (.inl i))=x i := by
  obtain ⟨⟨v,before,z⟩,⟨w,after',z'⟩⟩ := H
  apply le_antisymm
  · exact (mu (((pos_lt _ _ mx _ _).mpr ((left_lt ..).mpr after')).le)).trans_eq z'
  · exact z ▸ mu (((pos_lt _ _ mx _ _).mpr ((right_lt ..).mpr before)).le)

theorem forceOn {M : Fin a → Fin b → Option Bool} {L : LockRule a b t} (F : Marking M t L)
    (x : Fin n → Fin a) (y : Fin n → Fin b) (mx : Monotone x) (my : Monotone y)
    (use : ∀ u v,L F.X F.Y u v →
      (∀ i,Brackets F.X u (x i)) ∧ (∀ j,Brackets F.Y v (y j)))
    (p : PermN n) (H : pad F x y p∈grid M _) : Fits M p x y := by
  obtain ⟨u,v,h⟩ := (mem_filter.mp H).2
  have old (S : Slots a t) (i j : Fin n) : pos S x (.inl i)<pos S x (.inl j) ↔ i<j := (pos_lt _ _ mx _ _).trans (data_lt _ _ mx _ _)
  have oldY (i j : Fin n) : pos F.Y y (.inl i)<pos F.Y y (.inl j) ↔ i<j := (pos_lt _ _ my _ _).trans (data_lt _ _ my _ _)
  have mr (i j : Fin t) : pos F.X x (.inr i)<pos F.X x (.inr j) ↔ i<j := (pos_lt _ _ mx _ _).trans (marker_lt ..)
  have mc (i j : Fin t) : pos F.Y y (.inr i)<pos F.Y y (.inr j) ↔ i<j := (pos_lt _ _ my _ _).trans (marker_lt ..)
  let ux := fun i => u (pos F.X x (.inr i))
  let vy := fun i => v (pos F.Y y (.inr i))
  have fit : Fits M F.mark ux vy := by
    refine ⟨h.1.comp (StrictMono.monotone (fun i j e => (mr i j).mpr e)),h.2.1.comp (StrictMono.monotone (fun i j e => (mc i j).mpr e)),?_⟩
    intro i j ex ey
    have z := h.2.2 (pos F.X x (.inr i)) (pos F.X x (.inr j))
    simp only [pad_app,Equiv.sumCongr_apply,Sum.map_inr] at z
    obtain ⟨s,cell,ord⟩ := z ex ey
    refine ⟨s,cell,?_⟩;intro lt;have o := ord ((mr _ _).mpr lt)
    cases s <;> simpa only [Bool.false_eq_true,↓reduceIte,mc] using o
  obtain ⟨ex,ey⟩ := use ux vy (F.lock ux vy fit)
  have rx i := pin_slot F.X x mx u h.1 i (ex i)
  have cy i := pin_slot F.Y y my v h.2.1 i (ey i)
  refine ⟨mx,my,?_⟩;intro i j r c
  have z := h.2.2 (pos F.X x (.inl i)) (pos F.X x (.inl j))
  simp only [pad_app,Equiv.sumCongr_apply,Sum.map_inl,rx,cy] at z
  obtain ⟨s,cell,ord⟩ := z r c
  refine ⟨s,cell,?_⟩;intro lt;have o := ord ((old _ _ _).mpr lt)
  cases s <;> simpa only [Bool.false_eq_true,↓reduceIte,oldY] using o

theorem force {M : Fin a → Fin b → Option Bool} (F : Frame M t)
    (x : Fin n → Fin a) (y : Fin n → Fin b) (mx : Monotone x) (my : Monotone y)
    (p : PermN n) (H : pad F x y p∈grid M _) : Fits M p x y :=
  forceOn F x y mx my (fun _ _ z => ⟨fun i=>z.1 (x i),fun j=>z.2 (y j)⟩) p H

/-- Insert a frame into the gaps of a fixed gridding. -/
theorem accept {M : Fin a → Fin b → Option Bool} {L : LockRule a b t} (F : Marking M t L)
    (x : Fin n → Fin a) (y : Fin n → Fin b) (p : PermN n) (fit : Fits M p x y) :
    pad F x y p∈grid M _ := by
  let r := pos F.X x;let c := pos F.Y y
  refine mem_filter.mpr ⟨mem_univ _,_,_,bandOn_mono F.X x fit.1,bandOn_mono F.Y y fit.2.1,?_⟩
  intro i j;obtain ⟨i,rfl⟩ := r.surjective i;obtain ⟨j,rfl⟩ := r.surjective j
  simp only [r,Function.comp_apply,pad_app,Equiv.symm_apply_apply]
  rcases i with i|i <;> rcases j with j|j
  · intro u v
    obtain ⟨s,eq,ord⟩ := fit.2.2 _ _ u v
    refine ⟨s,eq,?_⟩; intro lt;have H := ord ((data_lt _ _ fit.1 _ _).mp ((pos_lt _ _ fit.1 _ _).mp lt))
    cases s <;> exact (pos_lt _ _ fit.2.1 _ _).mpr ((data_lt _ _ fit.2.1 _ _).mpr H)
  · intro u v
    change x i=F.X.band j at u
    change y (p i)=F.Y.band (F.mark j) at v
    obtain ⟨s,hs,_⟩ := F.valid.2.2 j j rfl rfl
    refine ⟨s,(by change M (x i) (y (p i))=some s; rw [u,v];exact hs),?_⟩
    intro lt
    have L := (left_lt ..).mp ((pos_lt _ _ fit.1 _ _).mp lt)
    rw [u] at L
    have z := F.align j s hs
    rw [decide_eq_false (not_lt_of_ge L),Bool.false_xor] at z
    cases s
    · exact (pos_lt _ _ fit.2.1 _ _).mpr ((left_lt ..).mpr (v ▸ le_of_not_gt (of_decide_eq_false z)))
    · exact (pos_lt _ _ fit.2.1 _ _).mpr ((right_lt ..).mpr (v ▸ of_decide_eq_true z))
  · intro u v
    change F.X.band i=x j at u
    change F.Y.band (F.mark i)=y (p j) at v
    obtain ⟨s,hs,_⟩ := F.valid.2.2 i i rfl rfl
    refine ⟨s,hs,?_⟩;intro lt
    have L := (right_lt ..).mp ((pos_lt _ _ fit.1 _ _).mp lt)
    rw [←u] at L
    have z := F.align i s hs
    rw [decide_eq_true L,Bool.true_xor] at z
    cases s
    · apply (pos_lt _ _ fit.2.1 _ _).mpr;apply (right_lt ..).mpr;rw [←v]
      exact of_decide_eq_true (by simpa using z)
    · apply (pos_lt _ _ fit.2.1 _ _).mpr;apply (left_lt ..).mpr;rw [←v]
      exact le_of_not_gt (of_decide_eq_false (by simpa using z))
  · intro u v
    obtain ⟨s,hs,ord⟩ := F.valid.2.2 i j u v
    refine ⟨s,hs,?_⟩; intro lt;have H := ord ((marker_lt ..).mp ((pos_lt _ _ fit.1 _ _).mp lt))
    cases s <;> exact (pos_lt _ _ fit.2.1 _ _).mpr ((marker_lt ..).mpr H)

theorem pinned {M : Fin a → Fin b → Option Bool} (F : Frame M t) (x : Fin n → Fin a) (y : Fin n → Fin b)
    (mx : Monotone x) (my : Monotone y) (p : PermN n) :
    pad F x y p∈grid M _ ↔ Fits M p x y := ⟨force F x y mx my p,accept F x y p⟩

def select {l : ℕ} (S : Slots a t) (x : Fin n → Fin a) (r : Fin l → Fin n) :
    Fin (l+t) → Fin (n+t) := pos S x ∘ Sum.map r id ∘ (pos S (x ∘ r)).symm
theorem select_mono {l : ℕ} (S : Slots a t) (x : Fin n → Fin a) (mx : Monotone x)
    (r : Fin l → Fin n) (hr : StrictMono r) : StrictMono (select S x r) := by
  intro i j;obtain ⟨i,rfl⟩ := (pos S (x ∘ r)).surjective i;obtain ⟨j,rfl⟩ := (pos S (x ∘ r)).surjective j
  simp only [select,Function.comp_apply,Equiv.symm_apply_apply,pos_lt _ _ (mx.comp hr.monotone),pos_lt _ _ mx]
  rcases i with i|i <;> rcases j with j|j
  · simpa only [Sum.map_inl,data_lt _ _ (mx.comp hr.monotone),data_lt _ _ mx,hr.lt_iff_lt] using (id : i<j → i<j)
  · simp only [Sum.map_inl,Sum.map_inr,left_lt,Function.comp_apply,id_eq,imp_self]
  · simp only [Sum.map_inl,Sum.map_inr,right_lt,Function.comp_apply,id_eq,imp_self]
  · simp only [Sum.map_inr,marker_lt,id_eq,imp_self]

theorem pad_occurs {l : ℕ} {M : Fin a → Fin b → Option Bool} (F : Frame M t)
    (x : Fin n → Fin a) (y : Fin n → Fin b) (mx : Monotone x) (my : Monotone y)
    (p : PermN n) (w : PermN l) (r c : Fin l → Fin n) (hr : StrictMono r) (hc : StrictMono c)
    (eq : ∀ i,p (r i)=c (w i)) :
    0<PatternLayers.occ (pad F (x ∘ r) (y ∘ c) w) (pad F x y p) := by
  apply (occurs_iff ..).mpr
  refine ⟨_,_,select_mono F.X x mx r hr,select_mono F.Y y my c hc,?_⟩
  intro i;obtain ⟨i,rfl⟩ := (pos F.X (x ∘ r)).surjective i
  simp only [select,Function.comp_apply,Equiv.symm_apply_apply,pad_app]
  cases i <;> simp [eq]

end
end CyclicGrid.Pins
