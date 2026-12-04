import Core.GridCycleTarget

namespace CyclicGrid
open Equiv Finset AvoidanceClasses GridCycleWalls
noncomputable section
open Classical

namespace Axis
abbrev Color (a : ℕ) := Fin a × Bool
def axis {a : ℕ} : EasyGrid.Axis (Color a) := ⟨fun x => 2*x.1.val+x.2.toNat, Prod.snd⟩
theorem coh {a : ℕ} : EasyGrid.Coherent (axis (a:=a)) := by
  rintro ⟨i,s⟩ ⟨j,t⟩ e; change 2*i.val+s.toNat=2*j.val+t.toNat at e
  change s=t
  cases s <;> cases t <;> simp_all only [Bool.toNat_false,Bool.toNat_true] <;> omega
def rank {a n : ℕ} (g : Fin n → Color a) := EasyGrid.axisRank axis g

theorem bandLt {a n : ℕ} (g : Fin n → Color a) {i j : Fin n} (h : (g i).1<(g j).1) :
    rank g i<rank g j := by
  apply (EasyGrid.rank_lt axis coh ..).mpr
  have H : (axis.strip (g i))+1 ≤ axis.strip (g j) := by
    change (g i).1.val < (g j).1.val at h
    change 2*(g i).1.val+(g i).2.toNat+1 ≤ 2*(g j).1.val+(g j).2.toNat
    cases (g i).2 <;> cases (g j).2 <;> simp <;> omega
  have B := Nat.mul_le_mul_right (n+1) H
  rw [Nat.succ_mul] at B
  unfold EasyGrid.key; split <;> split <;> have l:=i.isLt <;> have l':=i.rev.isLt <;> omega

def bands {a n : ℕ} (g : Fin n → Color a) (i : Fin n) := (g ((rank g).symm i)).1
theorem mono {a n : ℕ} (g : Fin n → Color a) : Monotone (bands g) := by
  intro i j le; by_contra! h
  have v := bandLt g h
  simpa [bands] using (show False from le.not_gt (by simpa using v))

theorem reversed {a n : ℕ} (g : Fin n → Color a) {i j : Fin n} (ij : i<j)
    (eq : (g i).1=(g j).1) :
    decide (rank g j<rank g i)=SignedSquare.earlier (g j).2 (g i).2 false := by
  have rel := (EasyGrid.rank_lt axis coh g j i).trans (EasyGrid.key_lt coh g ij)
  change decide (EasyGrid.axisRank axis g j < EasyGrid.axisRank axis g i) = _
  rcases Bool.eq_false_or_eq_true (SignedSquare.earlier (g j).2 (g i).2 false) with he|he <;>
    rw [he] <;> simp only [decide_eq_false_iff_not,decide_eq_true_eq] <;> rw [rel] <;> revert he
  all_goals
    rcases e : g i with ⟨x,b⟩; rcases f : g j with ⟨y,d⟩
    rw [e,f] at eq; simp only at eq; subst y
    cases b <;> cases d <;> simp [SignedSquare.earlier,EasyGrid.back,axis] <;> omega

theorem compare {a n : ℕ} (g : Fin n → Color a) {i j : Fin n} (ne : i≠j)
    (same : (g i).1=(g j).1) :
    decide (rank g i<rank g j)=SignedSquare.earlier (g i).2 (g j).2 (decide (i<j)) := by
  rcases lt_or_gt_of_ne ne with h|h
  · have rev := reversed g h same
    have comp : decide (rank g i<rank g j)= !(decide (rank g j<rank g i)) := by
      rcases lt_or_gt_of_ne ((rank g).injective.ne ne) with lt|gt
      · simp [lt,lt.not_gt]
      · simp [gt,gt.not_gt]
    rw [comp,rev,decide_eq_true h]; cases (g i).2 <;> cases (g j).2 <;> rfl
  · simpa [h.not_gt] using reversed g h same.symm

/-- With band assignments fixed, two equal-sheet visits impose exactly
one comparison in the underlying unclipped orders. -/
theorem fits_iff {a b n : ℕ} {M : Fin a → Fin b → Option Bool}
    (g : Fin n → Color a) (h : Fin n → Color b) (p : PermN n) (s : Fin n → Bool)
    (occ : ∀ i,M (g i).1 (h (p i)).1=some (s i))
    (flip : ∀ i,(h (p i)).2=((g i).2 ^^ s i)) :
    Fits M (reindex (rank g) (rank h) p) (bands g) (bands h) ↔
    ∀ i j,i≠j → (g i).1=(g j).1 → (h (p i)).1=(h (p j)).1 →
      (g i).2=(g j).2 → decide (i<j)=decide (p i<p j) := by
  let q := reindex (rank g) (rank h) p
  have app (i) : q (rank g i)=rank h (p i) := by change rank h (p ((rank g).symm (rank g i)))=_;simp
  have left (i) : bands g (rank g i)=(g i).1 := by simp [bands]
  have right (i) : bands h (q (rank g i))=(h (p i)).1 := by simp [app,bands]
  have compare_pair (i j) (ne : i≠j) (a : (g i).1=(g j).1) (b : (h (p i)).1=(h (p j)).1) :
      ((decide (rank g i<rank g j) ^^ decide (rank h (p i)<rank h (p j)))=s i) ↔
      ((g i).2=(g j).2 → decide (i<j)=decide (p i<p j)) := by
    have ss : s i=s j := Option.some.inj ((occ i).symm.trans (by rw [a,b,occ]))
    rw [compare g ne a,compare h (p.injective.ne ne) b,flip,flip,←ss]
    have logic : ∀ x y t u v : Bool,
      ((SignedSquare.earlier x y u ^^ SignedSquare.earlier (x ^^ t) (y ^^ t) v)=t) ↔ (x=y → u=v) := by decide
    exact logic ..
  constructor
  · intro H i j ne a b
    change Fits M q (bands g) (bands h) at H
    apply (compare_pair i j ne a b).mp
    have ord (i j) (lt : rank g i<rank g j) (eqx : (g i).1=(g j).1) (eqy : (h (p i)).1=(h (p j)).1) :
        if s i then rank h (p j)<rank h (p i) else rank h (p i)<rank h (p j) := by
      obtain ⟨v,cell,o⟩ := H.2.2 (rank g i) (rank g j) (by simpa only [left] using eqx)
        (by simpa only [right] using eqy)
      change M (bands g (rank g i)) (bands h (q (rank g i)))=_ at cell
      rw [left,right,occ] at cell; cases Option.some.inj cell
      simpa only [app] using o lt
    rcases lt_or_gt_of_ne ((rank g).injective.ne ne) with lt|gt
    · have z := ord i j lt a b
      rcases lt_or_gt_of_ne ((rank h).injective.ne (p.injective.ne ne)) with u|u <;> cases e : s i <;> simp_all [lt.not_gt,u.not_gt]
    · have z := ord j i gt a.symm b.symm
      have eqs : s j=s i := Option.some.inj ((occ j).symm.trans (by rw [←a,←b,occ]))
      rw [eqs] at z;rcases lt_or_gt_of_ne ((rank h).injective.ne (p.injective.ne ne)) with u|u <;> cases e : s i <;> simp_all [gt.not_gt,u.not_gt]
  · intro H;change Fits M q (bands g) (bands h);refine ⟨mono g,mono h,?_⟩
    intro x y; obtain ⟨i,rfl⟩ := (rank g).surjective x;obtain ⟨j,rfl⟩ := (rank g).surjective y
    change bands g (rank g i)=_ → bands h (q (rank g i))=bands h (q (rank g j)) → _
    simp only [left,right];intro ex ey
    refine ⟨s i,occ i,?_⟩;intro lt
    have ne : i≠j := fun e => lt.ne (congrArg _ e)
    have z := (compare_pair i j ne ex ey).mpr (H i j ne ex ey)
    change (if s i then q (rank g j)<q (rank g i) else q (rank g i)<q (rank g j))
    rw [app,app];rw [decide_eq_true lt] at z
    have diff := (rank h).injective.ne (p.injective.ne ne)
    cases e : s i <;> rcases lt_or_gt_of_ne diff with v|v <;> simp_all [v.not_gt]

end Axis

namespace Cycle
variable {a b n : ℕ} {M : Fin a → Fin b → Option Bool} (C : Cycle M)
def atTime (t : ℕ) : Fin C.k := ⟨t%C.k,Nat.mod_lt _ (by have := C.two;omega)⟩
theorem step (t : ℕ) : C.atTime (t+1)=finRotate C.k (C.atTime t) := by
  letI : NeZero C.k := ⟨by have := C.two;omega⟩
  apply Fin.ext
  simp [atTime,finRotate_apply,Fin.val_add,Fin.val_one,Nat.add_mod]
theorem next_ne (t : ℕ) : C.atTime (t+1)≠C.atTime t := by
  intro e; have h := congrArg Fin.val e
  change (t+1)%C.k=t%C.k at h
  have pos : 0<C.k := by have := C.two;omega
  have v:=Nat.mod_lt t pos
  rw [Nat.add_mod] at h
  have one : 1%C.k=1 := Nat.mod_eq_of_lt C.two
  rw [one] at h
  by_cases z : t%C.k+1<C.k
  · rw [Nat.mod_eq_of_lt z] at h;omega
  · have e' : t%C.k+1=C.k := by omega
    rw [e',Nat.mod_self] at h;have := C.two;omega

def rowBand (t : ℕ) := C.rows (C.atTime t)
def colBand (t : ℕ) := C.cols (C.atTime t)
def direction (r c : ℕ) := (M (C.rowBand r) (C.colBand c)).getD false
def rSheet : ℕ → Bool
  | 0 => false
  | t+1 => (rSheet t ^^ C.direction t t) ^^ C.direction (t+1) t
def rCol (t : ℕ) : Axis.Color a := (C.rowBand t,C.rSheet t)
def cCol (t : ℕ) : Axis.Color b := (C.colBand t,C.rSheet t ^^ C.direction t t)

theorem occupied (r c : ℕ) (h : r=c ∨ r=c+1) :
    M (C.rowBand r) (C.colBand c)=some (C.direction r c) := by
  have yes : (M (C.rowBand r) (C.colBand c)).isSome := by
    rcases h with rfl|rfl
    · exact C.cell _
    · unfold rowBand;rw [C.step];exact C.nextCell _
  unfold direction; cases eq : M _ _ <;> simp_all

theorem phase (r c : ℕ) (h : r=c ∨ r=c+1) :
    (C.cCol c).2=((C.rCol r).2 ^^ C.direction r c) := by
  rcases h with rfl|rfl
  · rfl
  · simp [rCol,cCol,rSheet]

theorem same_type {r c r' c' : ℕ} (shape : r=c ∨ r=c+1) (other : r'=c' ∨ r'=c'+1)
    (rows : C.rowBand r=C.rowBand r') (cols : C.colBand c=C.colBand c') :
    (r=c ∧ r'=c') ∨ (r=c+1 ∧ r'=c'+1) := by
  have u := C.rows.injective rows
  have v := C.cols.injective cols
  rcases shape with h|h <;> rcases other with h'|h'
  · exact Or.inl ⟨h,h'⟩
  · exfalso;rw [h,h'] at u;exact C.next_ne c' (u.symm.trans v)
  · exfalso;rw [h,h'] at u;exact C.next_ne c (u.trans v.symm)
  · exact Or.inr ⟨h,h'⟩


open Axis
open SignedSquare (rowTime colTime)
variable {R : Type*} [CommRing R]
def row (A : Matrix (Fin n) (Fin n) R) (i) := C.rCol (rowTime A i)
def col (A : Matrix (Fin n) (Fin n) R) (j) := C.cCol (colTime A j)
def fixed {a b n : ℕ} (M : Fin a → Fin b → Option Bool) (x : Fin n → Fin a) (y : Fin n → Fin b) :=
  univ.filter (fun p : PermN n => Fits M p x y)

open Av321Compiler in
theorem support_iff (A : Matrix (Fin n) (Fin n) R) (p : PermN (boardSize A))
    (nz : ∀ i,Av321Compiler.board A i (p i)≠0) :
    Fits M (reindex (Axis.rank (row C A)) (Axis.rank (col C A)) p)
      (bands (row C A)) (bands (col C A)) ↔ p∈av _ := by
  have localT (i) (h : i∈locals A p) : rowTime A i=colTime A (p i)+1 := (local_shape (nz i) h).1
  have wireK (i) (h : i∉locals A p) : rk A i=ck A (p i) := by by_contra e; exact h e
  have wireT (i) (h : i∉locals A p) : rowTime A i=colTime A (p i) := congrArg (·/(n*n+1)) (wireK i h)
  have shape (i) : rowTime A i=colTime A (p i) ∨ rowTime A i=colTime A (p i)+1 := by
    by_cases h : i∈locals A p
    · exact Or.inr (localT i h)
    · exact Or.inl (wireT i h)
  rw [Axis.fits_iff _ _ _ (fun i => C.direction (rowTime A i) (colTime A (p i)))
    (fun i => C.occupied _ _ (shape i)) (fun i => C.phase _ _ (shape i))]
  constructor
  · intro h; apply (supported_iff_sorted A p nz).mpr
    intro i hi j hj lt
    by_contra! v
    have ri : rowTime A i ≤ rowTime A j := Nat.div_le_div_right ((rk_mono A).monotone lt.le)
    have ci : colTime A (p j) ≤ colTime A (p i) := Nat.div_le_div_right ((ck_mono A).monotone v)
    have a := localT i hi; have b := localT j hj
    have rr : rowTime A i=rowTime A j := by omega
    have cc : colTime A (p i)=colTime A (p j) := by omega
    have er : row C A i=row C A j := congrArg (C.rCol) rr
    have ec : col C A (p i)=col C A (p j) := congrArg (C.cCol) cc
    have e := h i j lt.ne (congrArg Prod.fst er) (congrArg Prod.fst ec) (congrArg Prod.snd er)
    simp [lt,not_lt_of_ge v] at e

  · intro h i j ne a b _
    have kind := C.same_type (shape i) (shape j) a b
    have increasing (i j) (lt : i<j)
        (kind : (rowTime A i=colTime A (p i) ∧ rowTime A j=colTime A (p j)) ∨
        (rowTime A i=colTime A (p i)+1 ∧ rowTime A j=colTime A (p j)+1)) : p i<p j := by
      rcases kind with ⟨wi,wj⟩|⟨li,lj⟩
      · have x : i∉locals A p := fun v => by have := localT i v;omega
        have y : j∉locals A p := fun v => by have := localT j v;omega
        exact (ck_mono A).lt_iff_lt.mp (by rw [←wireK i x,←wireK j y];exact rk_mono A lt)
      · have x : i∈locals A p := by by_contra v; have := wireT i v;omega
        have y : j∈locals A p := by by_contra v; have := wireT j v;omega
        exact (supported_iff_sorted A p nz).mp h x y lt
    rcases lt_or_gt_of_ne ne with lt|gt
    · simp [lt,increasing i j lt kind]
    · have sym := kind.imp And.symm And.symm
      simp [gt.not_gt,(increasing j i gt sym).not_gt]

def moved (A : Matrix (Fin n) (Fin n) R) (B : Matrix (Fin (Av321Compiler.boardSize A)) _ R) :=
  B.submatrix (rank (row C A)).symm (rank (col C A)).symm

private theorem supported_same (A : Matrix (Fin n) (Fin n) R)
    (q : PermN (Av321Compiler.boardSize A)) (h : ∀ i, moved C A (Av321Compiler.board A) i (q i)≠0) :
    q ∈ fixed M (bands (row C A)) (bands (col C A)) ↔
      q ∈ (Av321Compiler.av _).map (reindex (rank (row C A)) (rank (col C A))) := by
  let r := rank (row C A); let c := rank (col C A)
  let p := c⁻¹ * q * r
  have eq : reindex r c p=q := by change c*(c⁻¹*q*r)*r⁻¹=q; group
  have supp (i) : Av321Compiler.board A i (p i)≠0 := by
    have hh := h (r i)
    change Av321Compiler.board A (r.symm (r i)) (c.symm (q (r i)))≠0 at hh
    simpa [p,Perm.mul_apply] using hh
  change q∈fixed M _ _ ↔ q∈(Av321Compiler.av _).map (reindex r c)
  rw [←eq]
  simp only [fixed,mem_filter,mem_univ,true_and,mem_map]
  exact (support_iff C A p supp).trans ⟨fun hp => ⟨p,hp,rfl⟩,
      fun ⟨z,hz,e⟩ => (reindex r c).injective e ▸ hz⟩

private theorem sum_support {ι : Type*} [Fintype ι] (X Y : Finset ι) (f : ι → R)
    (h : ∀ i, f i≠0 → (i∈X ↔ i∈Y)) : ∑ i∈X, f i = ∑ i∈Y, f i := by
  calc
    _ = ∑ i : ι, if i∈X then f i else 0 := by rw [←sum_filter]; simp
    _ = ∑ i : ι, if i∈Y then f i else 0 := by
      apply sum_congr rfl; intro i _; by_cases e : f i=0
      · simp [e]
      · simp only [h i e]
    _ = _ := by rw [←sum_filter]; simp

/-- Fixed-cut instance. The ordering is a stable binary sort of each axis. -/
theorem fixed_reduction (A : Matrix (Fin n) (Fin n) R) :
    perC (fixed M (bands (row C A)) (bands (col C A))) (moved C A (Av321Compiler.board A)) = A.permanent ∧
    detC (fixed M (bands (row C A)) (bands (col C A))) (moved C A (twist (Av321Compiler.board A))) =
      (((rank (row C A)).sign : ℤ) : R) * (((rank (col C A)).sign : ℤ) : R) * A.permanent := by
  let r := rank (row C A); let c := rank (col C A)
  let S := Av321Compiler.av (Av321Compiler.boardSize A)
  let D := fixed (n:=Av321Compiler.boardSize A) M (bands (row C A)) (bands (col C A))
  have eqP : perC D (moved C A (Av321Compiler.board A)) =
        perC (S.map (reindex r c)) (moved C A (Av321Compiler.board A)) := by
    apply sum_support; intro q nz; apply supported_same C; intro i h
    exact nz (prod_eq_zero (mem_univ i) h)
  have eqD : detC D (moved C A (twist (Av321Compiler.board A))) =
        detC (S.map (reindex r c)) (moved C A (twist (Av321Compiler.board A))) := by
    apply sum_support; intro q nz; apply supported_same C; intro i h
    let B := moved C A (twist (Av321Compiler.board A))
    have z : B i (q i)=0 := by
      change Av321Compiler.board A (r.symm i) (c.symm (q i))=0 at h
      change (-1:R)^_ * Av321Compiler.board A (r.symm i) (c.symm (q i))=0
      rw [h,mul_zero]
    exact nz (by change (((q.sign : ℤ) : R) * ∏ j,B j (q j))=0
                 rw [prod_eq_zero (f:=fun j => B j (q j)) (mem_univ i) z,mul_zero])
  obtain ⟨p,d⟩ := Av321Compiler.reduction A
  constructor
  · exact eqP.trans ((reorder_per S _ r c).trans p.symm)
  · exact eqD.trans ((reorder_det S _ r c).trans (by rw [←d]))


end Cycle
end
end CyclicGrid
