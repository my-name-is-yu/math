import ClassesFrame41
namespace PermanentMod.Frame41
open Equiv Finset Event40
noncomputable section
open scoped Classical
variable {f n k : ℕ}
namespace Frame
variable (F : Frame f)

def board (A : Matrix (Fin n) (Fin n) ℤ) : Matrix (Fin (n+f)) (Fin (n+f)) ℤ :=
  fun i j => match (F.row.split n).symm i, (F.col.split n).symm j with
    | .inl a,.inl b => A a b
    | .inr a,.inr b => if b=F.fixed a then 1 else 0
    | _,_ => 0

theorem at_split (A : Matrix (Fin n) (Fin n) ℤ) (i j : Fin n ⊕ Fin f) :
    F.board A (F.row.split n i) (F.col.split n j) =
      match i,j with
      | .inl a,.inl b => A a b
      | .inr a,.inr b => if b=F.fixed a then 1 else 0
      | _,_ => 0 := by simp only [board,Equiv.symm_apply_apply]

theorem prod_fill (A : Matrix (Fin n) (Fin n) ℤ) (p : Perm (Fin n)) :
    (∏ i,F.board A i (F.fill p i))=∏ i,A i (p i) := by
  rw [←(F.row.split n).prod_comp, Fintype.prod_sum_type]
  have l (i : Fin n) : F.board A (F.row.split n (.inl i))
       (F.fill p (F.row.split n (.inl i)))=A i (p i) := by
    change F.board A _ (F.fill p (F.row.inn _))=_
    rw [inner]; exact F.at_split A (.inl i) (.inl (p i))
  have r (i : Fin f) : F.board A (F.row.split n (.inr i))
       (F.fill p (F.row.split n (.inr i)))=1 := by
    change F.board A _ (F.fill p (F.row.out n _))=_
    rw [outer]; simpa using F.at_split A (.inr i) (.inr (F.fixed i))
  simp only [l,r,prod_const_one,mul_one]

theorem lift_inj : Function.Injective (F.fill (n:=n)) := by
  intro p q h; apply Equiv.ext; intro i
  have z := congrArg (fun r : Perm (Fin (n+f)) => r (F.row.inn i)) h
  change F.fill p _=F.fill q _ at z
  rw [inner, inner] at z
  exact Sum.inl.inj ((F.col.split n).injective z)

theorem decode (r : Perm (Fin (n+f)))
    (h : ∀ i,r (F.row.out n i) = F.col.out n (F.fixed i)) : ∃ p, F.fill p=r := by
  let g := ((F.row.split n).trans r).trans (F.col.split n).symm
  have rhs (j : Fin f) : g (.inr j)=.inr (F.fixed j) := by
    apply (F.col.split n).injective; simpa [g] using h j
  have lhs (i : Fin n) : ∃ j : Fin n, g (.inl i)=.inl j := by
    cases eq : g (.inl i) with
    | inl j => exact ⟨j,rfl⟩
    | inr j =>
      have z := rhs (F.fixed.symm j)
      rw [F.fixed.apply_symm_apply] at z
      cases g.injective (eq.trans z.symm)
  choose u hu using lhs
  have inj : Function.Injective u := by
    intro a b eq; exact Sum.inl.inj (g.injective (by rw [hu,hu,eq]))
  let p := Equiv.ofBijective u ((Finite.injective_iff_bijective).mp inj)
  refine ⟨p,Equiv.ext fun i => ?_⟩
  obtain ⟨a,rfl⟩ := (F.row.split n).surjective i
  cases a with
  | inl a =>
    change F.fill p (F.row.inn a)=_; rw [inner]
    simpa [g,p] using (congrArg (F.col.split n) (hu a)).symm
  | inr a => exact (F.outer p a).trans (h a).symm

theorem prod_zero (A : Matrix (Fin n) (Fin n) ℤ) (r : Perm (Fin (n+f)))
    (h : r ∉ Set.range F.fill) : (∏ i,F.board A i (r i))=0 := by
  by_contra nz
  apply h; apply F.decode
  intro j
  obtain ⟨b,hb⟩ := (F.col.split n).surjective (r (F.row.out n j))
  have ne : F.board A (F.row.split n (.inr j)) (F.col.split n b)≠0 := by
    rw [hb]; exact fun z => nz (prod_eq_zero (mem_univ _) z)
  rw [F.at_split] at ne
  cases b with
  | inl b => exact False.elim (ne rfl)
  | inr b =>
    have eq : b=F.fixed j := by simpa using ne
    simpa [eq] using hb.symm

theorem sign_fill (p : Perm (Fin n)) :
    (F.fill p).sign=(F.fill (1:Perm (Fin n))).sign*p.sign := by
  let a := F.row.split n
  let u := Equiv.sumCongr p (Equiv.refl (Fin f))
  have e : F.fill p=(a.permCongr u).trans (F.fill (1:Perm (Fin n))) := by
    ext i; obtain ⟨j,rfl⟩ := a.surjective i
    cases j <;> simp [a,u,fill,Equiv.permCongr_apply]
  rw [e,Perm.sign_trans,Perm.sign_permCongr,Perm.sign_sumCongr]; simp [mul_comm]

theorem transfer (A : Matrix (Fin n) (Fin n) ℤ) (small : Perm (Fin n) → Prop)
    (large : Perm (Fin (n+f)) → Prop) (good : ∀ p,large (F.fill p) ↔ small p) :
    perAvoid large (F.board A)=perAvoid small A ∧
    detAvoid large (F.board A)=((F.fill (1:Perm (Fin n))).sign:ℤ)*detAvoid small A := by
  constructor
  · symm; apply Fintype.sum_of_injective _ F.lift_inj
    · intro r h; simp [F.prod_zero A r h]
    · intro p; simp [good,F.prod_fill]
  · unfold detAvoid; rw [Finset.mul_sum]; symm; apply Fintype.sum_of_injective _ F.lift_inj
    · intro r h; simp [F.prod_zero A r h]
    · intro p; rw [F.prod_fill,good]; split <;> simp only [mul_zero,Units.val_mul, F.sign_fill p, mul_assoc]

theorem sparse (A : Matrix (Fin n) (Fin n) ℤ) (h : SparseBinary A) : SparseBinary (F.board A) := by
  obtain ⟨hb,hr,hc⟩ := h
  refine ⟨?_,?_,?_⟩
  · intro i j; obtain ⟨a,rfl⟩ := (F.row.split n).surjective i
    obtain ⟨b,rfl⟩ := (F.col.split n).surjective j
    rw [at_split]; cases a <;> cases b <;> simp [hb] <;> exact or_comm.mp (Classical.em _)
  · intro i; obtain ⟨a,rfl⟩ := (F.row.split n).surjective i; cases a with
    | inl i =>
      apply (card_le_card (t:=(univ.filter fun j => A i j≠0).image F.col.inn) _).trans
          (card_image_le.trans (hr i))
      intro j hj; obtain ⟨b,rfl⟩ := (F.col.split n).surjective j
      have z := (mem_filter.mp hj).2; rw [at_split] at z
      cases b with
      | inl b => exact mem_image.mpr ⟨b,mem_filter.mpr ⟨mem_univ _,z⟩,rfl⟩
      | inr b => exact False.elim (z rfl)
    | inr i =>
      apply (card_le_card (t:={F.col.out n (F.fixed i)}) _).trans (by simp)
      intro j hj; obtain ⟨b,rfl⟩ := (F.col.split n).surjective j
      have z := (mem_filter.mp hj).2; rw [at_split] at z
      cases b with
      | inl b => exact False.elim (z rfl)
      | inr b => have eq : b=F.fixed i := by simpa using z
                 simp [eq]
  · intro j; obtain ⟨b,rfl⟩ := (F.col.split n).surjective j; cases b with
    | inl j =>
      apply (card_le_card (t:=(univ.filter fun i => A i j≠0).image F.row.inn) _).trans
          (card_image_le.trans (hc j))
      intro i hi; obtain ⟨a,rfl⟩ := (F.row.split n).surjective i
      have z := (mem_filter.mp hi).2; rw [at_split] at z
      cases a with
      | inl a => exact mem_image.mpr ⟨a,mem_filter.mpr ⟨mem_univ _,z⟩,rfl⟩
      | inr a => exact False.elim (z rfl)
    | inr j =>
      apply (card_le_card (t:={F.row.out n (F.fixed.symm j)}) _).trans (by simp)
      intro i hi; obtain ⟨a,rfl⟩ := (F.row.split n).surjective i
      have z := (mem_filter.mp hi).2; rw [at_split] at z
      cases a with
      | inl a => exact False.elim (z rfl)
      | inr a => have eq : j=F.fixed a := by simpa using z
                 simp [eq]

#print axioms transfer
#print axioms sparse
end Frame
end
end PermanentMod.Frame41
