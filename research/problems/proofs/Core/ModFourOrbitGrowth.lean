import Core.ModFourGrowth
import Core.Cumulant

namespace ModFourGrowth
open Finset Matrix Equiv
noncomputable section

/-- In characteristic four, equal-weight free four-element orbits disappear.
Only assignments where the two flips agree can contribute. -/
theorem two_flips {α R : Type*} [Fintype α] [DecidableEq α] [CommRing R]
    (four : (4:R)=0) (l r : α → α)
    (ll : Function.Involutive l) (rr : Function.Involutive r)
    (comm : ∀ x,l (r x)=r (l x))
    (nl : ∀ x,l x≠x) (nr : ∀ x,r x≠x)
    (w : α → R) (wl : ∀ x,w (l x)=w x) (wr : ∀ x,w (r x)=w x) :
    ∑ x,w x = ∑ x,if l x=r x then w x else 0 := by
  classical
  let orb (x : α) : Finset α := {x,l x,r x,l (r x)}
  have ol (x) : orb (l x)=orb x := by
    ext z; simp [orb,ll x,←comm x,ll (r x)]; tauto
  have orr (x) : orb (r x)=orb x := by
    ext z; simp [orb,rr x]; tauto
  have fiber (x : α) : univ.filter (fun y => orb y=orb x)=orb x := by
    ext y
    simp only [mem_filter,mem_univ,true_and]
    constructor
    · intro e; rw [←e]; simp [orb]
    · simp only [orb,mem_insert,mem_singleton]
      rintro (rfl|rfl|rfl|rfl)
      · rfl
      · exact ol _
      · exact orr _
      · exact (ol _).trans (orr _)
  let S := univ.image orb
  have maps : ∀ x ∈ (univ : Finset α), orb x∈S := fun x _ => mem_image_of_mem _ (mem_univ _)
  rw [←sum_fiberwise_of_maps_to maps,←sum_fiberwise_of_maps_to maps (fun x => if l x=r x then w x else 0)]
  apply sum_congr rfl
  intro o ho
  obtain ⟨x,_,rfl⟩ := mem_image.mp ho
  rw [fiber]
  by_cases good : l x=r x
  · apply sum_congr rfl
    intro y hy
    suffices l y=r y by simp [this]
    simp only [orb,mem_insert,mem_singleton] at hy
    rcases hy with rfl|rfl|rfl|rfl
    · exact good
    · rw [←comm x,←good]
    · rw [←good,←comm x,←good]
    · rw [←good,ll x]; exact good
  · have ne : l (r x)≠x := fun e => good ((congrArg l e).symm.trans (ll (r x)))
    have a := nl x
    have b := nr x
    have c := nl (r x)
    have d : l x≠l (r x) := fun e => b (ll.injective e).symm
    have v : ∀ y∈orb x,l y≠r y := by
      intro y hy eqn
      simp only [orb,mem_insert,mem_singleton] at hy
      rcases hy with rfl|rfl|rfl|rfl
      · exact good eqn
      · rw [ll x,←comm x] at eqn; exact ne eqn.symm
      · rw [rr x] at eqn; exact ne eqn
      · rw [ll (r x),←comm (r x),rr x] at eqn
        exact good eqn.symm
    rw [sum_eq_zero (fun y hy => if_neg (v y hy))]
    simp [orb,a.symm,b.symm,ne.symm,good,d,c.symm,wl,wr]
    linear_combination w x * four

theorem repeated_rows_cols {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    (four : (4:R)=0) (A : Matrix ι ι R) (p q : Perm ι)
    (pp : p*p=1) (qq : q*q=1) (pn : p≠1) (qn : q≠1)
    (rows : ∀ i j,A (p i) j=A i j) (cols : ∀ i j,A i (q j)=A i j) :
    A.permanent = ∑ σ : Perm ι, if p*σ=σ*q then ∏ i,A (σ i) i else 0 := by
  apply two_flips four (fun σ => p*σ) (fun σ => σ*q)
  · intro x; simp [← mul_assoc,pp]
  · intro x; simp [mul_assoc,qq]
  · intro x; exact (mul_assoc _ _ _).symm
  · intro x h; exact pn ((mul_eq_right.mp h))
  · intro x h; exact qn ((mul_eq_left.mp h))
  · intro x; simp [Equiv.Perm.mul_apply,rows]
  · intro x
    change (∏ i,A (x (q i)) i)=∏ i,A (x i) i
    rw [← Equiv.prod_comp q (fun i => A (x i) i)]
    simp [cols]

#print axioms two_flips
#print axioms repeated_rows_cols
end
end ModFourGrowth

namespace ModFourGrowth
open Equiv Matrix Finset
noncomputable section
variable {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]

private theorem at_one {i : Type*} [Fintype i] [DecidableEq i] (B : Matrix i i R) (o : i → i → Bool) :
      Cumulant.D 1 o B=B.permanent := by
    rw [← permanent_transpose]; simp [Cumulant.D,permanent]

/-- In block coordinates the two identical rows and two identical columns can
be disconnected from the rest; only the permanent of their 2×2 block survives. -/
theorem double_duplicate (four : (4:R)=0) (a : R) (r c : ι → R) (T : Matrix ι ι R) :
    (fromBlocks (of fun _ _ : Fin 2 => a) (of fun _ j => r j)
      (of fun i _ => c i) T).permanent = 2*a^2*T.permanent := by
  classical
  let p : Perm (Fin 2 ⊕ ι) := (Equiv.swap (0:Fin 2) 1).sumCongr (1 : Perm ι)
  have pL (i : Fin 2) : p (Sum.inl i)=Sum.inl ((Equiv.swap 0 1) i) := rfl
  have pR (i : ι) : p (Sum.inr i)=Sum.inr i := rfl
  have pp : p*p=1 := by ext (i|i) <;> simp [Perm.mul_apply,pL,pR]
  have pn : p≠1 := by
    intro h
    have e := DFunLike.congr_fun h (Sum.inl 0)
    simp [pL] at e
  have flipL (i : Fin 2) : p (Sum.inl i) ≠ Sum.inl i := by fin_cases i <;> simp [pL]
  let A (r c : ι → R) : Matrix (Fin 2 ⊕ ι) (Fin 2 ⊕ ι) R :=
    fromBlocks (of fun _ _ => a) (of fun _ j => r j) (of fun i _ => c i) T
  have reduced (r c : ι → R) : (A r c).permanent = ∑ σ : Perm (Fin 2 ⊕ ι),
      if p*σ=σ*p then ∏ i,A r c (σ i) i else 0 := by
    apply repeated_rows_cols four _ p p pp pp pn pn
    · rintro (i|i) (j|j) <;> simp [pL,pR,A]
    · rintro (i|i) (j|j) <;> simp [pL,pR,A]
  have detach : (A r c).permanent=(A 0 0).permanent := by
    rw [reduced,reduced]
    apply sum_congr rfl
    intro σ _
    by_cases h : p*σ=σ*p
    · simp only [if_pos h]
      apply prod_congr rfl
      intro i _
      have same : p (σ i)=σ i ↔ p i=i := by
        rw [show p (σ i)=σ (p i) from DFunLike.congr_fun h i,σ.injective.eq_iff]
      cases i with
      | inl i =>
        cases e : σ (Sum.inl i) with
        | inl j => rfl
        | inr j => exact False.elim ((flipL i) (same.mp (by rw [e,pR])))
      | inr i =>
        cases e : σ (Sum.inr i) with
        | inr j => rfl
        | inl j => exact False.elim ((flipL j) (e ▸ same.mpr (pR i)))
    · simp [h]
  change (A r c).permanent=_
  rw [detach]
  have eqn := Cumulant.D_block (1:R) (fun _ _ : Fin 2 => false) (fun _ _ : ι => false)
      (of fun _ _ : Fin 2 => a) T
  rw [at_one,at_one,at_one] at eqn
  change (fromBlocks (of fun _ _ : Fin 2 => a) 0 0 T).permanent=_
  rw [eqn]
  congr 1
  simp [Matrix.permanent,Fintype.card_perm]

#print axioms double_duplicate
end
end ModFourGrowth
