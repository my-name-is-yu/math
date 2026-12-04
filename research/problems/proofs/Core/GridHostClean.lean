import Core.GridHostMarkers
namespace CyclicGrid.HostMarks
open Equiv Finset GridCycleWalls
noncomputable section
open Classical
variable {a b q : ℕ} {α : Type*} [Fintype α]
namespace Side
variable (S : Side α a b q)
def group (x : α) := level (S.band x) (S.endBit x)
def Clean (f : Fin (Fintype.card α) → Fin a) (l : Fin q) :=
  ∀ x y,S.layer x=l → S.layer y=l → S.group x=S.group y → f (S.index x)=f (S.index y)

private theorem bit_eq {r t : ℕ} {s w : Bool} (e : level r s=level t w) : s=w := by
  cases s <;> cases w <;> simp_all [level] <;> omega

private theorem before {x y : α} (g:S.group x=S.group y)
    (layer : if S.endBit x then S.layer y<S.layer x else S.layer x<S.layer y) : S.index x<S.index y := by
  apply (S.compare x y).mpr (.inr ⟨g,?_⟩)
  cases h:S.endBit x <;> simp only [h,Bool.false_eq_true,↓reduceIte] at layer ⊢
  all_goals apply (pk _ (Fin.isLt _) (Fin.isLt _) (Fin.isLt _) (Fin.isLt _)).mpr;exact Or.inl layer

def Hit (f : Fin (Fintype.card α) → Fin a) (l : Fin q) (c : Fin a) :=
  ∃ x y,S.layer x=l ∧ S.layer y=l ∧ S.group x=S.group y ∧ f (S.index x)<c ∧ c≤f (S.index y)

theorem ticket {f : Fin (Fintype.card α) → Fin a} {l : Fin q} (h : ¬S.Clean f l) : ∃ c,S.Hit f l c := by
  unfold Clean at h;push_neg at h;obtain ⟨x,y,hx,hy,g,e⟩:=h
  rcases lt_or_gt_of_ne e with lt|lt
  · exact ⟨_,x,y,hx,hy,g,lt,le_rfl⟩
  · exact ⟨_,y,x,hy,hx,g.symm,lt,le_rfl⟩

theorem unique_ticket {f : Fin (Fintype.card α) → Fin a} (hf : Monotone f)
    {i j : Fin q} {c : Fin a} (p : S.Hit f i c) (v : S.Hit f j c) : i=j := by
  obtain ⟨x,y,hx,hy,g,lo,hi⟩:=p
  obtain ⟨u,w,hu,hw,g',lo',hi'⟩:=v
  by_contra ne
  rcases lt_trichotomy (S.group x) (S.group u) with lt|eq|gt
  · have z := (S.compare y u).mpr (.inl (show S.group y<S.group u from g.symm ▸ lt))
    exact lo'.not_ge (hi.trans (hf z.le))
  · have e₁ : S.group y=S.group u := g.symm.trans eq
    have e₂ : S.group w=S.group x := g'.symm.trans eq.symm
    have be : S.endBit y=S.endBit w := bit_eq (e₁.trans g')
    by_cases fwd : (if S.endBit y then j < i else i < j)
    · have z:=S.before e₁ (by simpa only [hu,hy] using fwd)
      exact lo'.not_ge (hi.trans (hf z.le))
    · have z:=S.before e₂ (by rw [←be,hx,hw];cases h:S.endBit y <;> simp only [h,Bool.false_eq_true,↓reduceIte,not_lt] at fwd ⊢ <;> omega)
      exact lo.not_ge (hi'.trans (hf z.le))
  · have z := (S.compare w x).mpr (.inl (show S.group w<S.group x from g'.symm ▸ gt))
    exact lo.not_ge (hi'.trans (hf z.le))
end Side

theorem clean {M : Fin a → Fin b → Option Bool} {x : Fin (size M q) → Fin a}
    {y : Fin (size M q) → Fin b} (mx : Monotone x) (my : Monotone y) (budget : a+b<q) :
    ∃ l,(rowSide M).Clean x l ∧ (colSide M).Clean y l := by
  by_contra! fail
  let Hit (l : Fin q) : Fin a ⊕ Fin b → Prop := Sum.elim ((rowSide M).Hit x l) ((colSide M).Hit y l)
  have pick (l : Fin q) : ∃ t,Hit l t := by
    by_cases h:(rowSide M).Clean x l
    · obtain ⟨v,hv⟩:=(colSide M).ticket (fail l h);exact ⟨.inr v,hv⟩
    · obtain ⟨v,hv⟩:=(rowSide M).ticket h;exact ⟨.inl v,hv⟩
  choose t ht using pick
  have inj : Function.Injective t := by
    intro i j e;have p:=ht i;have v:=ht j;rw [e] at p
    cases z:t j with
    | inl r => rw [z] at p v;exact (rowSide M).unique_ticket mx p v
    | inr c => rw [z] at p v;exact (colSide M).unique_ticket my p v
  have le:=Fintype.card_le_of_injective t inj;simp at le;omega

end
end CyclicGrid.HostMarks
