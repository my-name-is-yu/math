import Core.GridFrameRigidity
namespace CyclicGrid.Frame
open Equiv Finset
noncomputable section
open Classical

theorem fiber_le {α β γ δ : Type*} [Fintype α] [Fintype β] [DecidableEq γ] [DecidableEq δ] (f : α → γ) (g : β → δ)
    (E : Bool → α ≃ β) (r : γ) (c : δ)
    (onto : ∀ x,f x=r → ∃ b,g (E b x)=c)
    (apart : ∀ y,f ((E false).symm y)≠f ((E true).symm y)) :
    Fintype.card {x // f x=r} ≤ Fintype.card {y // g y=c} := by
  choose b hb using fun x : {x // f x=r} => onto x x.property
  let F (x : {x // f x=r}) : {y // g y=c} := ⟨E (b x) x,hb x⟩
  apply Fintype.card_le_of_injective F
  intro x y eq
  have h : E (b x) x.val=E (b y) y.val := congrArg Subtype.val eq
  have xx := x.property;have yy := y.property
  apply Subtype.ext
  by_cases e : b x=b y
  · rw [e] at h;exact (E _).injective h
  · cases ex : b x <;> cases ey : b y <;> simp_all only [false_ne_true,true_ne_false,ne_eq,not_true_eq_false]
    all_goals
      first | exact False.elim ((apart (E true y.val)) (by rw [←h,Equiv.symm_apply_apply,h,Equiv.symm_apply_apply,xx,yy])) |
        exact False.elim ((apart (E true x.val)) (by rw [h,Equiv.symm_apply_apply,←h,Equiv.symm_apply_apply,xx,yy]))

private theorem both {α : Type*} (y z u v : α) (sep : u≠v)
    (gu : u=y ∨ u=z) (gv : v=y ∨ v=z) : (u=y ∨ v=y) ∧ (u=z ∨ v=z) := by grind

/-- A locally injective assignment of the doubled strip ends to a pure
cycle fixes both ends of each physical strip, for any cyclic order. -/
theorem rigid {k : ℕ} (two : 2≤k) (rs cs : Perm (Fin k)) (p : Bool → Perm (Fin k))
    (edgeA : ∀ i,p false (rs i)=cs i)
    (edgeB : ∀ i,p true (rs (finRotate k i))=cs i)
    (E : Bool → Ends k ≃ Ends k) (f g : Ends k → Fin k)
    (rowOrd : ∀ i j : Fin k,i<j → ∀ s t,f (i,s)≤f (j,t))
    (colOrd : ∀ i j : Fin k,i<j → ∀ s t,g (i,s)≤g (j,t))
    (sepR : ∀ x,g (E false x)≠g (E true x))
    (sepC : ∀ y,f ((E false).symm y)≠f ((E true).symm y))
    (occ : ∀ b x,∃ c,p c (f x)=g (E b x)) :
    (∀ i s,f (i,s)=i) ∧ (∀ j s,g (j,s)=j) := by
  have ro (x c) : ∃ b,g (E b x)=p c (f x) := by
    have each b : g (E b x)=p false (f x) ∨ g (E b x)=p true (f x) := by
      obtain ⟨d,hd⟩ := occ b x;cases d <;> simp [←hd]
    have h := both _ _ _ _ (sepR x) (each false) (each true)
    cases c with
    | false => rcases h.1 with z|z;exact ⟨false,z⟩;exact ⟨true,z⟩
    | true => rcases h.2 with z|z;exact ⟨false,z⟩;exact ⟨true,z⟩
  have co (y c) : ∃ b,f ((E b).symm y)=(p c).symm (g y) := by
    have each b : f ((E b).symm y)=(p false).symm (g y) ∨ f ((E b).symm y)=(p true).symm (g y) := by
      obtain ⟨d,hd⟩ := occ b ((E b).symm y)
      rw [Equiv.apply_symm_apply] at hd
      have z := (p d).eq_symm_apply.mpr hd
      cases d <;> simp [z]
    have h := both _ _ _ _ (sepC y) (each false) (each true)
    cases c with
    | false => rcases h.1 with z|z;exact ⟨false,z⟩;exact ⟨true,z⟩
    | true => rcases h.2 with z|z;exact ⟨false,z⟩;exact ⟨true,z⟩
  have onEdge (r c : Fin k) (d : Bool) (e : p d r=c) : fiber f r=fiber g c := by
    unfold fiber
    apply le_antisymm
    · refine (fiber_le f g E r c ?_ sepC);intro x hx
      simpa [hx,e] using ro x d
    · refine (fiber_le g f (fun b => (E b).symm) c r ?_ sepR);intro y hy
      simpa [hy,←e] using co y d
  obtain ⟨u,v⟩ := two_sheets two rs cs f g (fun i => onEdge _ _ false (edgeA i))
    (fun i => onEdge _ _ true (edgeB i))
  exact ⟨pin_ends f u rowOrd,pin_ends g v colOrd⟩

end
end CyclicGrid.Frame
