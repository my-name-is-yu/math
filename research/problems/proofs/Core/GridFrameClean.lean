import Core.GridFrameRigidity
namespace CyclicGrid.Frame
open Finset Equiv
noncomputable section
open Classical

/-- Intervals on one axis for different repetitions are disjoint. More
repetitions than the total number of horizontal and vertical cuts leave
one repetition unsplit at every strip end. -/
structure Blocks (k q t : ℕ) where
  atPos : Fin q → Ends k → Fin 4 → Fin t
  disjoint : ∀ i j e f,i≠j →
    (∀ u v,atPos i e u<atPos j f v) ∨ (∀ u v,atPos j f v<atPos i e u)
def Clean {k q t : ℕ} (P : Blocks k q t) (x : Fin t → Fin k) (s : Fin q) :=
  ∀ e u,x (P.atPos s e u)=x (P.atPos s e 0)
private theorem conflict {k q t : ℕ} (P : Blocks k q t) (x : Fin t → Fin k) (h : Monotone x)
    (z : Fin q) (bad : ¬Clean P x z) :
    ∃ c : Fin k,0<c.val ∧ ∃ e i j,x (P.atPos z e i)<c ∧ c≤x (P.atPos z e j) := by
  unfold Clean at bad;push_neg at bad
  obtain ⟨e,i,ne⟩ := bad
  rcases lt_or_gt_of_ne ne with hi|hi
  · exact ⟨_,Nat.zero_lt_of_lt hi,e,i,0,hi,le_rfl⟩
  · exact ⟨_,Nat.zero_lt_of_lt hi,e,0,i,hi,le_rfl⟩

private theorem different {k q t : ℕ} (P : Blocks k q t) (x : Fin t → Fin k) (h : Monotone x)
    {i j : Fin q} (ne : i≠j) (c : Fin k)
    (u : ∃ e a b,x (P.atPos i e a)<c ∧ c≤x (P.atPos i e b))
    (v : ∃ e a b,x (P.atPos j e a)<c ∧ c≤x (P.atPos j e b)) : False := by
  obtain ⟨e,es,ed,low,hi⟩ := u;obtain ⟨f,fs,fd,lo,hi'⟩ := v
  rcases P.disjoint i j e f ne with gap|gap
  · exact lo.not_ge (hi.trans (h (gap ed fs).le))
  · exact low.not_ge (hi'.trans (h (gap es fd).le))

theorem clean_block {k q t : ℕ} (P Q : Blocks k q t) (x y : Fin t → Fin k) (mx : Monotone x) (my : Monotone y)
    (budget : 2*k<q) : ∃ l,Clean P x l ∧ Clean Q y l := by
  by_contra! fail
  have ticket (i : Fin q) : ∃ d : Bool × Fin k,if d.1 then
      ∃ e a b,y (Q.atPos i e a)<d.2 ∧ d.2≤y (Q.atPos i e b) else
      ∃ e a b,x (P.atPos i e a)<d.2 ∧ d.2≤x (P.atPos i e b) := by
    by_cases h : Clean P x i
    · obtain ⟨z,_,rest⟩ := conflict Q y my i (fail i h);exact ⟨(true,z),rest⟩
    · obtain ⟨z,_,rest⟩ := conflict P x mx i h;exact ⟨(false,z),rest⟩
  choose d hd using ticket
  have inj : Function.Injective d := by
    intro i j eq;by_contra ne;have u := hd i;have v := hd j
    rw [eq] at u; cases a : (d j).1 <;> simp only [a,Bool.false_eq_true,↓reduceIte] at u v
    · exact different P x mx ne _ u v
    · exact different Q y my ne _ u v
  have hc := Fintype.card_le_of_injective d inj
  simp at hc;omega

end
end CyclicGrid.Frame
