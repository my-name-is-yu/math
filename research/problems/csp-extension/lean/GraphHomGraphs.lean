import GraphHomValue
import Mathlib.Combinatorics.SimpleGraph.Finite

noncomputable section
namespace GraphHomCount
open Finset
variable {v m : ℕ}

private abbrev Incident (H : Pattern v m) (a : Fin v) :=
  {j : Fin m // (H.edge j).1=a ∨ (H.edge j).2=a}

private def other (H : Pattern v m) (a : Fin v) (j : Incident H a) :=
  if (H.edge j).1=a then (H.edge j).2 else (H.edge j).1

private theorem endpoints_other (H : Pattern v m) (a : Fin v) (j : Incident H a) :
    H.edge j=(a,other H a j) ∨ H.edge j=(other H a j,a) := by
  rcases j.property with h|h
  · exact Or.inl (Prod.ext h (by simp [other,h]))
  · have neq : (H.edge j).1≠a := (h ▸ H.increasing j).ne
    exact Or.inr (Prod.ext (by simp [other,neq]) h)

theorem degree_eq (H : Pattern v m) (a : Fin v) [Fintype ((graph H).neighborSet a)] :
    degree H a=(graph H).degree a := by
  classical
  let f (j : Incident H a) : (graph H).neighborSet a := ⟨other H a j,⟨j.val,endpoints_other H a j⟩⟩
  have inj : Function.Injective f := by
    intro j l eq
    have e : other H a j=other H a l := congrArg Subtype.val eq
    have h := endpoints_other H a j
    rw [e] at h
    rcases h with h|h <;> rcases endpoints_other H a l with h'|h'
    · exact Subtype.ext (H.uniqueEdge (h.trans h'.symm))
    · have u := H.increasing j; have t := H.increasing l
      rw [h] at u; rw [h'] at t; exact (lt_asymm u t).elim
    · have u := H.increasing j; have t := H.increasing l
      rw [h] at u; rw [h'] at t; exact (lt_asymm u t).elim
    · exact Subtype.ext (H.uniqueEdge (h.trans h'.symm))
  have sur : Function.Surjective f := by
    rintro ⟨b,⟨j,h|h⟩⟩
    · refine ⟨⟨j,Or.inl (by simp [h])⟩,Subtype.ext ?_⟩
      simp [f,other,h]
    · have neq : b≠a := by have lt := H.increasing j; simpa [h] using lt.ne
      refine ⟨⟨j,Or.inr (by simp [h])⟩,Subtype.ext ?_⟩
      simp [f,other,h,neq]
  have eq := Fintype.card_congr (Equiv.ofBijective f ⟨inj,sur⟩)
  rw [SimpleGraph.card_neighborSet_eq_degree] at eq
  simpa only [Incident,Fintype.card_subtype,degree] using eq

/-- Every labeled finite simple graph has an input edge list. Its order is
arbitrary. The counting machine accepts any valid order. -/
theorem present (P : SimpleGraph (Fin v)) : ∃ m,∃ H : Pattern v m,graph H=P := by
  classical
  let E := {e : Fin v×Fin v // e.1<e.2 ∧ P.Adj e.1 e.2}
  let en := (Fintype.equivFin E).symm
  let H : Pattern v (Fintype.card E) := ⟨fun j => (en j).val,fun j => (en j).property.1,
    fun _ _ h => en.injective (Subtype.ext h)⟩
  refine ⟨_,H,?_⟩
  ext a b
  constructor
  · rintro ⟨j,h|h⟩
    · have e := (en j).property.2; change P.Adj (H.edge j).1 (H.edge j).2 at e; simpa [h] using e
    · have e := (en j).property.2; change P.Adj (H.edge j).1 (H.edge j).2 at e; simpa [h] using e.symm
  · intro h
    rcases lt_or_gt_of_ne h.ne with lo|hi
    · let e : E := ⟨(a,b),lo,h⟩
      exact ⟨en.symm e,Or.inl (congrArg Subtype.val (en.apply_symm_apply e))⟩
    · let e : E := ⟨(b,a),hi,h.symm⟩
      exact ⟨en.symm e,Or.inr (congrArg Subtype.val (en.apply_symm_apply e))⟩
end GraphHomCount
