import FivePower
import Mathlib.Algebra.Field.ZMod

namespace FiveBlock
open BooleanShadows Submodule

section Step
variable {A : Type} [AddCommGroup A] [Module F A]

/-- The block selection condition makes no reference to larger powers.
It is entirely a statement about affine products on the six-variable cube. -/
def Selectable : Prop :=
  ∀ {r : ℕ} (t : Fin r → Shadow B), (∀ i, IsProduct B (t i)) →
    S ≤ span F (Set.range t) →
    ∃ i j, LinearIndependent F output ∧ t i ∉ S ∧
      t j ∉ span F (Set.range (fun o : Option (Fin 5) => o.casesOn' (t i) output))

/-- Once two projected products have separate quotient classes, a graph
substitution can make both products and all fresh block outputs affine. -/
def CanErase (A : Type) [AddCommGroup A] [Module F A] : Prop :=
  ∀ (g h : Shadow (A × B)), IsProduct (A × B) g → IsProduct (A × B) h →
    projectNew A g ∉ S →
    projectNew A h ∉ span F (Set.range (fun o : Option (Fin 5) =>
      o.casesOn' (projectNew A g) output)) →
    ∃ (L : A →ₗ[F] B) (c : B),
      let slice := restrict A (A × B) (LinearMap.id.prod L) (0,c)
      (∀ t, slice (liftNew A (output t)) = 0) ∧ slice g = 0 ∧ slice h = 0

theorem remove_seven (selectable : Selectable) (erase : CanErase A)
    {r : ℕ} {T : Submodule F (Shadow A)} (h : Achieves (A × B) (addBlock A T) r) :
    ∃ s, Achieves A T s ∧ s+7 ≤ r := by
  rcases h with ⟨gs, hp, hgs⟩
  let projected := projectNew A ∘ gs
  have hp' (i : Fin r) : IsProduct B (projected i) :=
    restrict_product B (A × B) (LinearMap.inr F A B) 0 (hp i)
  obtain ⟨i,j,hind,hi,hj⟩ := selectable projected hp' (projection_covers A hgs)
  obtain ⟨L,c,h0,hi0,hj0⟩ := erase (gs i) (gs j) (hp i) (hp j) hi hj
  let old := fun t => liftNew A (output t)
  let slice := restrict A (A × B) (LinearMap.id.prod L) (0,c)
  have hproj : projectNew A ∘ old = output := by
    funext t; exact project_lift A _
  have hind' := Eq.mpr (congrArg (fun z : Fin 5 → Shadow B => LinearIndependent F z) hproj) hind
  have hi' := Eq.mpr (congrArg (fun z : Fin 5 → Shadow B =>
    projectNew A (gs i) ∉ span F (Set.range z)) hproj) hi
  have hj' := Eq.mpr (congrArg (fun z : Fin 5 → Shadow B =>
    projectNew A (gs j) ∉ span F (Set.range (fun o : Option (Fin 5) =>
      o.casesOn' (projectNew A (gs i)) z))) hproj) hj
  have compression : ∃ (s : ℕ) (pick : Fin s → Fin r), Function.Injective pick ∧
      s + 7 ≤ r ∧ span F (Set.range ((slice ∘ gs) ∘ pick)) =
        span F (Set.range (slice ∘ gs)) := by
    refine FlatCompression.five_plus_two (K := F) (V := Shadow (A × B))
      (W := Shadow A) (B := Shadow B) (r := r) gs old i j slice (projectNew A)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · exact fun t => hgs (new_output_belongs A T t)
    · exact h0
    · exact hi0
    · exact hj0
    · exact hind'
    · exact hi'
    · exact hj'
  obtain ⟨s,pick,_,hb,hs⟩ := compression
  refine ⟨s,⟨(slice ∘ gs) ∘ pick, fun t => ?_, ?_⟩,hb⟩
  · exact restrict_product A (A × B) (LinearMap.id.prod L) (0,c) (hp _)
  · rw [hs]
    refine (old_target_survives A T L c).trans ?_
    have hm := Submodule.map_mono (f := slice) hgs
    rwa [Submodule.map_span, ← Set.range_comp] at hm

end Step

theorem powers_seven (sel : Selectable) (erase : ∀ (A : Type) [AddCommGroup A] [Module F A], CanErase A)
    {k r : ℕ} (h : Achieves (power k).Inputs (power k).target r) : k * 7 ≤ r := by
  apply FlatCompression.iterate
    (implements := fun n m => Achieves (power n).Inputs (power n).target m)
    (cost := 7) _ k r h
  intro n m hn
  exact remove_seven sel (erase (power n).Inputs) hn

end FiveBlock
