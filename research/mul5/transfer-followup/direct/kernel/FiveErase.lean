import FivePowerLower
import FactorPlanes
import SliceShadows

namespace FiveBlock
open BooleanShadows Submodule AffineSlice

private theorem projected_gate {A : Type} [AddCommGroup A] [Module BooleanShadows.F A]
    (a b : Wire (A × B) BooleanShadows.F) :
    projectNew A (gate a b) =
      FactorPlanes.affineProd (onY a) (onY b) a.off b.off := by
  change (affines B).mkQ (fun t => a.eval ((LinearMap.inr BooleanShadows.F A B) t + 0)
    * b.eval ((LinearMap.inr BooleanShadows.F A B) t + 0)) = _
  simp [gate, onY, Wire.eval, FactorPlanes.affineProd]

private theorem new_as_snd {A : Type} [AddCommGroup A] [Module BooleanShadows.F A] (t : Fin 5) :
    liftNew A (output t) = (affines (A × B)).mkQ (H t ∘ Prod.snd) := by
  change (affines (A × B)).mkQ (fun x => H t ((LinearMap.snd BooleanShadows.F A B) x + 0)) = _
  simp [Function.comp_def]

/-- Interface of the finite polar-and-determinant certificate. -/
def HasTransversePairs : Prop := ∀ (a b c d : B →ₗ[BooleanShadows.F] BooleanShadows.F),
  a ≠ 0 → b ≠ 0 → a ≠ b → c ≠ 0 → d ≠ 0 → c ≠ d →
    ¬((c = a ∨ c = b ∨ c = a+b) ∧ (d = a ∨ d = b ∨ d = a+b)) →
    ∃ (x y : B) (u v : B →ₗ[BooleanShadows.F] BooleanShadows.F),
      (u = a ∨ u = b ∨ u = a+b) ∧ (v = c ∨ v = d ∨ v = c+d) ∧
      (∀ i, H i (x+y) = H i x + H i y) ∧ u x * v y + u y * v x = 1

theorem erase_of_transverse (ht : HasTransversePairs)
    (A : Type) [AddCommGroup A] [Module BooleanShadows.F A] : CanErase A := by
  rintro g h hg hh hfirst hsecond
  obtain ⟨a,b,rfl⟩ := (isProduct_iff_wire _).mp hg
  obtain ⟨c,d,rfl⟩ := (isProduct_iff_wire _).mp hh
  let T := span BooleanShadows.F (Set.range (fun o : Option (Fin 5) =>
    o.casesOn' (projectNew A (gate a b)) output))
  have hm : projectNew A (gate a b) ∈ T := subset_span ⟨none,rfl⟩
  change projectNew A (gate c d) ∉ T at hsecond
  rw [projected_gate] at hfirst hsecond hm
  obtain ⟨⟨ha,hb,hab⟩, ⟨hc,hd,hcd⟩, distinct⟩ :=
    FactorPlanes.nondegenerate_planes_of_outside _ _ _ _ _ _ _ _ hfirst hsecond hm
  obtain ⟨x,y,u,v,hu,hv,hiso,hdet⟩ := ht _ _ _ _ ha hb hab hc hd hcd distinct
  have hzero (t : Fin 5) : H t 0 = 0 := by fin_cases t <;> rfl
  obtain ⟨w,ho,hab0,hcd0⟩ := zero_shadows_pair H a b c d x y u v hu hv hzero hiso hdet
  refine ⟨w.lin,w.off,fun i => ?_,hab0,hcd0⟩
  rw [new_as_snd (A := A)]
  exact ho i

end FiveBlock
