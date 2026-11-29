import FiveBlockModel
import FlatCompression
import Mathlib.LinearAlgebra.Prod

namespace FiveBlock
open BooleanShadows Submodule

variable (A : Type) [AddCommGroup A] [Module F A]

/-- Pullback along a coordinate projection embeds the old outputs or the
new outputs into the target on the product of their independent inputs. -/
def liftOld : Shadow A →ₗ[F] Shadow (A × B) :=
  restrict (A × B) A (LinearMap.fst F A B) 0

def liftNew : Shadow B →ₗ[F] Shadow (A × B) :=
  restrict (A × B) B (LinearMap.snd F A B) 0

def projectNew : Shadow (A × B) →ₗ[F] Shadow B :=
  restrict B (A × B) (LinearMap.inr F A B) 0

def addBlock (T : Submodule F (Shadow A)) : Submodule F (Shadow (A × B)) :=
  T.map (liftOld A) ⊔ S.map (liftNew A)

/-- Each system records its space of inputs and its outputs modulo all free
affine functions. -/
structure Problem where
  Inputs : Type
  [addGroup : AddCommGroup Inputs]
  [vec : Module F Inputs]
  target : Submodule F (Shadow Inputs)

attribute [instance] Problem.addGroup Problem.vec

/-- The actual five-output problem on k independent blocks. -/
def power : ℕ → Problem
  | 0 => { Inputs := Fin 0 → F, target := ⊥ }
  | n+1 => { Inputs := (power n).Inputs × B, target := addBlock _ (power n).target }

/-- A budget of r flat ANDs on inputs A with target T. -/
def Achieves (T : Submodule F (Shadow A)) (r : ℕ) : Prop :=
  ∃ gs : Fin r → Shadow A, (∀ i, IsProduct A (gs i)) ∧ T ≤ span F (Set.range gs)

@[simp] theorem project_lift (q : Shadow B) : projectNew A (liftNew A q) = q := by
  induction q using Submodule.Quotient.induction_on with
  | _ f =>
    have h : (fun x : B => f ((0, x) + (0 : A × B)).2) = f := by simp
    change (affines B).mkQ (fun x => f (((LinearMap.inr F A B) x + 0).2 + 0)) = (affines B).mkQ f
    simp

theorem old_target_survives (T : Submodule F (Shadow A)) (L : A →ₗ[F] B) (c : B) :
    T ≤ (addBlock A T).map (restrict A (A × B) (LinearMap.id.prod L) (0,c)) := by
  intro q hq
  refine ⟨liftOld A q, (le_sup_left : T.map (liftOld A) ≤ addBlock A T)
    ⟨q,hq,rfl⟩, ?_⟩
  induction q using Submodule.Quotient.induction_on with
  | _ f =>
    change (affines A).mkQ (fun x => f (((LinearMap.id.prod L) x + (0,c)).1 + 0)) = (affines A).mkQ f
    simp

theorem new_output_belongs (T : Submodule F (Shadow A)) (j : Fin 5) :
    liftNew A (output j) ∈ addBlock A T :=
  (le_sup_right : S.map (liftNew A) ≤ addBlock A T)
    ⟨output j, subset_span ⟨j,rfl⟩,rfl⟩

theorem projection_covers {r : ℕ} {gs : Fin r → Shadow (A × B)} {T : Submodule F (Shadow A)}
    (h : addBlock A T ≤ span F (Set.range gs)) :
    S ≤ span F (Set.range (projectNew A ∘ gs)) := by
  apply span_le.mpr
  rintro _ ⟨i,rfl⟩
  have hmem := h (new_output_belongs A T i)
  have hp := apply_mem_span_image_of_mem_span (projectNew A) hmem
  rwa [← Set.range_comp, project_lift] at hp

end FiveBlock
