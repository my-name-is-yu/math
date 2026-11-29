import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! Exact Boolean functions over F₂ modulo affine functions. -/
namespace BooleanShadows

abbrev F := ZMod 2
variable (A B : Type*) [AddCommGroup A] [Module F A] [AddCommGroup B] [Module F B]

/-- An affine Boolean function has a linear part and a constant. -/
def affines : Submodule F (A → F) where
  carrier := {f | ∃ (l : A →ₗ[F] F) (c : F), ∀ x, f x = l x + c}
  zero_mem' := ⟨0, 0, by simp⟩
  add_mem' := by
    rintro f g ⟨l,c,h⟩ ⟨m,d,i⟩
    exact ⟨l+m,c+d,fun x => by simp [h,i]; ring⟩
  smul_mem' := by
    rintro s f ⟨l,c,h⟩
    exact ⟨s • l,s*c,fun x => by simp [h,mul_add]⟩

abbrev Shadow := (A → F) ⧸ affines A

/-- Each admissible gate is literally the class of a product of two affine
functions. Constants and degenerate products are allowed. -/
def IsProduct (q : Shadow A) : Prop :=
  ∃ f ∈ affines A, ∃ g ∈ affines A, q = (affines A).mkQ (fun x => f x * g x)

/-- Pullback by the affine input substitution `x ↦ L x + b`. -/
def pull (L : A →ₗ[F] B) (b : B) : (B → F) →ₗ[F] (A → F) where
  toFun f := fun x => f (L x + b)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem pull_affine (L : A →ₗ[F] B) (b : B) {f : B → F} (hf : f ∈ affines B) :
    pull A B L b f ∈ affines A := by
  obtain ⟨l,c,h⟩ := hf
  exact ⟨l.comp L,l b+c,fun x => by simp [pull,h,add_assoc]⟩

/-- The induced map on shadows is linear. This works on all functions. -/
def restrict (L : A →ₗ[F] B) (b : B) : Shadow B →ₗ[F] Shadow A :=
  (affines B).mapQ (affines A) (pull A B L b) (fun _ hf => pull_affine A B L b hf)

@[simp] theorem restrict_repr (L : A →ₗ[F] B) (b : B) (f : B → F) :
    restrict A B L b ((affines B).mkQ f) = (affines A).mkQ ((pull A B L b) f) := rfl

theorem restrict_product (L : A →ₗ[F] B) (b : B) {q : Shadow B} (hq : IsProduct B q) :
    IsProduct A (restrict A B L b q) := by
  obtain ⟨f,hf,g,hg,rfl⟩ := hq
  exact ⟨_,pull_affine A B L b hf,_,pull_affine A B L b hg,rfl⟩

theorem zero_on_slice (L : A →ₗ[F] B) (b : B) {f : B → F}
    (hf : (pull A B L b) f ∈ affines A) :
    restrict A B L b ((affines B).mkQ f) = 0 := by
  change (pull A B L b) f ∈ LinearMap.ker (affines A).mkQ
  rwa [Submodule.ker_mkQ]

theorem product_affine_of_constant_or_sum {f g : A → F} (hf : f ∈ affines A) (hg : g ∈ affines A)
    (hc : (∃ c, ∀ x, f x = c) ∨ (∃ c, ∀ x, g x = c) ∨
      (∃ c, ∀ x, f x + g x = c)) : (fun x => f x * g x) ∈ affines A := by
  rcases hc with ⟨c,h⟩ | ⟨c,h⟩ | ⟨c,h⟩
  · convert (affines A).smul_mem c hg using 1
    funext x
    simp [h]
  · convert (affines A).smul_mem c hf using 1
    funext x
    simp [h,mul_comm]
  · convert (affines A).smul_mem (c+1) hf using 1
    funext x
    have he := h x
    change f x * g x = (c+1) * f x
    rw [← he]
    have idem : ∀ t : F, t * t = t := by decide
    have twice : ∀ t : F, t + t = 0 := by decide
    calc
      _ = ((f x * f x + f x) + f x * g x) := by rw [idem,twice,zero_add]
      _ = _ := by ring

end BooleanShadows
