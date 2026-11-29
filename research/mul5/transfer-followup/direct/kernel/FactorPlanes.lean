import BooleanShadows

/-! Nonzero distinct Boolean product shadows have nondegenerate distinct
factor planes. Constants in each operand are arbitrary. -/
namespace FactorPlanes
open BooleanShadows
variable {B : Type*} [AddCommGroup B] [Module F B]

def prodShadow (a b : B →ₗ[F] F) : Shadow B :=
  (affines B).mkQ (fun x => a x * b x)

def affineProd (a b : B →ₗ[F] F) (u v : F) : Shadow B :=
  (affines B).mkQ (fun x => (a x + u) * (b x + v))

theorem affineProd_eq (a b : B →ₗ[F] F) (u v : F) :
    affineProd a b u v = prodShadow a b := by
  apply (Submodule.Quotient.eq (affines B)).mpr
  refine ⟨v • a + u • b, u*v, ?_⟩
  intro x
  change (a x + u) * (b x + v) - a x*b x = (v*a x+u*b x) + u*v
  ring

theorem prodShadow_comm (a b : B →ₗ[F] F) :
    prodShadow a b = prodShadow b a := by simp [prodShadow,mul_comm]

@[simp] theorem prodShadow_zero_left (a : B →ₗ[F] F) : prodShadow 0 a = 0 := by
  change _ = _
  apply (Submodule.Quotient.mk_eq_zero _).mpr
  exact ⟨0,0,by simp⟩

@[simp] theorem prodShadow_zero_right (a : B →ₗ[F] F) : prodShadow a 0 = 0 :=
  (prodShadow_comm _ _).trans (prodShadow_zero_left _)

@[simp] theorem prodShadow_self (a : B →ₗ[F] F) : prodShadow a a = 0 := by
  apply (Submodule.Quotient.mk_eq_zero _).mpr
  refine ⟨a,0,fun x => ?_⟩
  exact (show ∀ t : F, t*t=t+0 by decide) (a x)

theorem prodShadow_add_left (a b : B →ₗ[F] F) :
    prodShadow (a+b) b = prodShadow a b := by
  apply (Submodule.Quotient.eq (affines B)).mpr
  refine ⟨b,0,fun x => ?_⟩
  exact (show ∀ s t : F, (s+t)*t-s*t=t+0 by decide) (a x) (b x)

theorem prodShadow_add_right (a b : B →ₗ[F] F) :
    prodShadow a (a+b) = prodShadow a b := by
  rw [prodShadow_comm a (a+b), add_comm a b, prodShadow_add_left, prodShadow_comm b a]

/-- The hypotheses refer to actual product functions modulo all affine
functions; the conclusion refers only to the linear parts of their factors. -/
theorem nondegenerate_planes_of_ne (a b c d : B →ₗ[F] F) (u v w z : F)
    (hn₁ : affineProd a b u v ≠ 0) (hn₂ : affineProd c d w z ≠ 0)
    (hne : affineProd a b u v ≠ affineProd c d w z) :
    (a ≠ 0 ∧ b ≠ 0 ∧ a ≠ b) ∧ (c ≠ 0 ∧ d ≠ 0 ∧ c ≠ d) ∧
    ¬((c=a ∨ c=b ∨ c=a+b) ∧ (d=a ∨ d=b ∨ d=a+b)) := by
  simp only [affineProd_eq] at hn₁ hn₂ hne
  have proper (x y : B →ₗ[F] F) (h : prodShadow x y ≠ 0) : x ≠ 0 ∧ y ≠ 0 ∧ x ≠ y := by
    refine ⟨fun hz => ?_, fun hz => ?_, fun he => ?_⟩
    · simpa [hz] using h
    · simpa [hz] using h
    · simpa [he] using h
  refine ⟨proper a b hn₁, proper c d hn₂, ?_⟩
  rintro ⟨hc,hd⟩
  rcases hc with rfl | rfl | rfl <;> rcases hd with rfl | rfl | rfl
  all_goals first
    | exact hn₂ (prodShadow_self _)
    | exact hne rfl
    | exact hne (prodShadow_comm _ _)
    | exact hne (prodShadow_add_left _ _).symm
    | exact hne (prodShadow_add_right _ _).symm
    | exact hne ((prodShadow_add_left _ _).symm.trans (prodShadow_comm _ _))
    | exact hne ((prodShadow_add_right _ _).symm.trans (prodShadow_comm _ _))

/-- Choosing two products successively outside the span of previously
selected directions supplies the geometric hypotheses. -/
theorem nondegenerate_planes_of_outside (a b c d : B →ₗ[F] F) (u v w z : F)
    {S T : Submodule F (Shadow B)}
    (hi : affineProd a b u v ∉ S) (hj : affineProd c d w z ∉ T)
    (hit : affineProd a b u v ∈ T) :
    (a ≠ 0 ∧ b ≠ 0 ∧ a ≠ b) ∧ (c ≠ 0 ∧ d ≠ 0 ∧ c ≠ d) ∧
    ¬((c=a ∨ c=b ∨ c=a+b) ∧ (d=a ∨ d=b ∨ d=a+b)) :=
  nondegenerate_planes_of_ne _ _ _ _ _ _ _ _
    (fun h => hi (h ▸ S.zero_mem)) (fun h => hj (h ▸ T.zero_mem))
    (fun h => hj (h ▸ hit))

#print axioms nondegenerate_planes_of_outside
end FactorPlanes
