import AffineSlice
import BooleanShadows

namespace AffineSlice
open BooleanShadows

variable {X Y : Type*} [AddCommGroup X] [Module F X] [AddCommGroup Y] [Module F Y]

theorem exists_wire {f : X → F} (h : f ∈ affines X) :
    ∃ w : Wire X F, f = w.eval := by
  obtain ⟨l,c,hw⟩ := h
  exact ⟨⟨l,c⟩, funext hw⟩

/-- Canonical representative for a supplied product. -/
def gate (a b : Wire X F) : Shadow X :=
  (affines X).mkQ (fun t => a.eval t * b.eval t)

theorem isProduct_iff_wire (g : Shadow X) :
    IsProduct X g ↔ ∃ a b : Wire X F, g = gate a b := by
  constructor
  · rintro ⟨f, hf, p, hp, rfl⟩
    obtain ⟨a,rfl⟩ := exists_wire hf
    obtain ⟨b,rfl⟩ := exists_wire hp
    exact ⟨a,b,rfl⟩
  · rintro ⟨a,b,rfl⟩
    exact ⟨_, ⟨a.lin,a.off,fun _ => rfl⟩, _, ⟨b.lin,b.off,fun _ => rfl⟩, rfl⟩

def slice (B : Wire X Y) : Shadow (X × Y) →ₗ[F] Shadow X :=
  restrict X (X × Y) (LinearMap.id.prod B.lin) (0, B.off)

/-- An affine pullback has zero quadratic shadow. -/
theorem zero_shadow (B : Wire X Y) (f : X × Y → F) (w : Wire X F)
    (h : ∀ t, w.eval t = f (t, B.eval t)) : slice B ((affines (X×Y)).mkQ f) = 0 := by
  apply zero_on_slice
  refine ⟨w.lin, w.off, fun t => ?_⟩
  change f (((LinearMap.id.prod B.lin) t) + (0,B.off)) = w.eval t
  simpa [Wire.eval] using (h t).symm

/-- Graph lemma with the conclusion formulated as exact vanishing of the
five output shadows and the two gate shadows. -/
theorem zero_shadows_pair {I : Type*} (H : I → Y → F)
    (a₁ b₁ a₂ b₂ : Wire (X × Y) F) (x y : Y) (u v : Y →ₗ[F] F)
    (hu : u=onY a₁ ∨ u=onY b₁ ∨ u=onY a₁+onY b₁)
    (hv : v=onY a₂ ∨ v=onY b₂ ∨ v=onY a₂+onY b₂)
    (hzero : ∀ k, H k 0 = 0) (hiso : ∀ k, H k (x+y) = H k x + H k y)
    (hdet : u x * v y + u y * v x = 1) :
    ∃ B : Wire X Y,
      (∀ k, slice B ((affines (X × Y)).mkQ (H k ∘ Prod.snd)) = 0) ∧
      slice B (gate a₁ b₁) = 0 ∧ slice B (gate a₂ b₂) = 0 := by
  obtain ⟨B,houts, h₁,h₂⟩ := graph_eliminates_pair H a₁ b₁ a₂ b₂ x y u v hu hv hzero hiso hdet
  refine ⟨B, ?_, ?_, ?_⟩
  · intro k
    obtain ⟨w,hw⟩ := houts k
    exact zero_shadow B _ w hw
  · obtain ⟨w,hw⟩ := h₁
    exact zero_shadow B _ w hw
  · obtain ⟨w,hw⟩ := h₂
    exact zero_shadow B _ w hw

end AffineSlice
