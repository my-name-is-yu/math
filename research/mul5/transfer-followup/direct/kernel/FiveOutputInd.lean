import FiveBlockModel
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.Tactic.FinCases

namespace FiveBlock
open BooleanShadows

private def e (i : Fin 6) : B := Pi.single i 1

private def polarEval (x y : B) : (B → F) →ₗ[F] F where
  toFun f := f (x+y) + f x + f y + f 0
  map_add' f g := by simp; ring
  map_smul' c g := by simp; ring

private theorem polar_zero (x y : B) : affines B ≤ LinearMap.ker (polarEval x y) := by
  rintro f ⟨l,c,h⟩
  change f (x+y)+f x+f y+f 0 = 0
  have twice : ∀ v : F, v + v = 0 := by decide
  calc
    _ = (l x+l x)+(l y+l y)+(c+c)+(c+c) := by simp [h]; ring
    _ = 0 := by simp [twice]

private def coeff (i j : Fin 6) : Shadow B →ₗ[F] F :=
  (affines B).liftQ (polarEval (e i) (e j)) (polar_zero _ _)

private def dual (k : Fin 5) : Shadow B →ₗ[F] F :=
  match k.val with
  | 0 => coeff 0 1 + coeff 0 2 + coeff 2 4
  | 1 => coeff 2 3 + coeff 0 2 + coeff 2 4
  | 2 => coeff 0 2 + coeff 3 4
  | 3 => coeff 3 4
  | _ => coeff 2 4

private theorem entries (i j : Fin 5) : dual j (output i) = (Pi.single i (1 : F) : Fin 5 → F) j := by
  fin_cases i <;> fin_cases j <;> rfl

/-- A dual family made from two-coordinate polar evaluations separates the
five outputs modulo affine functions. -/
theorem output_independent : LinearIndependent F output := by
  let g : Shadow B →ₗ[F] (Fin 5 → F) := LinearMap.pi dual
  apply LinearIndependent.of_comp g
  have heq : g ∘ output = (Pi.basisFun F (Fin 5)) := by
    funext i j
    simpa [g,Pi.basisFun_apply] using entries i j
  rw [heq]
  exact (Pi.basisFun F (Fin 5)).linearIndependent

end FiveBlock
