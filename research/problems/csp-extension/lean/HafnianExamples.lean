import HafnianExpansion

namespace HafnianMod
open Finset
variable {R : Type*} [CommRing R]
private theorem match2 : matchings (univ : Finset (Fin 2)) = {{(0,1)}} := by decide
private theorem match4 : matchings (univ : Finset (Fin 4)) =
    {{(0,1),(2,3)}, {(0,2),(1,3)}, {(0,3),(1,2)}} := by decide
theorem haf_two (A : Matrix (Fin 2) (Fin 2) R) : haf A = A 0 1 := by
  simp [haf,hafOn,match2,mass]
theorem haf_four (A : Matrix (Fin 4) (Fin 4) R) :
    haf A = A 0 1 * A 2 3 + A 0 2 * A 1 3 + A 0 3 * A 1 2 := by
  unfold haf hafOn
  rw [match4]
  simp (disch := decide) only [mass,Finset.sum_insert,Finset.sum_singleton,
    Finset.prod_insert,Finset.prod_singleton]
  ring
theorem pf_four (A : Matrix (Fin 4) (Fin 4) R) :
    pfOn A univ = A 0 1 * A 2 3 - A 0 2 * A 1 3 + A 0 3 * A 1 2 := by
  have c₁ : (crossings ({(0,1),(2,3)} : Finset (Edge 4))).card=0 := by decide
  have c₂ : (crossings ({(0,2),(1,3)} : Finset (Edge 4))).card=1 := by decide
  have c₃ : (crossings ({(0,3),(1,2)} : Finset (Edge 4))).card=0 := by decide
  unfold pfOn signedLayer
  rw [match4]
  simp (disch := decide) only [empty_subset,if_true,Finset.sum_insert,Finset.sum_singleton,
    sign,c₁,c₂,c₃,mass,Finset.prod_insert,Finset.prod_singleton]
  ring
theorem naive_permanent_fails :
    let A : Matrix (Fin 2) (Fin 2) ℤ := fun i j => if i=j then 0 else 2
    haf A % 4 ≠ A.permanent % 4 := by
  intro A
  rw [haf_two A]
  decide
/-- The sign of the fixed-point-free involution differs from the crossing sign. -/
theorem crossing_involution_four :
    let σ : Equiv.Perm (Fin 4) := Equiv.swap 0 2 * Equiv.swap 1 3
    (∀ i,σ (σ i)=i ∧ σ i≠i) ∧ (σ.sign : ℤ)=1 ∧
      (sign ({(0,2),(1,3)} : Finset (Edge 4)) : ℤ) = -1 := by
  intro σ
  refine ⟨by decide,?_,by decide⟩
  simp [σ,Equiv.Perm.sign_swap (show (0:Fin 4)≠2 by decide),
    Equiv.Perm.sign_swap (show (1:Fin 4)≠3 by decide)]
end HafnianMod
