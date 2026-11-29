import MatchedUpper
import SemanticBound
import FivePowerUpper

namespace FiveBlock
open SevenInputLifts.Semantic SemanticChart

/-- On exactly the same functions, an actual unrestricted chronological
program uses 6k gates, any semantic quadratic circuit costs at least k more,
and 7k affine products suffice. The competing quadratic circuit may mix variables from every block. -/
theorem quantitative_gap (k : ℕ) :
    Achieves (power k).Inputs (power k).target (k*7) ∧
    ∃ p : PrivatePair.Prog (Fin k × Fin 5) (Fin k × Fin 6),
      p.size = 6*k ∧
      (∀ x i j, val (p.eval (fun ij => bit (block k ij.1 x ij.2)) (i,j))
          = H j (block k i x)) ∧
      (∀ gs : List (Fn (size k)), Circuit false gs →
        (∀ g ∈ gs, Quadratic g) →
        (∀ i j, ∃ f, Available gs f ∧ ∀ x, value (powerChart k) f x = H j (block k i x)) →
        p.size + k ≤ gs.length) := by
  obtain ⟨p,hp,outputs⟩ := unrestricted_witness k
  refine ⟨power_achieves_seven k,p,hp,outputs,?_⟩
  intro gs hg hdeg hout
  have h := semantic_power_lower hg hdeg hout
  omega

#print axioms quantitative_gap
end FiveBlock
