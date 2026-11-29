import SemanticFive
import FiveQuantitative

namespace FiveBlock
open SevenInputLifts.Semantic SemanticChart

/-- A physical circuit for the specified 5k Boolean outputs, even when wires
are reused, needs 7k ANDs if every gate has degree at most two. The chart
orders each new block as its six input bits a through f. -/
theorem semantic_power_lower {k : ℕ} {gs : List (Fn (size k))}
    (built : Circuit false gs) (degrees : ∀ g ∈ gs, Quadratic g)
    (computes : ∀ i j, ∃ f, Available gs f ∧
      ∀ x, value (powerChart k) f x = H j (block k i x)) :
    k * 7 ≤ gs.length :=
  flat_power_lower (represents_of_semantic k built degrees computes)

#print axioms semantic_power_lower
end FiveBlock
