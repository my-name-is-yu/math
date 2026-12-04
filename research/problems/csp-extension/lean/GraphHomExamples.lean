import GraphHom
import Mathlib.Data.Fin.VecNotation

namespace GraphHomCount.Examples

def triangle : Pattern 3 3 where
  edge := ![(0,1),(0,2),(1,2)]
  increasing := by decide
  uniqueEdge := by decide

/-- Directly evaluate the same Factors.value that the machine counts. -/
theorem triangle_check : WeightedCSP.Factors.value (tables triangle (matrix (⊤ : SimpleGraph (Fin 3))))=6 := by
  decide +kernel

theorem triangle_to_triangle : count triangle (⊤ : SimpleGraph (Fin 3))=6 := by
  have h := count_eq triangle (⊤ : SimpleGraph (Fin 3))
  exact_mod_cast h.symm.trans triangle_check

theorem triangle_to_edge : count triangle (⊤ : SimpleGraph (Fin 2))=0 := by
  have h := count_eq triangle (⊤ : SimpleGraph (Fin 2))
  have z : WeightedCSP.Factors.value (tables triangle (matrix (⊤ : SimpleGraph (Fin 2))))=0 := by decide +kernel
  exact_mod_cast h.symm.trans z
end GraphHomCount.Examples
