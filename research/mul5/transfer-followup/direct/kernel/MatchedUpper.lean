import SemanticFive
import G5Blocks
open BooleanShadows

namespace SemanticChart
private theorem upper_block_values (x : FiveBlock.B) (j : Fin 5) :
    val (G5Blocks.target (fun t => bit (x t)) j) = FiveBlock.H j x := by
  have table : ∀ (a b c d e f : F) (i : Fin 5),
      let y : FiveBlock.B := ![a,b,c,d,e,f]
      val (G5Blocks.target (fun t => bit (y t)) i) = FiveBlock.H i y := by decide
  have hx : (![x 0,x 1,x 2,x 3,x 4,x 5] : FiveBlock.B) = x := by
    funext t; fin_cases t <;> rfl
  simpa only [hx] using table (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) j

/-- Actual chronological circuit evaluating the very same five functions used
in the semantic lower bound, on the same block assignments. -/
theorem unrestricted_witness (k : ℕ) :
    ∃ p : PrivatePair.Prog (Fin k × Fin 5) (Fin k × Fin 6),
      p.size = 6*k ∧ ∀ x i j, val (p.eval (fun ij => bit (block k ij.1 x ij.2)) (i,j))
        = FiveBlock.H j (block k i x) := by
  refine ⟨G5Blocks.copies G5Blocks.block k, (G5Blocks.unrestricted_blocks k).1, ?_⟩
  intro x i j
  rw [(G5Blocks.unrestricted_blocks k).2]
  exact upper_block_values _ _
end SemanticChart
