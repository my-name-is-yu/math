import BlockCircuit

open PolyNet
namespace PolyCircuit.Jet8

set_option maxRecDepth 32768
set_option maxHeartbeats 0

private def inputNet := parseNet 8 26 (include_str "circuits/jet8-T.xor")
private def normalNet := parseNet 26 15 (include_str "circuits/jet8-R.xor")
private def extendedNet := parseNet 52 16 (include_str "circuits/jet8-E.xor")

def split : Split 8 26 where
  left := inputNet
  right := inputNet
  normal := normalNet
  extended := extendedNet
  leftValid := by decide
  rightValid := by decide
  normalValid := by decide
  extendedValid := by decide
  coeff := by decide
  stitched := by decide

private theorem costs :
    split.left.gates.length = 24 ∧ split.right.gates.length = 24 ∧
    split.normal.gates.length = 49 ∧ split.extended.gates.length = 85 := by decide

theorem transfer {m : Nat} (hm : 0 < m) (child : MulCirc m) (hc : Multiplies child) :
    ∃ c : MulCirc (8*m), Multiplies c ∧ c.cost = 26*child.cost + 133*m - 36 := by
  refine ⟨transferred split (by decide) hm child, transferred_multiplies split (by decide) hm child hc, ?_⟩
  rw [transferred_cost, costs.1, costs.2.1, costs.2.2.1, costs.2.2.2]
  omega

theorem bound {m : Nat} (hm : 0 < m) : M (8*m) ≤ 26*M m + 133*m - 36 := by
  have h := recursion split (by decide) hm M (M_optimal m) (M_optimal (8*m))
  rw [costs.1, costs.2.1, costs.2.2.1, costs.2.2.2] at h
  omega

#print axioms transfer
#print axioms bound
end PolyCircuit.Jet8
