import Recurrences

open PolyNet
namespace PolyCircuit

set_option maxRecDepth 16384
set_option maxHeartbeats 0

/-- Replace the two output schedules by circuits computing the same coefficient masks. -/
private def replaceOutputs (d : Split n r) (normal : XorNet r (2*n-1))
    (extended : XorNet (r+r) (n+n)) (hn : normal.valid = true) (he : extended.valid = true)
    (rn : ∀ s, normal.mask s = d.normal.mask s)
    (re : ∀ s, extended.mask s = d.extended.mask s) : Split n r where
  left := d.left
  right := d.right
  normal := normal
  extended := extended
  leftValid := d.leftValid
  rightValid := d.rightValid
  normalValid := hn
  extendedValid := he
  coeff s i j := by
    simpa only [matrix, rn] using d.coeff s i j
  stitched s i := by
    simpa only [stitch, previous, w, matrix, rn, re] using d.stitched s i

namespace P6

def reducedSplit : Split 6 17 := replaceOutputs split
  (parseNet 17 11 (include_str "circuits/reduced6-R.xor"))
  (parseNet 34 12 (include_str "circuits/reduced6-E.xor"))
  (by decide) (by decide) (by decide) (by decide)

private theorem reduced_costs :
    reducedSplit.left.gates.length = 13 ∧ reducedSplit.right.gates.length = 13 ∧
    reducedSplit.normal.gates.length = 29 ∧ reducedSplit.extended.gates.length = 54 := by decide

theorem reduced_transfer {m : Nat} (hm : 0 < m) (child : MulCirc m) (hc : Multiplies child) :
    ∃ c : MulCirc (6*m), Multiplies c ∧ c.cost = 17*child.cost + 80*m - 25 := by
  refine ⟨transferred reducedSplit (by decide) hm child,
    transferred_multiplies reducedSplit (by decide) hm child hc, ?_⟩
  rw [transferred_cost, reduced_costs.1, reduced_costs.2.1, reduced_costs.2.2.1, reduced_costs.2.2.2]
  omega

theorem reduced_bound {m : Nat} (hm : 0 < m) : M (6*m) ≤ 17*M m + 80*m - 25 := by
  have h := recursion reducedSplit (by decide) hm M (M_optimal m) (M_optimal (6*m))
  rw [reduced_costs.1, reduced_costs.2.1, reduced_costs.2.2.1, reduced_costs.2.2.2] at h
  omega

end P6

namespace P7

def reducedSplit : Split 7 22 := replaceOutputs split
  (parseNet 22 13 (include_str "circuits/reduced7-R.xor"))
  (parseNet 44 14 (include_str "circuits/reduced7-E.xor"))
  (by decide) (by decide) (by decide) (by decide)

private theorem reduced_costs :
    reducedSplit.left.gates.length = 17 ∧ reducedSplit.right.gates.length = 17 ∧
    reducedSplit.normal.gates.length = 38 ∧ reducedSplit.extended.gates.length = 67 := by decide

theorem reduced_transfer {m : Nat} (hm : 0 < m) (child : MulCirc m) (hc : Multiplies child) :
    ∃ c : MulCirc (7*m), Multiplies c ∧ c.cost = 22*child.cost + 101*m - 29 := by
  refine ⟨transferred reducedSplit (by decide) hm child,
    transferred_multiplies reducedSplit (by decide) hm child hc, ?_⟩
  rw [transferred_cost, reduced_costs.1, reduced_costs.2.1, reduced_costs.2.2.1, reduced_costs.2.2.2]
  omega

theorem reduced_bound {m : Nat} (hm : 0 < m) : M (7*m) ≤ 22*M m + 101*m - 29 := by
  have h := recursion reducedSplit (by decide) hm M (M_optimal m) (M_optimal (7*m))
  rw [reduced_costs.1, reduced_costs.2.1, reduced_costs.2.2.1, reduced_costs.2.2.2] at h
  omega

end P7

namespace P8

def reducedSplit : Split 8 26 := replaceOutputs split
  (parseNet 26 15 (include_str "circuits/reduced8-R.xor"))
  (parseNet 52 16 (include_str "circuits/reduced8-E.xor"))
  (by decide) (by decide) (by decide) (by decide)

private theorem reduced_costs :
    reducedSplit.left.gates.length = 24 ∧ reducedSplit.right.gates.length = 24 ∧
    reducedSplit.normal.gates.length = 51 ∧ reducedSplit.extended.gates.length = 85 := by decide

theorem reduced_transfer {m : Nat} (hm : 0 < m) (child : MulCirc m) (hc : Multiplies child) :
    ∃ c : MulCirc (8*m), Multiplies c ∧ c.cost = 26*child.cost + 133*m - 34 := by
  refine ⟨transferred reducedSplit (by decide) hm child,
    transferred_multiplies reducedSplit (by decide) hm child hc, ?_⟩
  rw [transferred_cost, reduced_costs.1, reduced_costs.2.1, reduced_costs.2.2.1, reduced_costs.2.2.2]
  omega

theorem reduced_bound {m : Nat} (hm : 0 < m) : M (8*m) ≤ 26*M m + 133*m - 34 := by
  have h := recursion reducedSplit (by decide) hm M (M_optimal m) (M_optimal (8*m))
  rw [reduced_costs.1, reduced_costs.2.1, reduced_costs.2.2.1, reduced_costs.2.2.2] at h
  omega

end P8

end PolyCircuit

#print axioms PolyCircuit.P6.reduced_transfer
#print axioms PolyCircuit.P6.reduced_bound
#print axioms PolyCircuit.P7.reduced_transfer
#print axioms PolyCircuit.P7.reduced_bound
#print axioms PolyCircuit.P8.reduced_transfer
#print axioms PolyCircuit.P8.reduced_bound
