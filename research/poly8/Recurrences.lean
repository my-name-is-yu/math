import BlockCircuit

open PolyMul PolyNet
namespace PolyCircuit

set_option maxRecDepth 16384
set_option maxHeartbeats 0

private def table (rows : List Nat) (o i : Nat) : Bool :=
  (rows.getD o 0).testBit i

private def tableStitch (rows : List Nat) (r o i : Nat) : Bool :=
  if i < r then table rows o i
  else if o = 0 then false else table rows (o-1) (i-r)

namespace P6

private def netT := parseNet 6 17 (include_str "circuits/nist6-T.xor")
private def rowsT : List Nat := [1, 2, 3, 6, 7, 8, 21, 22, 27, 32, 38, 42, 45, 50, 54, 58, 63]
private theorem validT : netT.valid = true := by decide
private theorem masksT (o : Fin 17) (i : Fin 6) :
    matrix netT o i = table rowsT o.val i.val := by
  have check : ∀ o : Fin 17, netT.mask o = rowsT.getD o.val 0 := by decide
  simp only [matrix, table, check]

private def netR := parseNet 17 11 (include_str "circuits/nist6-R.xor")
private def rowsR : List Nat := [1, 7, 28, 78763, 130573, 54126, 26146, 44042, 103026, 17544, 512]
private theorem validR : netR.valid = true := by decide
private theorem masksR (o : Fin 11) (i : Fin 17) :
    matrix netR o i = table rowsR o.val i.val := by
  have check : ∀ o : Fin 11, netR.mask o = rowsR.getD o.val 0 := by decide
  simp only [matrix, table, check]

private def netE := parseNet 34 12 (include_str "circuits/nist6-E.xor")
private def rowsE : List Nat := [1, 131079, 917532, 3748779, 10323754509, 17114518382, 7094429218, 3427052554, 5772776050, 13503841416, 2299527680, 67108864]
private theorem validE : netE.valid = true := by decide
private theorem masksE (o : Fin 12) (i : Fin 34) :
    matrix netE o i = table rowsE o.val i.val := by
  have check : ∀ o : Fin 12, netE.mask o = rowsE.getD o.val 0 := by decide
  simp only [matrix, table, check]

private theorem checkCoefficients :
    ∀ (s : Fin 11) (i j : Fin 6),
      xorSum (List.finRange 17) (fun t => table rowsR s.val t.val &&
        table rowsT t.val i.val && table rowsT t.val j.val) = decide (i.val+j.val=s.val) := by decide

private theorem checkStitch :
    ∀ (s : Fin 12) (i : Fin 34),
      table rowsE s.val i.val = tableStitch rowsR 17 s.val i.val := by decide

private theorem normalRows : rowsR.length = 11 := by decide

private theorem row_past_end (s i : Nat) (h : 11 ≤ s) : table rowsR s i = false := by
  have bound : rowsR.length ≤ s := by rwa [normalRows]
  have empty : rowsR[s]? = none := List.getElem?_eq_none bound
  simp only [table, List.getD_eq_getElem?_getD, empty, Option.getD, Nat.zero_testBit]

def split : Split 6 17 where
  left := netT
  right := netT
  normal := netR
  extended := netE
  leftValid := validT
  rightValid := validT
  normalValid := validR
  extendedValid := validE
  coeff s i j := by simpa only [masksT, masksR] using checkCoefficients s i j
  stitched s i := by
    have lookup (s : Nat) (t : Fin 17) : w (n := 6) netR s t = table rowsR s t.val := by
      unfold w
      split
      · exact masksR _ _
      · symm
        exact row_past_end s t.val (by omega)
    rw [masksE, checkStitch]
    by_cases h : i.val < 17
    · simp only [stitch, previous, tableStitch, lookup, dif_pos h, if_pos h]
    · simp only [stitch, previous, tableStitch, lookup, dif_neg h, if_neg h]

theorem split_costs :
    split.left.gates.length = 13 ∧ split.right.gates.length = 13 ∧
    split.normal.gates.length = 30 ∧ split.extended.gates.length = 56 := by decide

theorem transfer {m : Nat} (hm : 0 < m) (child : MulCirc m) (hc : Multiplies child) :
    ∃ c : MulCirc (6*m), Multiplies c ∧ c.cost = 17*child.cost + 82*m - 26 := by
  refine ⟨transferred split (by decide) hm child, transferred_multiplies split (by decide) hm child hc, ?_⟩
  rw [transferred_cost, split_costs.1, split_costs.2.1, split_costs.2.2.1, split_costs.2.2.2]
  omega

theorem recurrence {m : Nat} (hm : 0 < m) (M : Nat → Nat)
    (minChild : Optimal m (M m)) (minFull : Optimal (6*m) (M (6*m))) :
    M (6*m) ≤ 17*M m + 82*m - 26 := by
  have bound := recursion split (by decide) hm M minChild minFull
  rw [split_costs.1, split_costs.2.1, split_costs.2.2.1, split_costs.2.2.2] at bound
  omega

theorem bound {m : Nat} (hm : 0 < m) : M (6*m) ≤ 17*M m + 82*m - 26 :=
  recurrence hm M (M_optimal m) (M_optimal (6*m))

end P6

namespace P7

private def netT := parseNet 7 22 (include_str "circuits/nist7-T.xor")
private def rowsT : List Nat := [1, 2, 3, 4, 5, 13, 14, 20, 21, 32, 34, 40, 42, 54, 64, 69, 85, 91, 95, 96, 109, 127]
private theorem validT : netT.valid = true := by decide
private theorem masksT (o : Fin 22) (i : Fin 7) :
    matrix netT o i = table rowsT o.val i.val := by
  have check : ∀ o : Fin 22, netT.mask o = rowsT.getD o.val 0 := by decide
  simp only [matrix, table, check]

private def netR := parseNet 22 13 (include_str "circuits/nist7-R.xor")
private def rowsR : List Nat := [1, 7, 27, 7802, 8080, 2913992, 448585, 3259527, 398547, 3442226, 99088, 541184, 16384]
private theorem validR : netR.valid = true := by decide
private theorem masksR (o : Fin 13) (i : Fin 22) :
    matrix netR o i = table rowsR o.val i.val := by
  have check : ∀ o : Fin 13, netR.mask o = rowsR.getD o.val 0 := by decide
  simp only [matrix, table, check]

private def netE := parseNet 44 14 (include_str "circuits/nist7-E.xor")
private def rowsE : List Nat := [1, 4194311, 29360155, 113254010, 32723967888, 33892890312, 12222168750153, 1881505119367, 13671447532755, 1671630718514, 14437742379792, 415605735936, 2269890232320, 68719476736]
private theorem validE : netE.valid = true := by decide
private theorem masksE (o : Fin 14) (i : Fin 44) :
    matrix netE o i = table rowsE o.val i.val := by
  have check : ∀ o : Fin 14, netE.mask o = rowsE.getD o.val 0 := by decide
  simp only [matrix, table, check]

private theorem checkCoefficients :
    ∀ (s : Fin 13) (i j : Fin 7),
      xorSum (List.finRange 22) (fun t => table rowsR s.val t.val &&
        table rowsT t.val i.val && table rowsT t.val j.val) = decide (i.val+j.val=s.val) := by decide

private theorem checkStitch :
    ∀ (s : Fin 14) (i : Fin 44),
      table rowsE s.val i.val = tableStitch rowsR 22 s.val i.val := by decide

private theorem normalRows : rowsR.length = 13 := by decide

private theorem row_past_end (s i : Nat) (h : 13 ≤ s) : table rowsR s i = false := by
  have bound : rowsR.length ≤ s := by rwa [normalRows]
  have empty : rowsR[s]? = none := List.getElem?_eq_none bound
  simp only [table, List.getD_eq_getElem?_getD, empty, Option.getD, Nat.zero_testBit]

def split : Split 7 22 where
  left := netT
  right := netT
  normal := netR
  extended := netE
  leftValid := validT
  rightValid := validT
  normalValid := validR
  extendedValid := validE
  coeff s i j := by simpa only [masksT, masksR] using checkCoefficients s i j
  stitched s i := by
    have lookup (s : Nat) (t : Fin 22) : w (n := 7) netR s t = table rowsR s t.val := by
      unfold w
      split
      · exact masksR _ _
      · symm
        exact row_past_end s t.val (by omega)
    rw [masksE, checkStitch]
    by_cases h : i.val < 22
    · simp only [stitch, previous, tableStitch, lookup, dif_pos h, if_pos h]
    · simp only [stitch, previous, tableStitch, lookup, dif_neg h, if_neg h]

theorem split_costs :
    split.left.gates.length = 17 ∧ split.right.gates.length = 17 ∧
    split.normal.gates.length = 39 ∧ split.extended.gates.length = 69 := by decide

theorem transfer {m : Nat} (hm : 0 < m) (child : MulCirc m) (hc : Multiplies child) :
    ∃ c : MulCirc (7*m), Multiplies c ∧ c.cost = 22*child.cost + 103*m - 30 := by
  refine ⟨transferred split (by decide) hm child, transferred_multiplies split (by decide) hm child hc, ?_⟩
  rw [transferred_cost, split_costs.1, split_costs.2.1, split_costs.2.2.1, split_costs.2.2.2]
  omega

theorem recurrence {m : Nat} (hm : 0 < m) (M : Nat → Nat)
    (minChild : Optimal m (M m)) (minFull : Optimal (7*m) (M (7*m))) :
    M (7*m) ≤ 22*M m + 103*m - 30 := by
  have bound := recursion split (by decide) hm M minChild minFull
  rw [split_costs.1, split_costs.2.1, split_costs.2.2.1, split_costs.2.2.2] at bound
  omega

theorem bound {m : Nat} (hm : 0 < m) : M (7*m) ≤ 22*M m + 103*m - 30 :=
  recurrence hm M (M_optimal m) (M_optimal (7*m))

end P7

namespace P8

private def netT := parseNet 8 26 (include_str "circuits/nist8-T.xor")
private def rowsT : List Nat := [1, 2, 3, 4, 5, 58, 64, 78, 92, 101, 109, 114, 116, 128, 133, 151, 157, 167, 182, 185, 192, 203, 211, 219, 229, 255]
private theorem validT : netT.valid = true := by decide
private theorem masksT (o : Fin 26) (i : Fin 8) :
    matrix netT o i = table rowsT o.val i.val := by
  have check : ∀ o : Fin 26, netT.mask o = rowsT.getD o.val 0 := by decide
  simp only [matrix, table, check]

private def netR := parseNet 26 15 (include_str "circuits/nist8-R.xor")
private def rowsR : List Nat := [1, 7, 27, 48780906, 16176012, 34831152, 56277184, 57352193, 38310183, 35817659, 25810890, 48220684, 17850896, 1056832, 8192]
private theorem validR : netR.valid = true := by decide
private theorem masksR (o : Fin 15) (i : Fin 26) :
    matrix netR o i = table rowsR o.val i.val := by
  have check : ∀ o : Fin 15, netR.mask o = rowsR.getD o.val 0 := by decide
  simp only [matrix, table, check]

private def netE := parseNet 52 16 (include_str "circuits/nist8-E.xor")
private def rowsE : List Nat := [1, 67108871, 469762075, 1860720234, 3273631202726796, 1085553824201520, 2337479098808512, 3776697944711169, 3848840558448935, 2570952896579771, 2403682432440266, 1732139554949644, 3236035342393872, 1197953352998976, 70922794967040, 549755813888]
private theorem validE : netE.valid = true := by decide
private theorem masksE (o : Fin 16) (i : Fin 52) :
    matrix netE o i = table rowsE o.val i.val := by
  have check : ∀ o : Fin 16, netE.mask o = rowsE.getD o.val 0 := by decide
  simp only [matrix, table, check]

private theorem checkCoefficients :
    ∀ (s : Fin 15) (i j : Fin 8),
      xorSum (List.finRange 26) (fun t => table rowsR s.val t.val &&
        table rowsT t.val i.val && table rowsT t.val j.val) = decide (i.val+j.val=s.val) := by decide

private theorem checkStitch :
    ∀ (s : Fin 16) (i : Fin 52),
      table rowsE s.val i.val = tableStitch rowsR 26 s.val i.val := by decide

private theorem normalRows : rowsR.length = 15 := by decide

private theorem row_past_end (s i : Nat) (h : 15 ≤ s) : table rowsR s i = false := by
  have bound : rowsR.length ≤ s := by rwa [normalRows]
  have empty : rowsR[s]? = none := List.getElem?_eq_none bound
  simp only [table, List.getD_eq_getElem?_getD, empty, Option.getD, Nat.zero_testBit]

def split : Split 8 26 where
  left := netT
  right := netT
  normal := netR
  extended := netE
  leftValid := validT
  rightValid := validT
  normalValid := validR
  extendedValid := validE
  coeff s i j := by simpa only [masksT, masksR] using checkCoefficients s i j
  stitched s i := by
    have lookup (s : Nat) (t : Fin 26) : w (n := 8) netR s t = table rowsR s t.val := by
      unfold w
      split
      · exact masksR _ _
      · symm
        exact row_past_end s t.val (by omega)
    rw [masksE, checkStitch]
    by_cases h : i.val < 26
    · simp only [stitch, previous, tableStitch, lookup, dif_pos h, if_pos h]
    · simp only [stitch, previous, tableStitch, lookup, dif_neg h, if_neg h]

theorem split_costs :
    split.left.gates.length = 24 ∧ split.right.gates.length = 24 ∧
    split.normal.gates.length = 52 ∧ split.extended.gates.length = 89 := by decide

theorem transfer {m : Nat} (hm : 0 < m) (child : MulCirc m) (hc : Multiplies child) :
    ∃ c : MulCirc (8*m), Multiplies c ∧ c.cost = 26*child.cost + 137*m - 37 := by
  refine ⟨transferred split (by decide) hm child, transferred_multiplies split (by decide) hm child hc, ?_⟩
  rw [transferred_cost, split_costs.1, split_costs.2.1, split_costs.2.2.1, split_costs.2.2.2]
  omega

theorem recurrence {m : Nat} (hm : 0 < m) (M : Nat → Nat)
    (minChild : Optimal m (M m)) (minFull : Optimal (8*m) (M (8*m))) :
    M (8*m) ≤ 26*M m + 137*m - 37 := by
  have bound := recursion split (by decide) hm M minChild minFull
  rw [split_costs.1, split_costs.2.1, split_costs.2.2.1, split_costs.2.2.2] at bound
  omega

theorem bound {m : Nat} (hm : 0 < m) : M (8*m) ≤ 26*M m + 137*m - 37 :=
  recurrence hm M (M_optimal m) (M_optimal (8*m))

end P8

end PolyCircuit

#print axioms PolyCircuit.P6.split
#print axioms PolyCircuit.P6.split_costs
#print axioms PolyCircuit.P6.transfer
#print axioms PolyCircuit.P6.recurrence
#print axioms PolyCircuit.P7.split
#print axioms PolyCircuit.P7.split_costs
#print axioms PolyCircuit.P7.transfer
#print axioms PolyCircuit.P7.recurrence
#print axioms PolyCircuit.P8.split
#print axioms PolyCircuit.P8.split_costs
#print axioms PolyCircuit.P8.transfer
#print axioms PolyCircuit.P8.recurrence
#print axioms PolyCircuit.P6.bound
#print axioms PolyCircuit.P7.bound
#print axioms PolyCircuit.P8.bound
