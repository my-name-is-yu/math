import Mul5RestrictionReduction
import UnrestrictedBooleanMul.N4.Main

namespace UnrestrictedBooleanMul.LocalMul5

theorem mul_five_ge_eleven {r : Nat} (h : HasCircuit (Mul 5) r) : 11 ≤ r :=
  mul_five_ge_eleven_of_mul_four_ge_nine N4.mul_four_lower h

theorem tight_minimum_range :
    ∃ r, ∃ C : Circuit 10 r, C.Computes (Mul 5) ∧
      (∀ i : Fin r, N4.NonredundantAt C i) ∧ (r = 11 ∨ r = 12 ∨ r = 13) ∧
      9 + quadraticExcess C.finalWire + highRank C.finalWire = r ∧ MC(Mul 5) = r :=
  tight_minimum_range_of_four N4.mul_four_lower

end UnrestrictedBooleanMul.LocalMul5

#print axioms UnrestrictedBooleanMul.N4.mul_four_lower
#print axioms UnrestrictedBooleanMul.N4.mc_mul_four
#print axioms UnrestrictedBooleanMul.LocalMul5.mul_five_ge_eleven
#print axioms UnrestrictedBooleanMul.LocalMul5.tight_minimum_range
