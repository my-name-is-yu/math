import UnrestrictedBooleanMul.N4.BooleanIdentities

namespace UnrestrictedBooleanMul

/-- The three displayed products expose the second convolution coefficient
when the rational product `a₀b₀` is already available. -/
theorem two_high_escape_sum {n : Nat} (a₀ a₁ a₂ b₀ b₁ b₂ : ANF n) :
    a₁ * (a₀ * b₀ + b₁ + b₂) +
    a₂ * (a₀ * b₀ + b₀ + b₂) +
    (a₀ + a₁ + a₂) * (a₀ * b₀ + b₂) =
      a₀ * b₀ + (a₀ * b₂ + a₁ * b₁ + a₂ * b₀) := by
  calc
    _ = a₀ * (a₀ * b₀) + (a₀ * b₂ + a₁ * b₁ + a₂ * b₀) := by
      ring_nf
      simp
    _ = _ := by rw [← mul_assoc a₀ a₀ b₀, N4.anf_mul_self]

end UnrestrictedBooleanMul

#print axioms UnrestrictedBooleanMul.two_high_escape_sum
