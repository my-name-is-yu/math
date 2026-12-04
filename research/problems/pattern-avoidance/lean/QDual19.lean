import QTaylor19

namespace PermanentMod
open Finset Polynomial
variable {N : ℕ} {R : Type*} [CommRing R]

/-- An inversion (i,j) of σ corresponds to (σ j,σ i) for its inverse. -/
theorem inversionSet_card_inv (σ : Equiv.Perm (Fin N)) :
    (inversionSet σ⁻¹).card = (inversionSet σ).card := by
  symm
  apply Finset.card_bij' (fun p _ => (σ p.2, σ p.1))
    (fun p _ => (σ⁻¹ p.2, σ⁻¹ p.1))
  · rintro ⟨i,j⟩ h
    simpa [inversionSet, and_comm] using h
  · rintro ⟨i,j⟩ h
    simpa [inversionSet, and_comm] using h
  · rintro ⟨i,j⟩ _
    simp
  · rintro ⟨i,j⟩ _
    simp

/-- Transposition preserves the entire inversion enumerator. -/
theorem inversionPolynomial_transpose (B : Matrix (Fin N) (Fin N) R) :
    inversionPolynomial B.transpose = inversionPolynomial B := by
  unfold inversionPolynomial
  refine Fintype.sum_bijective _ inv_involutive.bijective _ _ ?_
  intro σ
  rw [inversionSet_card_inv]
  congr 1
  apply Fintype.prod_equiv σ
  simp

/-- Every signed layer is invariant under matrix transposition. -/
theorem signedLayer_transpose (B : Matrix (Fin N) (Fin N) R) (t : ℕ) :
    signedLayer B.transpose t = signedLayer B t := by
  have h := inversionPolynomial_shift_coeff B.transpose t
  rw [inversionPolynomial_transpose, inversionPolynomial_shift_coeff] at h
  have hh := congrArg (fun z : R => (-1)^t * z) h
  simpa [← mul_assoc, ← mul_pow] using hh.symm

end PermanentMod

#print axioms PermanentMod.inversionSet_card_inv
#print axioms PermanentMod.inversionPolynomial_transpose
#print axioms PermanentMod.signedLayer_transpose
