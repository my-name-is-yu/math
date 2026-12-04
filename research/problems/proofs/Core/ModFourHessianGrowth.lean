import Core.ModFourGrowth

namespace ModFourGrowth
open Matrix Finset
noncomputable section
variable {R : Type*} [CommRing R]

/-- The quadratic jet at diag(I,0), valid also in residue characteristic two.
Its homogeneous quadratic part is a sum of r+1 products of linear forms. -/
theorem regular_jet {r : ℕ} (D : Matrix (Fin r) (Fin r) R)
    (u : Matrix (Fin 1) (Fin r) R) (v : Matrix (Fin r) (Fin 1) R)
    (a s : R) (nil : s^3=0) :
    (fromBlocks (1+s • D) (s • v) (s • u) (!![s*a])).det =
      s*a+s^2*(a*D.trace-(u*v) 0 0) := by
  let J := s • D
  let K := 1-J+J^2
  have cube : J^3=0 := by simp [J,smul_pow,nil]
  have l : K*(1+J)=1 := by
    dsimp [K]
    calc _=1+J^3 := by noncomm_ring
         _=1 := by simp [cube]
  have rgt : (1+J)*K=1 := by
    dsimp [K]
    calc _=1+J^3 := by noncomm_ring
         _=1 := by simp [cube]
  let _ : Invertible (1+J) := ⟨K,l,rgt⟩
  change (fromBlocks (1+J) (s • v) (s • u) (!![s*a])).det=_
  rw [det_fromBlocks₁₁,det_fin_one]
  obtain ⟨z,hz⟩ := det_linear_remainder (1 : Matrix (Fin r) (Fin r) R) D s
  simp only [det_one,adjugate_one,one_mul] at hz
  rw [show (1+J).det=1+s*D.trace+s^2*z from hz]
  change _ * (s*a-((s • u)*K*(s • v)) 0 0)=_
  have sandwich : ((s • u)*K*(s • v)) 0 0=s^2*(u*v) 0 0 := by
    simp [K,J,Matrix.mul_add,Matrix.mul_sub,Matrix.add_mul,Matrix.sub_mul,
      smul_pow,Matrix.smul_apply,smul_eq_mul]
    linear_combination (-(u*D*v) 0 0+s*(u*D^2*v : Matrix (Fin 1) (Fin 1) R) 0 0)*nil
  rw [sandwich]
  linear_combination (a*z-D.trace*(u*v) 0 0-s*z*(u*v) 0 0)*nil

#print axioms det_linear_remainder
#print axioms regular_jet
end
end ModFourGrowth

namespace ModFourGrowth
open Matrix
noncomputable section
/-- A sum of m products of linear forms cannot give these two simultaneous
Hessian blocks unless their combined size is at most 2m. All block hypotheses
are congruences over the formal coefficient ring, not rank over a field of
characteristic zero. -/
theorem joint_polar_width {S F : Type*} [CommRing S] [IsDomain S] [Field F]
    (red : S →+* F) (red2 : red 2=0) (nz : (2:S)≠0) {a b m : ℕ}
    (A : Matrix (Fin a) (Fin a) S) (B : Matrix (Fin a) (Fin b) S)
    (C : Matrix (Fin b) (Fin a) S) (D : Matrix (Fin b) (Fin b) S)
    (goodA : (A.map red).det≠0) (goodD : (D.map red).det≠0)
    (P Q : Matrix (Fin m) (Fin a ⊕ Fin b) (S ⧸ Ideal.span {(4:S)}))
    (match_jet : Pᵀ*Q+Qᵀ*P =
      (fromBlocks A ((2:S) • B) ((2:S) • C) ((2:S) • D)).map
        (Ideal.Quotient.mk (Ideal.span {(4:S)}))) : a+b ≤ 2*m := by
  let flag : (Fin a ⊕ Fin b) → Bool := Sum.elim (fun _ => false) (fun _ => true)
  let base := fromBlocks A ((2:S) • B) C D
  have redbase : base.map red=fromBlocks (A.map red) 0 (C.map red) (D.map red) := by
    ext (i|i) (j|j) : 2 <;> simp [base,red2]
  have inv : (base.map red).det≠0 := by
    rw [redbase,det_fromBlocks_zero₁₂]
    exact mul_ne_zero goodA goodD
  have norm : diagonal (fun i => if flag i then (2:S) else 1)*base =
      fromBlocks A ((2:S) • B) ((2:S) • C) ((2:S) • D) := by
    ext (i|i) (j|j) : 2 <;> simp [diagonal_mul,flag,base]
  have f := quotient_pivot_width red red2 nz flag base inv
    (fromCols Pᵀ Qᵀ) (fromRows Q P) (by rw [fromCols_mul_fromRows,norm,match_jet])
  simpa [two_mul] using f

#print axioms joint_polar_width
end
end ModFourGrowth
