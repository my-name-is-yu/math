import Matched

open scoped BigOperators
open Matrix MvPolynomial

namespace B5.Ternary

/-- Labels 0, 1, 2 encode the bit pairs 10, 01, 11 respectively. -/
def labelBits (k : Fin 3) (i : Fin 2) : Bool :=
  if i = 0 then decide (k ≠ 1) else decide (k ≠ 0)

theorem labelBits_ne_zero (k : Fin 3) : labelBits k ≠ fun _ => false := by
  intro h
  fin_cases k
  · exact (by decide : (true : Bool) ≠ false) (congrFun h (0 : Fin 2))
  · exact (by decide : (true : Bool) ≠ false) (congrFun h (1 : Fin 2))
  · exact (by decide : (true : Bool) ≠ false) (congrFun h (0 : Fin 2))

/-- Each pair can be generated as a ternary digit without a Boolean filter. -/
def labels : Fin 3 ≃ {v : Pruning.Cube 2 // v ≠ fun _ => false} where
  toFun k := ⟨labelBits k, labelBits_ne_zero k⟩
  invFun v := if v.val 0 then (if v.val 1 then 2 else 0) else 1
  left_inv k := by fin_cases k <;> rfl
  right_inv v := by
    apply Subtype.ext
    change labelBits (if v.val 0 then (if v.val 1 then 2 else 0) else 1) = v.val
    have hz : v.val 0 = false → v.val 1 = false → False := by
      intro h0 h1
      apply v.property
      funext i
      fin_cases i
      · exact h0
      · exact h1
    funext i
    cases h0 : v.val 0 <;> cases h1 : v.val 1
    · exact (hz h0 h1).elim
    all_goals
      fin_cases i <;> simp [labelBits, h0, h1]

abbrev Domain (m d : ℕ) := (Fin m → Fin 3) × (Fin d → Bool)


theorem domain_card (m d : ℕ) : Fintype.card (Domain m d) = 3 ^ m * 2 ^ d := by
  simp [Domain]

/-- Convert a ternary/free-bit point into the layout of the matched theorem. -/
def blocks {m d : ℕ} (z : Domain m d) : Pruning.Blocks (fun _ : Fin m => 2) d :=
  (z.2, fun i => labelBits (z.1 i))

def allowedEquiv (m d : ℕ) :
    Domain m d ≃ {x : Pruning.Blocks (fun _ : Fin m => 2) d // Pruning.Allowed _ x} where
  toFun z := ⟨blocks z, fun i => labelBits_ne_zero (z.1 i)⟩
  invFun x := (fun i => labels.symm ⟨x.val.2 i, x.property i⟩, x.val.1)
  left_inv z := by
    apply Prod.ext
    · funext i
      exact labels.symm_apply_apply (z.1 i)
    · rfl
  right_inv x := by
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · funext i
      exact congrArg Subtype.val (labels.apply_symm_apply ⟨x.val.2 i, x.property i⟩)

variable {R : Type*} [Field R]
variable {n m d : ℕ}

/-- Evaluate the fixed lifted cofactor using only matrix/vector operations.
This expression also has a value when the crossing minor is singular. -/
noncomputable def numericTerm
    (A : Matrix (Fin (n+1)) (Fin (n+1)) R) (r : Fin (n+1))
    (p : Packed (Fin m) (Fin d) ≃ Fin (n+1)) (z : Domain m d) : R :=
  let x := Evaluation.point (Matched.inverseOnOriginal A p) ((Matched.pairedLayout p).symm (blocks z))
  (A.mulVec x) r *
    ((Matrix.diagonal (A.mulVec x) - A * Matrix.diagonal x).submatrix
      r.succAbove r.succAbove).det

/-- A single trial, using a direct ternary domain instead of filtering the full cube. -/
noncomputable def sample
    (A : Matrix (Fin (n+1)) (Fin (n+1)) R) (r : Fin (n+1))
    (p : Packed (Fin m) (Fin d) ≃ Fin (n+1)) : R :=
  (∑ z : Domain m d, numericTerm A r p z) * (dual (A.submatrix p p)).det

theorem numericTerm_eq
    (A : Matrix (Fin (n+1)) (Fin (n+1)) R) (r : Fin (n+1))
    (p : Packed (Fin m) (Fin d) ≃ Fin (n+1)) (z : Domain m d) :
    numericTerm A r p z =
      eval (Evaluation.point (Matched.inverseOnOriginal A p)
        ((Matched.pairedLayout p).symm (allowedEquiv m d z).val))
        (Laplacian.cofactorPolynomial A r) :=
  (Evaluation.eval_cofactor A r _).symm

/-- The numeric trial equals the expression of `Matched.pruned_eq_weightedHC`,
including in the singular case. -/
theorem sample_identity
    (A : Matrix (Fin (n+1)) (Fin (n+1)) R) (r : Fin (n+1))
    (p : Packed (Fin m) (Fin d) ≃ Fin (n+1)) :
    sample A r p =
      (∑ x : {x : Pruning.Blocks (fun _ : Fin m => 2) d // Pruning.Allowed _ x},
        eval (Evaluation.point (Matched.inverseOnOriginal A p) ((Matched.pairedLayout p).symm x.val))
          (Laplacian.cofactorPolynomial A r)) * (dual (A.submatrix p p)).det := by
  unfold sample
  congr 1
  simp_rw [numericTerm_eq]
  exact (allowedEquiv m d).sum_comp
    (fun x => eval (Evaluation.point (Matched.inverseOnOriginal A p)
      ((Matched.pairedLayout p).symm x.val)) (Laplacian.cofactorPolynomial A r))

theorem sample_eq_weightedHC [CharP R 2]
    (A : Matrix (Fin (n+1)) (Fin (n+1)) R) (r : Fin (n+1))
    (p : Packed (Fin m) (Fin d) ≃ Fin (n+1))
    (h : (Matched.crossingMinor A p).det ≠ 0) (hr : ∀ i, p (tail i) ≠ r) :
    sample A r p = Laplacian.weightedHC A r :=
  (sample_identity A r p).trans (Matched.pruned_eq_weightedHC A r p h hr)

theorem sample_eq_zero_of_singular
    (A : Matrix (Fin (n+1)) (Fin (n+1)) R) (r : Fin (n+1))
    (p : Packed (Fin m) (Fin d) ≃ Fin (n+1))
    (h : (Matched.crossingMinor A p).det = 0) :
    sample A r p = 0 := by
  have hdual : (dual (A.submatrix p p)).det = 0 := by
    rw [dual_det]
    exact h
  rw [sample, hdual, mul_zero]

end B5.Ternary

#print axioms B5.Ternary.sample_identity
#print axioms B5.Ternary.sample_eq_weightedHC
#print axioms B5.Ternary.sample_eq_zero_of_singular
