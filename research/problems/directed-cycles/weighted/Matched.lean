import Basis
import Evaluation

open scoped BigOperators
open Matrix MvPolynomial

namespace B5.Matched

variable {R : Type*} [Field R]
variable {n m d : ℕ}

/-- The minor with matched tails as rows and matched heads as columns. -/
def crossingMinor (A : Matrix (Fin (n + 1)) (Fin (n + 1)) R)
    (p : Packed (Fin m) (Fin d) ≃ Fin (n + 1)) : Matrix (Fin m) (Fin m) R :=
  A.submatrix (fun i ↦ p (tail i)) (fun j ↦ p (head j))

/-- Invert the dual matrix in packed coordinates, then transport it back to
the original vertex labels. -/
noncomputable def inverseOnOriginal (A : Matrix (Fin (n + 1)) (Fin (n + 1)) R)
    (p : Packed (Fin m) (Fin d) ≃ Fin (n + 1)) : Matrix (Fin (n + 1)) (Fin (n + 1)) R :=
  ((dual (A.submatrix p p))⁻¹).submatrix p.symm p.symm

/-- Each original Boolean point corresponds to unused bits and one two-bit
block per matched pair. -/
def pairedLayout (p : Packed (Fin m) (Fin d) ≃ Fin (n + 1)) :
    Pruning.Cube (n + 1) ≃ Pruning.Blocks (fun _ : Fin m ↦ 2) d where
  toFun z := (fun k ↦ z (p (Sum.inr k)),
    fun i j ↦ if j = 0 then z (p (tail i)) else z (p (head i)))
  invFun x v :=
    match p.symm v with
    | .inl (.inl i) => x.2 i 0
    | .inl (.inr i) => x.2 i 1
    | .inr k => x.1 k
  left_inv z := by
    funext v
    obtain ⟨w, rfl⟩ := p.surjective v
    rcases w with (i | i) | k <;> simp [tail, head]
  right_inv x := by
    apply Prod.ext
    · funext k
      simp
    · funext i j
      fin_cases j <;> simp [tail, head]

private theorem paired_forms
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) R)
    (p : Packed (Fin m) (Fin d) ≃ Fin (n + 1))
    (h : (crossingMinor A p).det ≠ 0) (z : Pruning.Cube (n + 1)) (i : Fin m) :
    let x := Evaluation.point (inverseOnOriginal A p) z
    x (p (tail i)) = boolValue R (z (p (tail i))) ∧
      (A.mulVec x) (p (tail i)) = boolValue R (z (p (head i))) := by
  let u (j : Fin (n + 1)) : R := boolValue R (z j)
  let B := A.submatrix p p
  let y := (dual B)⁻¹ *ᵥ (u ∘ p)
  let x := Evaluation.point (inverseOnOriginal A p) z
  have hx : x ∘ p = y := by
    funext j
    change (((dual B)⁻¹).submatrix p.symm p.symm *ᵥ u) (p j) = y j
    rw [Matrix.submatrix_mulVec_equiv _ _ _ p.symm]
    simp [y]
  have hAx : (B *ᵥ y) = (A *ᵥ x) ∘ p := by
    rw [← hx]
    change (A.submatrix p p *ᵥ (x ∘ p)) = _
    rw [Matrix.submatrix_mulVec_equiv _ _ _ p]
    simp [Function.comp_def]
  have hB : (B.submatrix tail head).det ≠ 0 := h
  have forms := inverse_pair B hB (u ∘ p) i
  change y (tail i) = u (p (tail i)) ∧
    (B *ᵥ y) (tail i) = u (p (head i)) at forms
  rw [hAx, ← hx] at forms
  exact forms

theorem extent (p : Packed (Fin m) (Fin d) ≃ Fin (n + 1)) :
    n + 1 = 2 * m + d := by
  have h := (Fintype.card_congr p).symm
  simpa [Packed, two_mul] using h

/-- Exactly three Boolean choices per matched pair and two per unused
coordinate. -/
theorem paired_card :
    Nat.card {x : Pruning.Blocks (fun _ : Fin m ↦ 2) d // Pruning.Allowed _ x} =
      3 ^ m * 2 ^ d := by
  rw [Pruning.allowed_card]
  simp [mul_comm]

/-- The same count on cubes indexed by the original vertices. -/
theorem original_paired_card (p : Packed (Fin m) (Fin d) ≃ Fin (n + 1)) :
    Nat.card {z : Pruning.Cube (n + 1) // Pruning.Allowed _ (pairedLayout p z)} =
      3 ^ m * 2 ^ ((n + 1) - 2 * m) := by
  rw [Nat.card_congr ((pairedLayout p).subtypeEquivOfSubtype), paired_card,
    extent p, Nat.add_sub_cancel_left]

/-- The concrete inverse-dual sieve computes the weighted Hamilton-cycle
sum, with only the crossing-minor hypothesis and the root outside the
matched tails. -/
theorem pruned_eq_weightedHC [CharP R 2]
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) R) (r : Fin (n + 1))
    (p : Packed (Fin m) (Fin d) ≃ Fin (n + 1))
    (h : (crossingMinor A p).det ≠ 0) (hr : ∀ i, p (tail i) ≠ r) :
    (∑ x : {x : Pruning.Blocks (fun _ : Fin m ↦ 2) d // Pruning.Allowed _ x},
      eval (Evaluation.point (inverseOnOriginal A p) ((pairedLayout p).symm x.val))
        (Laplacian.cofactorPolynomial A r)) *
      (dual (A.submatrix p p)).det = Laplacian.weightedHC A r := by
  let P := inverseOnOriginal A p
  have forms (z : Pruning.Cube (n + 1)) (i : Fin m)
      (hz : (pairedLayout p z).2 i = (fun _ ↦ false)) :
      Evaluation.point P z (p (tail i)) = 0 ∧
        (A *ᵥ Evaluation.point P z) (p (tail i)) = 0 := by
    have hf := paired_forms A p h z i
    have h0 : z (p (tail i)) = false := by
      simpa [pairedLayout] using congrFun hz (0 : Fin 2)
    have h1 : z (p (head i)) = false := by
      simpa [pairedLayout] using congrFun hz (1 : Fin 2)
    simpa [P, h0, h1, boolValue] using hf
  have hsum := Evaluation.pruned_eq_weightedHC (fun _ : Fin m ↦ 2) (pairedLayout p)
    A P r (fun i ↦ p (tail i)) hr forms
  have hB : ((A.submatrix p p).submatrix tail head).det ≠ 0 := h
  have hu : IsUnit (dual (A.submatrix p p)).det :=
    isUnit_iff_ne_zero.mpr ((dual_det (A.submatrix p p)).trans_ne hB)
  have hdet : P.det * (dual (A.submatrix p p)).det = 1 := by
    rw [show P.det = ((dual (A.submatrix p p))⁻¹).det from
      Matrix.det_submatrix_equiv_self p.symm _]
    exact Matrix.det_nonsing_inv_mul_det _ hu
  rw [hsum, mul_assoc, hdet, mul_one]

end B5.Matched

#print axioms B5.Matched.extent
#print axioms B5.Matched.paired_card
#print axioms B5.Matched.original_paired_card
#print axioms B5.Matched.pruned_eq_weightedHC
