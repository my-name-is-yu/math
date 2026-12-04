import Mathlib
namespace B5
open Matrix
variable {I R : Type*} [Fintype I] [DecidableEq I] [Field R]

/-- Input order is tails, heads, then any unpaired vertices. Output order is
tail coordinates, the corresponding weighted rows, then unused coordinates. -/
def dual {U : Type*} [Fintype U] [DecidableEq U]
    (A : Matrix ((I ⊕ I) ⊕ U) ((I ⊕ I) ⊕ U) R) :=
  let tails : I → (I ⊕ I) ⊕ U := fun i => Sum.inl (Sum.inl i)
  let heads : I → (I ⊕ I) ⊕ U := fun i => Sum.inl (Sum.inr i)
  let used := Matrix.fromBlocks (1 : Matrix I I R) 0 (A.submatrix tails tails)
    (A.submatrix tails heads)
  Matrix.fromBlocks used (Matrix.fromRows 0 (A.submatrix tails Sum.inr))
    0 (1 : Matrix U U R)

theorem dual_det {U : Type*} [Fintype U] [DecidableEq U]
    (A : Matrix ((I ⊕ I) ⊕ U) ((I ⊕ I) ⊕ U) R) :
    (dual A).det = (A.submatrix (fun i : I => Sum.inl (Sum.inl i))
                                (fun j : I => Sum.inl (Sum.inr j))).det := by
  simp [dual, Matrix.det_fromBlocks_zero₁₂]

abbrev Packed (I U : Type*) := (I ⊕ I) ⊕ U
def tail {U : Type*} (i : I) : Packed I U := .inl (.inl i)
def head {U : Type*} (i : I) : Packed I U := .inl (.inr i)

omit [Fintype I] in
theorem dual_head {U : Type*} [Fintype U] [DecidableEq U]
    (A : Matrix (Packed I U) (Packed I U) R) (i : I) :
    dual A (head i) = A (tail i) := by
  funext j
  rcases j with (j | j) | j <;> rfl

omit [Fintype I] in
theorem dual_tail {U : Type*} [Fintype U] [DecidableEq U]
    (A : Matrix (Packed I U) (Packed I U) R) (i : I) :
    dual A (tail i) = Pi.single (tail i) 1 := by
  funext j
  rcases j with (k | k) | k
  · change (1 : Matrix I I R) i k = _
    by_cases h : i = k <;> simp [Matrix.one_apply, tail, Pi.single_apply, h, eq_comm]
  · simp [dual, tail, Matrix.fromBlocks, Matrix.of_apply]
  · simp [dual, tail, Matrix.fromBlocks, Matrix.of_apply]

/-- The two coordinates recover the stated *original* forms using the inverse dual matrix. -/
theorem inverse_pair {U : Type*} [Fintype U] [DecidableEq U]
    (A : Matrix (Packed I U) (Packed I U) R)
    (h : (A.submatrix tail head).det ≠ 0) (z : Packed I U → R) (i : I) :
    let x := (dual A)⁻¹ *ᵥ z
    x (tail i) = z (tail i) ∧ (A *ᵥ x) (tail i) = z (head i) := by
  have hu : IsUnit (dual A).det := isUnit_iff_ne_zero.mpr ((dual_det A).trans_ne h)
  have he : dual A *ᵥ ((dual A)⁻¹ *ᵥ z) = z := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hu, Matrix.one_mulVec]
  constructor
  · have v := congrFun he (tail i)
    simpa only [Matrix.mulVec, dual_tail, single_one_dotProduct] using v
  · have v := congrFun he (head i)
    simpa only [Matrix.mulVec, dual_head] using v

#print axioms inverse_pair
#print axioms dual_det
end B5
