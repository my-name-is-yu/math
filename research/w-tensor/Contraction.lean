import Lean

namespace WTensor

/-- Contracting the first mode of W in the ordered basis (0,1). -/
def contractFirst [Zero K] (a b : K) (i j : Bool) : K :=
  match i, j with
  | false, false => b
  | false, true => a
  | true, false => a
  | true, true => 0

def W [Zero K] [OfNat K 1] (i j k : Bool) : K :=
  match i, j, k with
  | true, false, false | false, true, false | false, false, true => 1
  | _, _, _ => 0

theorem contraction_coordinates [Zero K] [OfNat K 1] [Add K] [Mul K]
    (a b : K) (i j : Bool)
    (mul_zero' : ∀ x : K, x * 0 = 0) (mul_one' : ∀ x : K, x * 1 = x)
    (zero_add' : ∀ x : K, 0 + x = x) (add_zero' : ∀ x : K, x + 0 = x) :
    a * W false i j + b * W true i j = contractFirst a b i j := by
  cases i <;> cases j <;> simp [W, contractFirst, mul_zero', mul_one', zero_add', add_zero']

def det₂ [Mul K] [Sub K] (m : Bool → Bool → K) : K :=
  m false false * m true true - m false true * m true false

theorem contraction_det [Zero K] [Mul K] [Sub K] [Neg K]
    (a b : K) (mul_zero' : ∀ x : K, x * 0 = 0)
    (zero_sub' : ∀ x : K, 0 - x = -x) :
    det₂ (contractFirst a b) = -(a * a) := by
  simp [det₂, contractFirst, mul_zero', zero_sub']

def applyFunctional [Mul K] [Add K] (a b : K) (v : Bool → K) : K :=
  a * v false + b * v true

/-- The cofactor functional of v has first coordinate v₁ and kills v. -/
theorem cofactor_kills [Mul K] [Add K] [Neg K] [Zero K] (v : Bool → K)
    (mul_comm' : ∀ x y : K, x * y = y * x)
    (neg_mul' : ∀ x y : K, (-x) * y = -(x * y))
    (add_neg' : ∀ x : K, x + -x = 0) :
    applyFunctional (v true) (-(v false)) v = 0 := by
  rw [applyFunctional, neg_mul', mul_comm' (v true) (v false), add_neg']

/-- For a selected first-mode vector with v₁ ≠ 0, its cofactor preserves
the nonzero determinant of the W slice. -/
theorem cofactor_det_ne_zero [Zero K] [Mul K] [Sub K] [Neg K] (v : Bool → K)
    (hv : v true ≠ 0) (mul_zero' : ∀ x : K, x * 0 = 0)
    (zero_sub' : ∀ x : K, 0 - x = -x)
    (nonzero_mul : ∀ x y : K, x ≠ 0 → y ≠ 0 → x * y ≠ 0)
    (nonzero_neg : ∀ x : K, x ≠ 0 → -x ≠ 0) :
    det₂ (contractFirst (v true) (-(v false))) ≠ 0 := by
  rw [contraction_det (v true) (-(v false)) mul_zero' zero_sub']
  exact nonzero_neg _ (nonzero_mul _ _ hv hv)

def contract [Mul K] [Add K] (a b : K) (T : Bool → X → K) (j : X) : K :=
  a * T false j + b * T true j

/-- Contracting a separated term multiplies its remaining coordinates
by a single scalar. -/
theorem contract_product [Mul K] [Add K] (a b : K) (v : Bool → K) (p : X → K)
    (assoc : ∀ x y z : K, (x * y) * z = x * (y * z))
    (add_mul' : ∀ x y z : K, (x + y) * z = x * z + y * z) :
    contract a b (fun i j => v i * p j) =
      fun j => applyFunctional a b v * p j := by
  funext j
  simp [contract, applyFunctional, add_mul', assoc]

theorem contract_kills_term [Mul K] [Add K] [Zero K]
    (a b : K) (v : Bool → K) (p : X → K)
    (h : applyFunctional a b v = 0)
    (assoc : ∀ x y z : K, (x * y) * z = x * (y * z))
    (add_mul' : ∀ x y z : K, (x + y) * z = x * z + y * z)
    (zero_mul' : ∀ x : K, 0 * x = 0) :
    contract a b (fun i j => v i * p j) = fun _ => 0 := by
  rw [contract_product a b v p assoc add_mul']
  simp [h, zero_mul']


universe u v

def sumTerms {K : Type u} {X : Type v} [Zero K] [Add K] [Mul K] (terms : List ((Bool → K) × (X → K)))
    (i : Bool) (j : X) : K :=
  match terms with
  | [] => 0
  | (v, p) :: rest => v i * p j + sumTerms rest i j

/-- Putting a selected term at the head of a list makes deletion explicit. -/
theorem contract_cons_of_killed {K : Type u} {X : Type v} [Zero K] [Add K] [Mul K]
    (a b : K) (v : Bool → K) (p : X → K)
    (rest : List ((Bool → K) × (X → K)))
    (h : applyFunctional a b v = 0)
    (assoc : ∀ x y z : K, (x * y) * z = x * (y * z))
    (leftDistrib : ∀ x y z : K, x * (y + z) = x * y + x * z)
    (rightDistrib : ∀ x y z : K, (x + y) * z = x * z + y * z)
    (addReorder : ∀ x y z w : K, (x + y) + (z + w) = (x + z) + (y + w))
    (zeroMul : ∀ x : K, 0 * x = 0) (zeroAdd : ∀ x : K, 0 + x = x) :
    contract a b (sumTerms ((v, p) :: rest)) = contract a b (sumTerms rest) := by
  funext j
  simp only [contract, sumTerms, leftDistrib, addReorder, ← assoc, ← rightDistrib]
  change applyFunctional a b v * p j + _ = _
  rw [h, zeroMul, zeroAdd]

/-- The arithmetic of the dimension comparison, after applying the pencil and
matrix product rank bounds in the two cuts. -/
theorem comparison_bound (k r joint leftSpan rightSpan rightCount added : Nat)
    (hpencil : 6 * k ≤ leftSpan)
    (hcompare : leftSpan ≤ rightSpan + added)
    (hproduct : rightSpan + k ≤ rightCount)
    (hcount : rightCount + added + joint = r) :
    7 * k + joint ≤ r := by
  omega

#print axioms contraction_coordinates
#print axioms contraction_det
#print axioms cofactor_kills
#print axioms cofactor_det_ne_zero
#print axioms contract_cons_of_killed
#print axioms comparison_bound

end WTensor
