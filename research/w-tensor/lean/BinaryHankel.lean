import BinaryQuadrature

open scoped BigOperators Polynomial
open Polynomial

namespace WTensor

/-- An order-c monic recurrence and absence of a degree-(c-1) relation on
    the actual finite sequence imply nonsingularity of its first Hankel block. -/
theorem minimal_recurrence_hankel {K : Type*} [Field K] {d c : ℕ}
    (m : ℕ → K) (g : Fin c → K)
    (rec : ∀ j, j+c ≤ d → m (j+c) = ∑ k, g k * m (j+k))
    (hmin : ∀ b : Fin c → K,
      (∀ j, j+c ≤ d+1 → ∑ i : Fin c, m (j+i) * b i = 0) → b = 0) :
    (Matrix.of fun a b : Fin c => m (a.val+b.val)).det ≠ 0 := by
  classical
  let H : Matrix (Fin c) (Fin c) K := Matrix.of fun a b => m (a.val+b.val)
  have hk (b : Fin c → K) (hker : H.mulVec b = 0) : b = 0 := by
    apply hmin
    intro j
    induction j using Nat.strong_induction_on with
    | h j ih =>
      intro hj
      by_cases h : j < c
      · exact congrFun hker (⟨j,h⟩ : Fin c)
      · let l := j - c
        have hl : l+c=j := by dsimp [l]; omega
        calc
          ∑ i : Fin c, m (j+i) * b i =
              ∑ i : Fin c, (∑ k : Fin c, g k * m ((l+k)+i)) * b i := by
                apply Finset.sum_congr rfl
                intro i _
                congr 1
                have hidx : j+i.val = l+i.val+c := by omega
                rw [hidx, rec _ (by omega)]
                simp only [add_right_comm l i.val]
          _ = ∑ k : Fin c, g k * ∑ i : Fin c, m ((l+k)+i) * b i := by
                simp_rw [Finset.sum_mul, Finset.mul_sum, mul_assoc]
                exact Finset.sum_comm
          _ = 0 := by
                apply Finset.sum_eq_zero
                intro k _
                rw [ih (l+k.val) (by omega) (by omega), mul_zero]
  have hinj : Function.Injective H.mulVec := by
    intro v w hvw
    apply sub_eq_zero.mp
    apply hk
    rw [Matrix.mulVec_sub, hvw, sub_self]
  exact ((Matrix.isUnit_iff_isUnit_det _).mp (Matrix.mulVec_injective_iff_isUnit.mp hinj)).ne_zero

/-- The column-shift companion, using the right-hand coefficients of the recurrence. -/
def recurrenceCompanion {K : Type*} [Field K] {c : ℕ} (g : Fin c → K) :
    Matrix (Fin c) (Fin c) K := fun i j =>
  if h : j.val+1 < c then if i = ⟨j.val+1,h⟩ then 1 else 0 else g i

/-- Every hinge slice of the grouped tensor is the first Hankel block
    multiplied by the indicated power of the companion. -/
theorem hankel_slices_from_recurrence {K : Type*} [Field K] {c d : ℕ}
    (m : ℕ → K) (g : Fin c → K)
    (rec : ∀ j, j+c ≤ d → m (j+c) = ∑ k, g k * m (j+k))
    (l : ℕ) (hl : l+2*c ≤ d+2) :
    (Matrix.of fun a b : Fin c => m (l+a.val+b.val)) =
      (Matrix.of fun a b : Fin c => m (a.val+b.val)) * recurrenceCompanion g ^ l := by
  classical
  induction l with
  | zero => simp
  | succ l ih =>
    rw [pow_succ, ← Matrix.mul_assoc, ← ih (by omega)]
    ext a b
    rw [Matrix.mul_apply]
    by_cases h : b.val+1 < c
    · simp [recurrenceCompanion, h, mul_ite]
      congr 1
      omega
    · simp only [recurrenceCompanion, dif_neg h, Matrix.of_apply]
      have ht : b.val+1 = c := by omega
      have hi : l+1+a.val+b.val = (l+a.val)+c := by omega
      rw [hi,rec _ (by omega)]
      exact Finset.sum_congr rfl fun i _ => mul_comm _ _

/-- At a multiple root both value and first derivative descend through the
    monic remainder, without choosing a basis or a Jordan normal form. -/
theorem first_jet_remainder {K : Type*} [Field K] (g f : K[X]) (a : K)
    (hg : g.Monic) (h₀ : g.eval a = 0) (h₁ : g.derivative.eval a = 0) :
    (f %ₘ g).eval a = f.eval a ∧
      (f %ₘ g).derivative.eval a = f.derivative.eval a := by
  have h := modByMonic_add_div f hg
  constructor
  · simpa [h₀] using congrArg (Polynomial.eval a) h
  · simpa [derivative_add, derivative_mul, h₀, h₁] using
      congrArg (fun p : K[X] => p.derivative.eval a) h

/-- The derivative row at a multiple root extracts the square-zero
    direction once. Its value on every distinct second insertion is zero. -/
theorem repeated_root_hinge_pairing {K I : Type*} [Field K]
    (s : Finset I) (t : I → K) (g : K[X]) (a : K)
    (hg : g.Monic) (h₀ : g.eval a = 0) (h₁ : g.derivative.eval a = 0) :
    let n := X - C a
    let U := ∏ i ∈ s, (1 + C (t i) * n)
    ((n * U) %ₘ g).derivative.eval a = 1 ∧
      ∀ v : K[X], ((n^2 * v) %ₘ g).derivative.eval a = 0 := by
  dsimp only
  constructor
  · rw [(first_jet_remainder g _ a hg h₀ h₁).2]
    simp [derivative_mul, derivative_sub, eval_prod]
  · intro v
    rw [(first_jet_remainder g _ a hg h₀ h₁).2, pow_two]
    simp [derivative_mul]

#print axioms minimal_recurrence_hankel
#print axioms hankel_slices_from_recurrence
#print axioms first_jet_remainder
#print axioms repeated_root_hinge_pairing

end WTensor
