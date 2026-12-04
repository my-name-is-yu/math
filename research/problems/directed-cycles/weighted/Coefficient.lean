import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Data.Fintype.BigOperators

open scoped BigOperators
open MvPolynomial

namespace B5

variable {R σ : Type*} [CommRing R] [CharP R 2] [Fintype σ]

/-- Exponent vector of the product of one copy of every variable. -/
noncomputable def allOnes (σ : Type*) [Fintype σ] : σ →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun _ : σ => 1)

@[simp] theorem allOnes_apply (i : σ) : allOnes σ i = 1 := by
  simp [allOnes]

/-- The embedding of the two Boolean values into the coefficient ring. -/
def boolValue (R : Type*) [Zero R] [One R] (b : Bool) : R :=
  if b then 1 else 0

private theorem allOnes_of_pos_of_sum_le (d : σ →₀ ℕ)
    (hpos : ∀ i, 0 < d i) (hdegree : (∑ i, d i) ≤ Fintype.card σ) :
    d = allOnes σ := by
  classical
  ext i
  rw [allOnes_apply]
  by_contra h
  have hlt : 1 < d i := by have := hpos i; omega
  have hs : (∑ _j : σ, (1 : ℕ)) < ∑ j, d j := by
    exact Finset.sum_lt_sum (fun j _ ↦ hpos j) ⟨i, Finset.mem_univ _, hlt⟩
  simp at hs
  omega

variable [DecidableEq σ]

private theorem sum_eval_monomial (d : σ →₀ ℕ) (r : R)
    (hdegree : (∑ i, d i) ≤ Fintype.card σ) :
    (∑ b : σ → Bool, eval (fun i ↦ boolValue R (b i)) (monomial d r)) =
      coeff (allOnes σ) (monomial d r) := by
  classical
  have coordinate (i : σ) :
      (∑ b : Bool, boolValue R b ^ d i) = if d i = 0 then 0 else 1 := by
    by_cases h : d i = 0
    · simp [h, CharTwo.two_eq_zero]
    · simp [boolValue, h]
  simp_rw [eval_monomial, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)]
  rw [← Finset.mul_sum, ← Fintype.prod_sum
    (κ := fun _ : σ => Bool) (fun i b => boolValue R b ^ d i)]
  simp_rw [coordinate]
  rw [coeff_monomial]
  by_cases hpos : ∀ i, 0 < d i
  · have hd := allOnes_of_pos_of_sum_le d hpos hdegree
    simp [hd]
  · obtain ⟨i, hi⟩ := not_forall.mp hpos
    have hz : d i = 0 := Nat.eq_zero_of_not_pos hi
    have hne : d ≠ allOnes σ := by
      intro h
      have hh := DFunLike.congr_fun h i
      simp [hz] at hh
    rw [if_neg hne, Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hz]), mul_zero]

/-- In characteristic two, summing over the Boolean cube selects the all-ones
coefficient of any polynomial of total degree at most the number of variables. -/
theorem sum_eval_bool_eq_coeff (p : MvPolynomial σ R)
    (hdegree : p.totalDegree ≤ Fintype.card σ) :
    (∑ b : σ → Bool, eval (fun i ↦ boolValue R (b i)) p) = coeff (allOnes σ) p := by
  classical
  calc
    _ = ∑ b : σ → Bool, ∑ d ∈ p.support,
        eval (fun i ↦ boolValue R (b i)) (monomial d (coeff d p)) := by
      apply Finset.sum_congr rfl
      intro b _
      rw [← eval_sum]
      exact congrArg (eval (fun i ↦ boolValue R (b i))) p.as_sum
    _ = ∑ d ∈ p.support, ∑ b : σ → Bool,
        eval (fun i ↦ boolValue R (b i)) (monomial d (coeff d p)) := Finset.sum_comm
    _ = ∑ d ∈ p.support, coeff (allOnes σ) (monomial d (coeff d p)) := by
      apply Finset.sum_congr rfl
      intro d hd
      apply sum_eval_monomial
      have h := (le_totalDegree hd).trans hdegree
      rwa [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)] at h
    _ = _ := by rw [← coeff_sum, ← p.as_sum]

/-- Linear form represented by a row of a substitution matrix. -/
noncomputable def linearForm (a : σ → R) : MvPolynomial σ R :=
  ∑ j, C (a j) * X j

omit [CharP R 2] [DecidableEq σ] in
private theorem linearForm_homogeneous (a : σ → R) :
    (linearForm a).IsHomogeneous 1 := by
  unfold linearForm
  exact IsHomogeneous.sum _ _ _ (fun j _ ↦
    (isHomogeneous_X (R := R) j).C_mul (a j))

omit [CharP R 2] [DecidableEq σ] in
@[simp] theorem eval_linearForm (x : σ → R) (a : σ → R) :
    eval x (linearForm a) = ∑ j, a j * x j := by
  simp [linearForm]

omit [DecidableEq σ] in
/-- At a Boolean point, the square of a linear form is the linear form
obtained by squaring each coefficient. -/
private theorem eval_linearForm_sq_on_bool (b : σ → Bool) (a : σ → R) :
    (eval (fun j ↦ boolValue R (b j)) (linearForm a)) ^ 2 =
      eval (fun j ↦ boolValue R (b j)) (linearForm (fun j ↦ a j ^ 2)) := by
  simp only [eval_linearForm]
  change frobenius R 2 (∑ j, a j * boolValue R (b j)) = _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro j _
  change (a j * boolValue R (b j)) ^ 2 = _
  cases b j <;> simp [boolValue]

/-- A repeated variable monomial of bounded degree contributes zero to the
Boolean-cube sum after linear substitution. One repeated factor is squared,
then its degree drops on the Boolean cube. -/
theorem sum_eval_bool_linear_monomial_eq_zero (A : σ → σ → R) (d : σ →₀ ℕ)
    (r : R) (hdegree : (∑ i, d i) ≤ Fintype.card σ) (hrepeat : ∃ i, 2 ≤ d i) :
    (∑ b : σ → Bool, eval (fun i ↦ ∑ j, A i j * boolValue R (b j))
      (monomial d r)) = 0 := by
  classical
  obtain ⟨i, hi⟩ := hrepeat
  let e := d - Finsupp.single i 2
  have hde : e + Finsupp.single i 2 = d :=
    tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr hi)
  have hde_deg : e.degree + 2 = d.degree := by
    simpa using congrArg Finsupp.degree hde
  let q : MvPolynomial σ R := eval₂ C (fun j ↦ linearForm (A j)) (monomial e r)
  let q' := q * linearForm (fun j ↦ A i j ^ 2)
  have hq : q.IsHomogeneous e.degree := by
    simpa [q] using (isHomogeneous_monomial r (d := e) rfl).eval₂ C
      (fun j ↦ linearForm (A j)) (fun a ↦ isHomogeneous_C _ a)
      (fun j ↦ linearForm_homogeneous (A j))
  have hq' : q'.IsHomogeneous (e.degree + 1) :=
    hq.mul (linearForm_homogeneous _)
  have hlt : e.degree + 1 < Fintype.card σ := by
    rw [← Finsupp.degree_eq_sum] at hdegree
    omega
  have hd_ones : (allOnes σ).degree = Fintype.card σ := by
    simp [Finsupp.degree_eq_sum]
  have heval (b : σ → Bool) :
      eval (fun j ↦ ∑ k, A j k * boolValue R (b k)) (monomial d r) =
        eval (fun j ↦ boolValue R (b j)) q' := by
    have hfactor : monomial d r = monomial e r * X i ^ 2 := by
      rw [X_pow_eq_monomial, monomial_mul, hde, mul_one]
    rw [hfactor, map_mul, map_pow, eval_X]
    simp only [q', q, map_mul, eval_eval₂, eval_linearForm]
    have hcomp : (eval (fun j ↦ boolValue R (b j))).comp C = RingHom.id R := by
      ext a
      simp
    rw [hcomp, eval₂_id]
    congr 1
    simpa only [eval_linearForm] using eval_linearForm_sq_on_bool b (A i)
  simp_rw [heval]
  rw [sum_eval_bool_eq_coeff q' (hq'.totalDegree_le.trans hlt.le)]
  exact hq'.coeff_eq_zero (by rw [hd_ones]; omega)

end B5

#print axioms B5.sum_eval_bool_eq_coeff
#print axioms B5.sum_eval_bool_linear_monomial_eq_zero
