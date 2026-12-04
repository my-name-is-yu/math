import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

open scoped BigOperators
open Matrix MvPolynomial

noncomputable section

namespace B5.Laplacian

variable {V R : Type*} [Fintype V] [DecidableEq V] [CommRing R]

/-- The incidence matrix with the root's row replaced by its coordinate row. -/
def successorMatrix (r : V) (s : V → V) : Matrix V V R :=
  fun i j => (if i = j then 1 else 0) - if i ≠ r ∧ s i = j then 1 else 0

/-- Row contribution when the successor of vertex `i` is `j`. -/
def rowTerm (A : Matrix V V R) (r i j : V) : V → MvPolynomial V R :=
  fun k => (C (A i j) * X j) * successorMatrix r (fun _ => j) i k

/-- The whole Laplacian with a single diagonal entry in the root row. -/
def augmented (A : Matrix V V R) (r : V) : Matrix V V (MvPolynomial V R) :=
  fun i => ∑ j, rowTerm A r i j

theorem row_expansion (A : Matrix V V R) (r : V) :
    (augmented A r).det =
      ∑ s : V → V,
        (∏ i, C (A i (s i)) * X (s i)) * (successorMatrix r s).det := by
  classical
  unfold augmented
  let det : MultilinearMap (MvPolynomial V R) (fun _ : V => V → MvPolynomial V R)
      (MvPolynomial V R) := Matrix.detRowAlternating.toMultilinearMap
  change det (fun i => ∑ j, rowTerm A r i j) = _
  rw [det.map_sum (fun i j => rowTerm A r i j)]
  apply Finset.sum_congr rfl
  intro s _
  change det (fun i => rowTerm A r i (s i)) = _
  rw [← smul_eq_mul]
  exact det.map_smul_univ
    (fun i => C (A i (s i)) * X (s i)) (successorMatrix r s)

def degreeOf (s : V → V) : V →₀ ℕ :=
  ∑ i, Finsupp.single (s i) 1

def squarefreeDegree : V →₀ ℕ := degreeOf (id : V → V)

omit [DecidableEq V] in
theorem factor_weight (A : Matrix V V R) (s : V → V) :
    (∏ i, C (A i (s i)) * X (s i)) =
      monomial (degreeOf s) (∏ i, A i (s i)) := by
  rw [degreeOf, MvPolynomial.monomial_sum_prod]
  apply Finset.prod_congr rfl
  intro i _
  simp [MvPolynomial.X, MvPolynomial.C_mul_monomial]

theorem degree_apply (s : V → V) (v : V) :
    degreeOf s v = ∑ i, if s i = v then 1 else 0 := by
  simp [degreeOf, Finsupp.finsetSum_apply, Finsupp.single_apply]

theorem degree_id_apply (v : V) : (squarefreeDegree : V →₀ ℕ) v = 1 := by
  classical
  simp only [squarefreeDegree, degree_apply, id_eq]
  simp

theorem degree_eq_iff (s : V → V) :
    degreeOf s = squarefreeDegree ↔ Function.Bijective s := by
  classical
  constructor
  · intro h
    apply (Finite.injective_iff_bijective).mp
    intro i j hj
    by_contra hij
    have hle : (2 : ℕ) ≤ ∑ k, if s k = s j then 1 else 0 := by
      calc
        2 = ∑ k ∈ ({i, j} : Finset V), if s k = s j then 1 else 0 := by
          rw [Finset.sum_insert (by simp [hij])]
          rw [Finset.sum_singleton, if_pos hj, if_pos rfl]
        _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.subset_univ _) (fun _ _ _ => Nat.zero_le _)
    rw [← degree_apply, h, degree_id_apply] at hle
    omega
  · intro h
    let e := Equiv.ofBijective s h
    unfold degreeOf squarefreeDegree
    exact e.sum_comp (fun v => Finsupp.single v 1)

/-- Every vertex's successor orbit visits the fixed root. Together with bijectivity,
this says exactly that the successor graph is a single spanning directed cycle. -/
def Rooted (r : V) (s : V → V) : Prop :=
  ∀ v, ∃ k : ℕ, s^[k] v = r

omit [Fintype V] [DecidableEq V] in
theorem rooted_step {s : V → V} {r i : V} (hi : i ≠ r) :
    (∃ k : ℕ, s^[k] i = r) ↔ ∃ k : ℕ, s^[k] (s i) = r := by
  constructor
  · rintro ⟨_ | k, hk⟩
    · exact (hi hk).elim
    · exact ⟨k, by simpa only [Function.iterate_succ_apply] using hk⟩
  · rintro ⟨k, hk⟩
    exact ⟨k+1, by simpa only [Function.iterate_succ_apply] using hk⟩

theorem successor_mulVec (r : V) (s : V → V) (v : V → R) (i : V) :
    (successorMatrix r s *ᵥ v) i = v i - if i = r then 0 else v (s i) := by
  classical
  by_cases hi : i = r
  · simp [Matrix.mulVec, dotProduct, successorMatrix, hi, ite_mul]
  · simp [Matrix.mulVec, dotProduct, successorMatrix, hi, sub_mul,
      Finset.sum_sub_distrib, ite_mul]

theorem rooted_eq_zero (r : V) (s : V → V) (h : Rooted r s) (v : V → R)
    (hv : successorMatrix r s *ᵥ v = 0) : v = 0 := by
  have h0 : v r = 0 := by
    simpa [successor_mulVec] using congrFun hv r
  have hstep (i : V) (hi : i ≠ r) : v i = v (s i) := by
    have := congrFun hv i
    simpa [successor_mulVec, hi, sub_eq_zero] using this
  have aux (k : ℕ) (i : V) (hi : s^[k] i = r) : v i = 0 := by
    induction k generalizing i with
    | zero =>
      change i = r at hi
      simpa [hi] using h0
    | succ k ih =>
      by_cases hir : i = r
      · simpa [hir] using h0
      · rw [hstep i hir]
        apply ih
        simpa only [Function.iterate_succ_apply] using hi
  funext i
  obtain ⟨k, hk⟩ := h i
  exact aux k i hk

theorem nonrooted_kernel {r : V} {s : V → V} (h : ¬Rooted r s) :
    ∃ v : V → R, successorMatrix r s *ᵥ v = 0 ∧
      ∃ i, v i = 1 := by
  classical
  let v : V → R := fun i => if ∃ k : ℕ, s^[k] i = r then 0 else 1
  use v
  constructor
  · funext i
    rw [successor_mulVec]
    by_cases hi : i = r
    · subst i
      have hr : ∃ k : ℕ, s^[k] r = r := ⟨0, rfl⟩
      simp [v, hr]
    · simp [hi, v, rooted_step hi]
  · obtain ⟨i, hi⟩ := Classical.not_forall.mp h
    exact ⟨i, by simp [v, hi]⟩

local instance rootedDecidable (r : V) (s : V → V) : Decidable (Rooted r s) :=
  Classical.propDecidable _

theorem successor_det_zmod (r : V) (s : V → V) :
    (successorMatrix r s : Matrix V V (ZMod 2)).det =
      if Rooted r s then 1 else 0 := by
  classical
  by_cases h : Rooted r s
  · rw [if_pos h]
    have hn : (successorMatrix r s : Matrix V V (ZMod 2)).det ≠ 0 := by
      intro hd
      obtain ⟨v, hv, hm⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hd
      exact hv (rooted_eq_zero r s h v hm)
    apply ZMod.val_injective 2
    have hlt := ZMod.val_lt (successorMatrix r s : Matrix V V (ZMod 2)).det
    have hne : (successorMatrix r s : Matrix V V (ZMod 2)).det.val ≠ 0 := by
      simpa [ZMod.val_eq_zero] using hn
    have heq : (successorMatrix r s : Matrix V V (ZMod 2)).det.val = 1 := by omega
    exact heq
  · rw [if_neg h]
    obtain ⟨v, hv, i, hi⟩ := nonrooted_kernel (R := ZMod 2) h
    apply Matrix.exists_mulVec_eq_zero_iff.mp
    refine ⟨v, ?_, hv⟩
    intro hz
    simp [hz] at hi

theorem successor_det [CharP R 2] (r : V) (s : V → V) :
    (successorMatrix r s : Matrix V V R).det =
      if Rooted r s then 1 else 0 := by
  classical
  let φ : ZMod 2 →+* R := ZMod.castHom (dvd_rfl : 2 ∣ 2) R
  have hm : (successorMatrix r s : Matrix V V R) =
      (successorMatrix r s : Matrix V V (ZMod 2)).map φ := by
    ext i j
    simp only [successorMatrix, Matrix.map_apply, map_sub]
    split <;> split <;> simp
  rw [hm]
  change (φ.mapMatrix (successorMatrix r s : Matrix V V (ZMod 2))).det = _
  rw [← RingHom.map_det, successor_det_zmod]
  split <;> simp

/-- Sum the products of arc weights over successor permutations with one orbit. -/
noncomputable def weightedHC (A : Matrix V V R) (r : V) : R := by
  classical
  exact ∑ s : V → V,
    if Function.Bijective s ∧ Rooted r s then ∏ i, A i (s i) else 0

theorem coeff_augmented [CharP R 2] (A : Matrix V V R) (r : V) :
    coeff squarefreeDegree (augmented A r).det = weightedHC A r := by
  classical
  rw [row_expansion, weightedHC, MvPolynomial.coeff_sum]
  apply Finset.sum_congr rfl
  intro s _
  rw [factor_weight, successor_det]
  by_cases hr : Rooted r s
  · simp [hr, MvPolynomial.coeff_monomial, degree_eq_iff]
  · simp [hr]

def outLinear (A : Matrix V V R) (i : V) : MvPolynomial V R :=
  ∑ j, C (A i j) * X j

def laplacian (A : Matrix V V R) : Matrix V V (MvPolynomial V R) :=
  fun i j => (if i = j then outLinear A i else 0) - C (A i j) * X j

theorem augmented_apply (A : Matrix V V R) (r i k : V) :
    augmented A r i k =
      if i = r then (if i = k then outLinear A i else 0) else laplacian A i k := by
  classical
  simp only [augmented, Finset.sum_apply, rowTerm, successorMatrix,
    mul_sub, Finset.sum_sub_distrib]
  by_cases hir : i = r
  · simp [hir, outLinear]
  · simp [hir, laplacian, outLinear, mul_ite, Finset.sum_ite_eq']

/-- The claimed polynomial with the root's row and column deleted. -/
def cofactorPolynomial {n : ℕ} (A : Matrix (Fin (n+1)) (Fin (n+1)) R)
    (r : Fin (n+1)) : MvPolynomial (Fin (n+1)) R :=
  outLinear A r * ((laplacian A).submatrix r.succAbove r.succAbove).det

theorem det_augmented_eq_cofactor [CharP R 2] {n : ℕ}
    (A : Matrix (Fin (n+1)) (Fin (n+1)) R) (r : Fin (n+1)) :
    (augmented A r).det = cofactorPolynomial A r := by
  classical
  rw [Matrix.det_succ_row _ r, cofactorPolynomial]
  have hrow (j : Fin (n+1)) :
      augmented A r r j = if j = r then outLinear A r else 0 := by
    simp [augmented_apply, eq_comm]
  simp_rw [hrow, mul_ite, ite_mul, mul_zero, zero_mul]
  rw [Finset.sum_ite_eq']
  simp only [Finset.mem_univ, if_true]
  have hminor : (augmented A r).submatrix r.succAbove r.succAbove =
      (laplacian A).submatrix r.succAbove r.succAbove := by
    ext i j
    simp [Matrix.submatrix_apply, augmented_apply, Fin.succAbove_ne]
  have hneg : (-1 : MvPolynomial (Fin (n+1)) R) = 1 := by
    apply neg_eq_iff_add_eq_zero.mpr
    simpa only [Nat.cast_ofNat, one_add_one_eq_two] using
      (CharP.cast_eq_zero (MvPolynomial (Fin (n+1)) R) 2)
  rw [hminor, hneg, one_pow, one_mul]

/-- The squarefree coefficient of `(Ax)_r det L_r(x)` is the weighted
Hamilton-cycle sum, over every commutative ring of characteristic two. -/
theorem cofactor_coeff_eq_weightedHC [CharP R 2] {n : ℕ}
    (A : Matrix (Fin (n+1)) (Fin (n+1)) R) (r : Fin (n+1)) :
    coeff squarefreeDegree (cofactorPolynomial A r) = weightedHC A r := by
  rw [← det_augmented_eq_cofactor]
  exact coeff_augmented A r


/-- Every successor choice selects exactly one variable per vertex. -/
theorem augmented_homogeneous [CharP R 2] (A : Matrix V V R) (r : V) :
    (augmented A r).det.IsHomogeneous (Fintype.card V) := by
  classical
  rw [row_expansion]
  apply (homogeneousSubmodule V R (Fintype.card V)).sum_mem
  intro s _
  rw [factor_weight, successor_det]
  by_cases hr : Rooted r s
  · rw [if_pos hr, mul_one]
    apply isHomogeneous_monomial
    simp [degreeOf, map_sum, Finsupp.degree_single]
  · rw [if_neg hr, mul_zero]
    exact isHomogeneous_zero _ _ _

theorem cofactor_homogeneous [CharP R 2] {n : ℕ}
    (A : Matrix (Fin (n+1)) (Fin (n+1)) R) (r : Fin (n+1)) :
    (cofactorPolynomial A r).IsHomogeneous (n+1) := by
  rw [← det_augmented_eq_cofactor]
  simpa only [Fintype.card_fin] using augmented_homogeneous A r

end B5.Laplacian

#print axioms B5.Laplacian.cofactor_coeff_eq_weightedHC
#print axioms B5.Laplacian.cofactor_homogeneous
