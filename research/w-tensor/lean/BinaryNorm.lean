import Mathlib.LinearAlgebra.Matrix.Polynomial
import Mathlib.Data.Matrix.Kronecker

open scoped BigOperators Polynomial Kronecker
open Polynomial Matrix

namespace WTensor.BinaryCover
noncomputable section
variable {K : Type*} [Field K] {J H : Type*} [Fintype J] [DecidableEq J]
  [Fintype H] [DecidableEq H]

abbrev Mat (K : Type*) [Field K] (J : Type*) := Matrix J J K[X]
def Bounded (M : Mat K J) (n : ℕ) := ∀ i j, (M i j).natDegree ≤ n

omit [Fintype J] [DecidableEq J] in
theorem bounded_smul {M : Mat K J} {n : ℕ} (a : K[X]) (h : Bounded M n) :
    Bounded (a • M) (a.natDegree + n) := fun i j =>
  (natDegree_mul_le (p := a) (q := M i j)).trans (Nat.add_le_add_left (h i j) _)

omit [DecidableEq J] in
theorem bounded_mul {A B : Mat K J} {m n : ℕ} (ha : Bounded A m) (hb : Bounded B n) :
    Bounded (A*B) (m+n) := by
  intro i j
  rw [Matrix.mul_apply]
  exact natDegree_sum_le_of_forall_le _ _ fun k _ =>
    (natDegree_mul_le).trans (Nat.add_le_add (ha i k) (hb k j))

theorem bounded_pow {A : Mat K J} {m : ℕ} (ha : Bounded A m) (n : ℕ) :
    Bounded (A^n) (n*m) := by
  induction n with
  | zero => intro i j; simp [Matrix.one_apply]; split <;> simp
  | succ n ih => rw [pow_succ,Nat.succ_mul]; exact bounded_mul ih ha

/-- The highest allowed coefficient of a polynomial determinant is the
    determinant of the matrix of highest allowed coefficients. -/
theorem det_top {A : Mat K J} {d : ℕ} (h : Bounded A d) :
    A.det.natDegree ≤ Fintype.card J*d ∧
    A.det.coeff (Fintype.card J*d) = (Matrix.of fun i j => (A i j).coeff d).det := by
  classical
  constructor
  · rw [Matrix.det_apply]
    apply natDegree_sum_le_of_forall_le
    intro s _
    rcases Int.units_eq_one_or (Equiv.Perm.sign s) with e|e <;>
      simp only [e,one_smul,Units.neg_smul,natDegree_neg] <;>
      exact (natDegree_prod_le _ _).trans (by simpa using
        (Finset.sum_le_sum (s := Finset.univ) fun i _ => h (s i) i))
  · rw [Matrix.det_apply,Matrix.det_apply,finset_sum_coeff]
    apply Finset.sum_congr rfl
    intro s _
    rw [coeff_smul]
    congr 1
    exact coeff_prod_of_natDegree_le Finset.univ _ d fun i _ => h (s i) i

/-- Cleared rational matrix L/T. Multiplication by Z removes each
    denominator. Boundedness forces L/T to be regular at base infinity. -/
structure NormData (K J : Type*) [Field K] [Fintype J] [DecidableEq J] where
  numerator : Mat K J
  pole : Mat K J
  regularPart : Mat K J
  denom : K[X]
  denom_ne : denom ≠ 0
  det_ne : pole.det ≠ 0
  regular : Bounded regularPart denom.natDegree
  clear : denom • numerator = pole * regularPart

def NormData.eliminant (D : NormData K J) (e : K) :=
  (D.numerator - (C e * X) • D.pole).det

/-- After clearing the norm identity, its highest coefficient at infinity
    is a nonzero scalar determinant, even for coincident projected nodes. -/
theorem NormData.eliminant_degree (D : NormData K J) {e : K} (he : e ≠ 0) :
    D.eliminant e ≠ 0 ∧ (D.eliminant e).natDegree = Fintype.card J + D.pole.det.natDegree := by
  classical
  let s := D.denom
  let t := C e * X * s
  let B := D.regularPart - t • (1 : Mat K J)
  have tn : t ≠ 0 := mul_ne_zero (mul_ne_zero (C_ne_zero.mpr he) X_ne_zero) D.denom_ne
  have dt : t.natDegree = s.natDegree+1 := by
    rw [show t = C e * X * s from rfl,natDegree_mul (mul_ne_zero (C_ne_zero.mpr he) X_ne_zero) D.denom_ne,
      natDegree_C_mul he,natDegree_X,Nat.add_comm]
  have bh : Bounded B t.natDegree := by
    intro i j
    change (D.regularPart i j - t * (1 : Mat K J) i j).natDegree ≤ _
    apply (natDegree_sub_le _ _).trans (max_le _ _)
    · rw [dt]; exact (D.regular i j).trans (Nat.le_succ _)
    · by_cases h : i=j <;> simp [Matrix.one_apply,h]
  have top : (Matrix.of fun i j => (B i j).coeff t.natDegree) =
      (-t.leadingCoeff) • (1 : Matrix J J K) := by
    ext i j
    have low : (D.regularPart i j).coeff t.natDegree = 0 :=
      coeff_eq_zero_of_natDegree_lt (dt ▸ Nat.lt_succ_of_le (D.regular i j))
    by_cases q : i=j
    · subst j; simp [B,Matrix.one_apply,coeff_sub,low]
    · simp [B,Matrix.one_apply,q,coeff_sub,low]
  have dettop := det_top bh
  rw [top, Matrix.det_smul,Matrix.det_one,mul_one] at dettop
  have coeffn : B.det.coeff (Fintype.card J * t.natDegree) ≠ 0 := dettop.2 ▸
    pow_ne_zero _ (neg_ne_zero.mpr (leadingCoeff_ne_zero.mpr tn))
  have bn : B.det ≠ 0 := by intro z; simp [z] at coeffn
  have db := le_antisymm dettop.1 (le_natDegree_of_ne_zero coeffn)
  have clear : s • (D.numerator-(C e*X) • D.pole) = D.pole * B := by
    rw [smul_sub,D.clear,Matrix.mul_sub,Matrix.mul_smul,Matrix.mul_one,smul_smul]
    congr 1
    rw [mul_comm s]
  have deteq := congrArg Matrix.det clear
  rw [Matrix.det_smul,Matrix.det_mul] at deteq
  change s^Fintype.card J * D.eliminant e = D.pole.det*B.det at deteq
  have en : D.eliminant e ≠ 0 := by
    intro z
    exact mul_ne_zero D.det_ne bn (by simpa [z] using deteq.symm)
  refine ⟨en,?_⟩
  have deg := congrArg natDegree deteq
  rw [natDegree_mul (pow_ne_zero _ D.denom_ne) en,natDegree_pow,natDegree_mul D.det_ne bn,db,dt] at deg
  simp only [Nat.mul_add,Nat.mul_one] at deg
  change Fintype.card J * s.natDegree + (D.eliminant e).natDegree =
    D.pole.det.natDegree + (Fintype.card J * s.natDegree + Fintype.card J) at deg
  omega

/-- Combining independent block algebras multiplies the degree of each
    pole determinant by the dimension of the other algebra. -/
def NormData.tensor (A : NormData K J) (B : NormData K H) : NormData K (J × H) where
  numerator := A.numerator ⊗ₖ B.numerator
  pole := A.pole ⊗ₖ B.pole
  regularPart := A.regularPart ⊗ₖ B.regularPart
  denom := A.denom*B.denom
  denom_ne := mul_ne_zero A.denom_ne B.denom_ne
  det_ne := by rw [Matrix.det_kronecker]; exact mul_ne_zero (pow_ne_zero _ A.det_ne) (pow_ne_zero _ B.det_ne)
  regular := fun i j => by
    rw [natDegree_mul A.denom_ne B.denom_ne]
    exact natDegree_mul_le.trans (Nat.add_le_add (A.regular i.1 j.1) (B.regular i.2 j.2))
  clear := by
    rw [← Matrix.mul_kronecker_mul,← A.clear,← B.clear]
    ext
    simp [Matrix.kronecker,Matrix.kroneckerMap, mul_mul_mul_comm]

theorem NormData.tensor_poles (A : NormData K J) (B : NormData K H) :
    (A.tensor B).pole.det.natDegree =
      Fintype.card H*A.pole.det.natDegree + Fintype.card J*B.pole.det.natDegree := by
  change (A.pole ⊗ₖ B.pole).det.natDegree = _
  rw [Matrix.det_kronecker,natDegree_mul (pow_ne_zero _ A.det_ne) (pow_ne_zero _ B.det_ne),
    natDegree_pow,natDegree_pow]

#print axioms NormData.eliminant_degree

end
end WTensor.BinaryCover
