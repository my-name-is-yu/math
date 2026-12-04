import PermanentMinor
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Ring.GeomSum

noncomputable section
namespace PermanentMod
open Polynomial Finset Matrix
variable {N : ℕ} {R : Type*} [CommRing R]

def linearMatrix (A : Square N R) : Square N (Polynomial R) :=
  of fun i j => C ((1 : Square N R) i j) + C (A i j)*X

theorem top_permanent (A : Square N R) :
    (linearMatrix A).permanent.coeff N = A.permanent := by
  classical
  simp only [Matrix.permanent,finsetSum_coeff]
  apply sum_congr rfl; intro σ _
  have h := coeff_prod_of_natDegree_le (univ : Finset (Fin N)) (fun i => linearMatrix A (σ i) i) 1
    (fun i _ => natDegree_add_le_of_degree_le (by simp) (by
      apply (natDegree_mul_le ..).trans
      simp; split <;> omega))
  simpa [linearMatrix] using h

abbrev Trunc (R : Type*) [CommRing R] (N : ℕ) := AdjoinRoot ((X : Polynomial R)^(N+1))

def reduce (N : ℕ) := AdjoinRoot.mk ((X : Polynomial R)^(N+1))
def variableZ (N : ℕ) : Trunc R N := reduce N X
theorem z_nil : (variableZ N : Trunc R N)^(N+1)=0 := by
  rw [variableZ,←map_pow]; exact AdjoinRoot.mk_self

def top (p : Trunc R N) : R :=
  (AdjoinRoot.modByMonicHom (monic_X_pow (N+1)) p).coeff N

theorem top_reduce (p : Polynomial R) : top (reduce N p) = p.coeff N := by
  rw [top,reduce,AdjoinRoot.modByMonicHom_mk,modByMonic_eq_sub_mul_div]
  simp [coeff_X_pow_mul']

def finiteInverse (A : Square N R) (z : R) : Square N R :=
  ∑ i ∈ range (N+1), (-(z • A))^i

theorem inverse_ok (A : Square N R) {z : R} (hz : z^(N+1)=0) :
    (1+z • A)*finiteInverse A z=1 := by
  have nil : (-(z • A))^(N+1)=0 := by rw [neg_pow,_root_.smul_pow,hz,zero_smul,mul_zero]
  simpa [finiteInverse,nil] using mul_neg_geom_sum (-(z • A)) (N+1)

def constantMatrix (A : Square N R) : Square N (Trunc R N) :=
  A.map (AdjoinRoot.of ((X : Polynomial R)^(N+1)))

theorem reduced_matrix (A : Square N R) :
    (linearMatrix A).map (reduce N) = 1 + (variableZ N : Trunc R N) • constantMatrix A := by
  ext i j
  change reduce N (C ((1 : Square N R) i j) + C (A i j)*X) = (1 : Square N (Trunc R N)) i j + variableZ N * _
  rw [map_add,map_mul,mul_comm]
  congr 1
  · by_cases h : i=j <;> simp [Matrix.one_apply,h,reduce]

theorem top_truncated_permanent (A : Square N R) :
    top ((1+(variableZ N : Trunc R N) • constantMatrix A).permanent) = A.permanent := by
  rw [← reduced_matrix]
  have h : ((linearMatrix A).map (reduce N)).permanent = reduce N (linearMatrix A).permanent := by
    simp [Matrix.permanent]
  rw [h,top_reduce,top_permanent]

end PermanentMod
