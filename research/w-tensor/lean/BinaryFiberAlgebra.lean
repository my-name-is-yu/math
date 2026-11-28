import BinaryFiber
import Mathlib.LinearAlgebra.TensorProduct.Basis

open scoped BigOperators Polynomial Kronecker TensorProduct
open Polynomial Matrix

universe u
namespace WTensor.BinaryCover
noncomputable section
variable {K : Type u} [Field K]

def Pencil.terms (p : Pencil K) : K[X][X] := ∑ j, C (p.a j) * X^j.val
def Pencil.equation (p : Pencil K) : K[X][X] := X^p.dim - p.terms

theorem Pencil.terms_le (p : Pencil K) : p.terms.natDegree ≤ p.n := by
  apply natDegree_sum_le_of_forall_le
  intro i _
  exact (natDegree_C_mul_le _ _).trans (by simp; omega)

theorem Pencil.equation_degree (p : Pencil K) : p.equation.natDegree = p.dim := by
  unfold equation
  rw [natDegree_sub_eq_left_of_natDegree_lt]
  · simp
  · simpa [dim] using Nat.lt_succ_of_le p.terms_le

theorem Pencil.equation_monic (p : Pencil K) : p.equation.Monic := by
  change (X^p.dim + -p.terms : K[X][X]).Monic
  apply (monic_X_pow _).add_of_left
  rw [degree_neg,degree_X_pow]
  exact degree_le_natDegree.trans_lt (by exact_mod_cast (Nat.lt_succ_of_le p.terms_le))

def Pencil.basis (p : Pencil K) : Basis (Fin p.dim) K[X] (AdjoinRoot p.equation) :=
  (AdjoinRoot.powerBasis' p.equation_monic).basis.reindex (finCongr p.equation_degree)

theorem Pencil.basis_pow (p : Pencil K) (j : Fin p.dim) :
    p.basis j = AdjoinRoot.root p.equation ^ j.val := by
  rw [basis,Basis.reindex_apply, PowerBasis.basis_eq_pow]
  rfl

theorem Pencil.root_power (p : Pencil K) :
    AdjoinRoot.root p.equation ^ p.dim = ∑ i, p.a i • p.basis i := by
  have he := AdjoinRoot.mk_self (f := p.equation)
  change AdjoinRoot.mk p.equation (X^p.dim - p.terms) = 0 at he
  rw [map_sub,sub_eq_zero] at he
  rw [map_pow,AdjoinRoot.mk_X] at he
  rw [he,terms,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_mul,map_pow,AdjoinRoot.mk_X,p.basis_pow,Algebra.smul_def]
  rfl

theorem Pencil.leftMul_shift (p : Pencil K) :
    Algebra.leftMulMatrix p.basis (AdjoinRoot.root p.equation) = shift p.a := by
  apply Matrix.ext
  intro i j
  rw [Algebra.leftMulMatrix_eq_repr_mul,p.basis_pow,← pow_succ']
  refine Fin.lastCases ?_ (fun j => ?_) j
  · change p.basis.repr (AdjoinRoot.root p.equation ^ p.dim) i = _
    rw [p.root_power]
    simp [shift,Basis.repr_self,Finsupp.single_apply,eq_comm]
  · change p.basis.repr (AdjoinRoot.root p.equation ^ j.succ.val) i = _
    rw [← p.basis_pow]
    simp [shift,Basis.repr_self,Finsupp.single_apply,eq_comm]

/-- Coordinates on the fiber product are assembled over K[t]. The two
    elements will cut out the final equation ell - epsilon*t*pole. -/
structure FiberRing (K : Type u) [Field K] (J : Type*) where
  carrier : Type u
  [ring : CommRing carrier]
  [ground : Algebra K carrier]
  [base : Algebra K[X] carrier]
  [tower : IsScalarTower K K[X] carrier]
  basis : Basis J K[X] carrier
  ell : carrier
  pole : carrier

attribute [instance] FiberRing.ring FiberRing.ground FiberRing.base FiberRing.tower

def Pencil.localRing (p : Pencil K) : FiberRing K (Fin p.dim) where
  carrier := AdjoinRoot p.equation
  basis := p.basis
  ell := ∑ j, (C (p.L j) : K[X]) • AdjoinRoot.root p.equation ^ j.val
  pole := AdjoinRoot.root p.equation ^ p.excess

def FiberRing.join {J H : Type*} (A : FiberRing K J) (B : FiberRing K H) :
    FiberRing K (J × H) where
  carrier := A.carrier ⊗[K[X]] B.carrier
  basis := A.basis.tensorProduct B.basis
  ell := A.ell ⊗ₜ[K[X]] B.ell
  pole := A.pole ⊗ₜ[K[X]] B.pole

def coordinateRing : (ps : List (Pencil K)) → FiberRing K (Fiber ps)
  | [] => {
      carrier := K[X]
      basis := Basis.singleton Unit K[X]
      ell := 1
      pole := 1 }
  | p::ps => p.localRing.join (coordinateRing ps)

theorem leftMul_tmul {J H : Type*} [Fintype J] [DecidableEq J] [Fintype H] [DecidableEq H]
    (A : FiberRing K J) (B : FiberRing K H) (x : A.carrier) (y : B.carrier) :
    Algebra.leftMulMatrix (A.basis.tensorProduct B.basis) (x ⊗ₜ[K[X]] y) =
      Algebra.leftMulMatrix A.basis x ⊗ₖ Algebra.leftMulMatrix B.basis y := by
  apply Matrix.ext
  rintro ⟨i,i'⟩ ⟨j,j'⟩
  simp [Algebra.leftMulMatrix_eq_repr_mul,Basis.tensorProduct_apply',
    Algebra.TensorProduct.tmul_mul_tmul,Basis.tensorProduct_repr_tmul_apply,Matrix.kronecker,
    Matrix.kroneckerMap,mul_comm]

theorem coordinate_matrices (ps : List (Pencil K)) :
    Algebra.leftMulMatrix (coordinateRing ps).basis (coordinateRing ps).ell = (family ps).numerator ∧
    Algebra.leftMulMatrix (coordinateRing ps).basis (coordinateRing ps).pole = (family ps).pole := by
  induction ps with
  | nil => constructor <;> apply map_one
  | cons p ps ih =>
    have l : Algebra.leftMulMatrix p.localRing.basis p.localRing.ell = p.block.numerator := by
      change Algebra.leftMulMatrix p.basis (∑ j, C (p.L j) • AdjoinRoot.root p.equation ^ j.val) = _
      simp only [map_sum,map_smul,map_pow,p.leftMul_shift]
      rfl
    have k : Algebra.leftMulMatrix p.localRing.basis p.localRing.pole = p.block.pole := by
      change Algebra.leftMulMatrix p.basis (AdjoinRoot.root p.equation^p.excess) = _
      rw [map_pow,p.leftMul_shift]
      rfl
    constructor
    · exact (leftMul_tmul p.localRing (coordinateRing ps) _ _).trans (congrArg₂ _ l ih.1)
    · exact (leftMul_tmul p.localRing (coordinateRing ps) _ _).trans (congrArg₂ _ k ih.2)

def finalEquation (ps : List (Pencil K)) (e : K) : (coordinateRing ps).carrier :=
  (coordinateRing ps).ell - (C e * X) • (coordinateRing ps).pole

/-- Length of the actual coordinate algebra with the pencil equations and
    the common final equation imposed, over any field and with repeated blocks. -/
theorem fiber_length (ps : List (Pencil K)) {e : K} (he : e ≠ 0) :
    Module.finrank K ((coordinateRing ps).carrier ⧸ Ideal.span ({finalEquation ps e} : Set _)) =
      dimension ps + (ps.map (fun p => p.excess*(dimension ps/p.dim))).sum := by
  let h := projected_norm_degree ps he
  have m := coordinate_matrices ps
  have de : (Algebra.leftMulMatrix (coordinateRing ps).basis (finalEquation ps e)).det =
      (family ps).eliminant e := by rw [finalEquation,map_sub,map_smul,m.1,m.2];rfl
  exact (algebra_fiber_length _ _ (de ▸ h.1)).trans (de ▸ h.2)

#print axioms fiber_length

end
end WTensor.BinaryCover
