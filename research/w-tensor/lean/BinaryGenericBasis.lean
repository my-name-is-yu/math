import BinaryBox
import BinaryPresentation
open scoped BigOperators Polynomial TensorProduct
open Polynomial Matrix
universe u
namespace WTensor.BinaryCover
noncomputable section
open scoped Classical
variable {K A J : Type*} [Field K] [CommRing A] [Algebra K[X] A]
    [Fintype J] [DecidableEq J]
local notation "F" => RatFunc K

/-- Multiplication matrices in the ambient fiber product extend coefficientwise
    to the rational base field, with the same ordered monomial basis. -/
theorem generic_left_matrix (b : Basis J K[X] A) (x : A) :
    Algebra.leftMulMatrix (b.baseChange F) (1 ⊗ₜ[K[X]] x : F ⊗[K[X]] A)=
    (algebraMap K[X] F).mapMatrix (Algebra.leftMulMatrix b x) := by
  ext i j
  simp [Algebra.leftMulMatrix_eq_repr_mul,Basis.baseChange_apply,Algebra.TensorProduct.tmul_mul_tmul,
    Algebra.smul_def]

/-- The normalized inverse companion is regular at infinity. Its element in
    the generic algebra is obtained by applying the inverse matrix to 1. -/
theorem generic_inverse (b : Basis J K[X] A) (x : A) (v : Matrix J J K[X]) (s : K[X])
    (ns : s≠0) (bound : Bounded v s.natDegree)
    (id : Algebra.leftMulMatrix b x * v=s • 1) :
    ∃ y : F ⊗[K[X]] A, (1 ⊗ₜ[K[X]] x)*y=1 ∧ boundedMultiplier (b.baseChange F) y := by
  classical
  let f := algebraMap K[X] F
  let B := b.baseChange F
  let X := (1 ⊗ₜ[K[X]] x : F ⊗[K[X]] A)
  let M := Algebra.leftMulMatrix B X
  let V := (f s)⁻¹ • f.mapMatrix v
  have fs : f s≠0 := by simpa [f] using (IsFractionRing.injective K[X] F).ne ns
  have clear : M* f.mapMatrix v=(f s) • 1 := by
    rw [show M=f.mapMatrix (Algebra.leftMulMatrix b x) from generic_left_matrix b x,← map_mul,id]
    ext i j
    by_cases h : i=j <;> simp [RingHom.mapMatrix_apply,Matrix.map_apply,Matrix.one_apply,h]
  have mv : M*V=1 := by rw [show V=_ from rfl,Matrix.mul_smul,clear,smul_smul,inv_mul_cancel₀ fs,one_smul]
  let y := B.equivFun.symm (V.mulVec (B.equivFun 1))
  have un : X*y=1 := by
    apply B.equivFun.injective
    funext i
    have h := congrFun (Algebra.leftMulMatrix_mulVec_repr B X y) i
    change M.mulVec (B.equivFun y) i=B.equivFun (X*y) i at h
    rw [show B.equivFun y=V.mulVec (B.equivFun 1) from B.equivFun.apply_symm_apply _,Matrix.mulVec_mulVec,mv,Matrix.one_mulVec] at h
    exact h.symm
  refine ⟨y,un,?_⟩
  have my : M*Algebra.leftMulMatrix B y=1 := by change _*_=1;rw [show M=Algebra.leftMulMatrix B X from rfl,← map_mul,un,map_one]
  have eq : Algebra.leftMulMatrix B y=V := by
    calc
      _ = V*(M*Algebra.leftMulMatrix B y) := by rw [← Matrix.mul_assoc,Matrix.mul_eq_one_comm.mp mv,Matrix.one_mul]
      _ = V := by rw [my,Matrix.mul_one]
  intro i j
  rw [eq]
  simpa only [V,Matrix.smul_apply,smul_eq_mul,RingHom.mapMatrix_apply,Matrix.map_apply,
    div_eq_mul_inv,mul_comm] using regular_fraction ns (bound i j)

/-- The local binary blocks used in the actual pencil family satisfy the
    inverse-coordinate hypothesis of the degree rectangle theorem. -/
theorem pencil_inverse_regular (p : Pencil K) :
    ∃ y : F ⊗[K[X]] AdjoinRoot p.equation,
      (1 ⊗ₜ[K[X]] AdjoinRoot.root p.equation)*y=1 ∧ boundedMultiplier (p.basis.baseChange F) y := by
  apply generic_inverse p.basis _ (invNum p.a) (p.a 0)
  · intro z;have h := p.varying;rw [z,natDegree_zero] at h;omega
  · rw [p.varying];exact invNum_bound p.a p.affine
  · rw [p.leftMul_shift];exact shift_clear p.a

#print axioms generic_left_matrix
#print axioms generic_inverse
#print axioms pencil_inverse_regular
end
end WTensor.BinaryCover
