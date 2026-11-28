import BinaryCover
import Mathlib.LinearAlgebra.Matrix.Nondegenerate
import Mathlib.LinearAlgebra.FreeModule.Norm

open scoped BigOperators Polynomial
open Polynomial Matrix

namespace WTensor.BinaryCover
noncomputable section
variable {K : Type*} [Field K] {J : Type*} [Fintype J] [DecidableEq J]

/-- Length over the ground field of a full-rank polynomial matrix cokernel.
    The quotient algebra of a fiber product may have zero divisors. The
    proof uses Smith invariants of the module map over K[t]. -/
theorem polynomial_cokernel_dimension (A : Mat K J) (ha : A.det ≠ 0) :
    Module.finrank K ((J → K[X]) ⧸ LinearMap.range A.mulVecLin) = A.det.natDegree := by
  classical
  let N := LinearMap.range A.mulVecLin
  let b := Pi.basisFun K[X] J
  have inj : Function.Injective A.mulVecLin :=
    (injective_iff_map_eq_zero _).mpr fun v h => Matrix.eq_zero_of_mulVec_eq_zero ha h
  let e : (J → K[X]) ≃ₗ[K[X]] N := LinearEquiv.ofInjective A.mulVecLin inj
  have full := e.symm.finrank_eq
  let s := N.smithNormalFormCoeffs b full
  let top := N.smithNormalFormTopBasis b full
  let bot := N.smithNormalFormBotBasis b full
  let e' := top.equiv bot (Equiv.refl J)
  let f := N.subtype.comp (e' : (J → K[X]) →ₗ[K[X]] N)
  have diag : LinearMap.toMatrix top top f = Matrix.diagonal s := by
    ext i j
    have fj : f (top j) = s j • top j := by
      change (↑(top.equiv bot (Equiv.refl _) (top j)) : J → K[X]) = _
      rw [Basis.equiv_apply,Equiv.refl_apply]
      exact N.smithNormalFormBotBasis_def b full j
    rw [LinearMap.toMatrix_apply,fj,LinearEquiv.map_smul,Basis.repr_self,Finsupp.smul_single,
      smul_eq_mul,mul_one]
    by_cases h : i=j
    · simp [h]
    · rw [Matrix.diagonal_apply_ne _ h,Finsupp.single_eq_of_ne (Ne.symm h)]
  have assoc : Associated A.det (∏ i, s i) := by
    have h := LinearMap.associated_det_comp_equiv N.subtype e e'
    change Associated (LinearMap.det A.mulVecLin) (LinearMap.det f) at h
    have detA : LinearMap.det A.mulVecLin = A.det := LinearMap.det_toLin' A
    have detF : LinearMap.det f = ∏ i, s i := by
      rw [← LinearMap.det_toMatrix top f,diag,Matrix.det_diagonal]
    rwa [detA,detF] at h
  have sn (i : J) : s i ≠ 0 := N.smithNormalFormCoeffs_ne_zero b full i
  letI finite (i : J) : Module.Finite K (K[X] ⧸ Ideal.span ({s i} : Set K[X])) :=
    (AdjoinRoot.powerBasis (sn i)).finite
  rw [natDegree_eq_of_degree_eq (degree_eq_degree_of_associated assoc),
    natDegree_prod _ _ fun i _ => sn i]
  have h := Submodule.finrank_quotient_eq_sum K b full
  change Module.finrank K ((J → K[X]) ⧸ N) = _
  rw [h]
  apply Finset.sum_congr rfl
  intro i _
  exact (AdjoinRoot.powerBasis (sn i)).finrank

/-- The principal ideal quotient is allowed to come from a reducible
    finite free algebra. A nonzero multiplication determinant suffices. -/
theorem algebra_fiber_length {S : Type*} [CommRing S] [Algebra K S] [Algebra K[X] S]
    [IsScalarTower K K[X] S] (b : Basis J K[X] S) (w : S)
    (hn : (Algebra.leftMulMatrix b w).det ≠ 0) :
    Module.finrank K (S ⧸ Ideal.span ({w} : Set S)) = (Algebra.leftMulMatrix b w).det.natDegree := by
  classical
  let A := Algebra.leftMulMatrix b w
  let I := Ideal.span ({w} : Set S)
  let π := (Ideal.Quotient.mkₐ K[X] I).toLinearMap.comp b.equivFun.symm.toLinearMap
  have sur : Function.Surjective π :=
    (Ideal.Quotient.mkₐ_surjective K[X] I).comp b.equivFun.symm.surjective
  have mulrepr (x : S) : A.mulVec (b.equivFun x) = b.equivFun (w*x) :=
    Algebra.leftMulMatrix_mulVec_repr b w x
  have ker : LinearMap.ker π = LinearMap.range A.mulVecLin := by
    ext y
    change Ideal.Quotient.mk I (b.equivFun.symm y) = 0 ↔ ∃ v, A.mulVec v=y
    rw [Ideal.Quotient.eq_zero_iff_mem,show I=Ideal.span ({w} : Set S) from rfl,
      Ideal.mem_span_singleton]
    constructor
    · rintro ⟨x,hx⟩
      refine ⟨b.equivFun x,?_⟩
      rw [mulrepr,← hx,LinearEquiv.apply_symm_apply]
    · rintro ⟨v,rfl⟩
      refine ⟨b.equivFun.symm v,?_⟩
      apply b.equivFun.injective
      simpa only [LinearEquiv.apply_symm_apply] using mulrepr (b.equivFun.symm v)
  have quo := (π.quotKerEquivOfSurjective sur).restrictScalars K
  have eq := quo.finrank_eq.symm
  rw [ker] at eq
  exact eq.trans (polynomial_cokernel_dimension A hn)

/-- Dimension of the quotient of the monomial-coordinate module by the
    simultaneous final equation. Every solution is counted with its length. -/
theorem pencil_cokernel_dimension (ps : List (Pencil K)) {e : K} (he : e ≠ 0) :
    let M := (family ps).numerator - (C e*X) • (family ps).pole
    Module.finrank K ((Fiber ps → K[X]) ⧸ LinearMap.range M.mulVecLin) =
      dimension ps + (ps.map (fun p => p.excess*(dimension ps/p.dim))).sum := by
  let h := projected_norm_degree ps he
  exact (polynomial_cokernel_dimension _ h.1).trans h.2

#print axioms algebra_fiber_length
#print axioms polynomial_cokernel_dimension
#print axioms pencil_cokernel_dimension

end
end WTensor.BinaryCover
