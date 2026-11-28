import BinaryWeightKernel
open scoped BigOperators Polynomial
open Polynomial Matrix
universe u
namespace WTensor.BinaryCover
noncomputable section
open scoped Classical
variable {K : Type u} [Field K]
variable {A : Type u} [CommRing A] [Algebra K A] [Algebra K[X] A] [IsScalarTower K K[X] A]
variable {J E S : Type*} [Fintype J] [DecidableEq J] [Fintype E] [Fintype S]

/-- A polynomial numerator for each test, valid even when several point
    tuples project to a common root of the determinant. -/
def adjugateTest (b : Basis J K[X] A) (D : A) (row : J → K[X]) : A →ₗ[K[X]] K[X] :=
  (∑ j, row j • LinearMap.proj j).comp
    ((Algebra.leftMulMatrix b D).adjugate.mulVecLin.comp b.equivFun.toLinearMap)

private theorem on_multiple (b : Basis J K[X] A) (D : A) (row : J → K[X]) (y : A) :
    adjugateTest b D row (D*y) =
      (Algebra.leftMulMatrix b D).det * ∑ j,row j*b.equivFun y j := by
  let M := Algebra.leftMulMatrix b D
  have eq : b.equivFun (D*y)=M.mulVec (b.equivFun y) := (Algebra.leftMulMatrix_mulVec_repr b D y).symm
  change (∑ j,row j • LinearMap.proj j : (J → K[X]) →ₗ[K[X]] K[X]) (M.adjugate.mulVec (b.equivFun (D*y)))=_
  rw [eq,Matrix.mulVec_mulVec,Matrix.adjugate_mul,Matrix.smul_mulVec_assoc,Matrix.one_mulVec]
  simp [M,LinearMap.sum_apply,Finset.mul_sum,smul_eq_mul,mul_left_comm]

/-- A finite test for a single set of weights on a given split cut. Atoms
    never have to be separated by the base coordinate. Each numerator may be
    supplied modulo the determinant; this also permits improper responses. -/
theorem weights_of_adjugate (b : Basis J K[X] A) (D : A) (row : J → K[X])
    (split : (A ⧸ Ideal.span ({D} : Set A)) ≃ₐ[K] (S → K)) (tests : E → A) (target : E → K)
    (num : E → K[X])
    (congruent : ∀ j, (Algebra.leftMulMatrix b D).det ∣ adjugateTest b D row (tests j)-num j)
    (proper : ∀ j, (num j).degree < (Algebra.leftMulMatrix b D).det.degree)
    (den : (Algebra.leftMulMatrix b D).det.eval 0 ≠ 0)
    (atZero : ∀ j,(num j).eval 0 = target j * (Algebra.leftMulMatrix b D).det.eval 0) :
    ∃ w : S → K, ∀ j, target j=∑ s,w s*split (Ideal.Quotient.mk _ (tests j)) s := by
  classical
  let I := Ideal.span ({D} : Set A)
  let π := Ideal.Quotient.mkₐ K I
  let det := (Algebra.leftMulMatrix b D).det
  let T := adjugateTest b D row
  apply (common_weights_iff split (fun j => π (tests j)) target).mpr
  intro a hz
  let P := ∑ j,a j • tests j
  have zp : π P=0 := by simpa only [P,map_sum,map_smul] using hz
  obtain ⟨y,hy⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp zp)
  let N := ∑ j,C (a j)*num j
  have rankEq : T P=∑ j,C (a j)*T (tests j) := by
    change T (∑ j,a j • tests j)=_
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro j _
    have h : a j • tests j = (C (a j) : K[X]) • tests j :=
      (IsScalarTower.algebraMap_smul K[X] (a j) (tests j)).symm
    rw [h,map_smul];rfl
  have dT : det ∣ T P := by rw [hy];exact ⟨_,on_multiple b D row y⟩
  have dDiff : det ∣ T P-N := by
    rw [rankEq,show N = _ from rfl,← Finset.sum_sub_distrib]
    apply Finset.dvd_sum
    intro j _
    rw [← mul_sub]
    exact dvd_mul_of_dvd_right (congruent j) _
  have dN : det ∣ N := by simpa using dvd_sub dT dDiff
  have small : N.degree < det.degree := by
    apply lt_of_le_of_lt (degree_sum_le Finset.univ (fun j => C (a j)*num j))
    rw [Finset.sup_lt_iff]
    · intro j _
      by_cases z : a j=0
      · simp only [z,map_zero,zero_mul,degree_zero]
        exact bot_lt_iff_ne_bot.mpr (degree_ne_bot.mpr fun h => den (by change det.eval 0=0;rw [h,eval_zero]))
      · rw [degree_C_mul z];exact proper j
    · exact bot_lt_iff_ne_bot.mpr (degree_ne_bot.mpr fun h => den (by change det.eval 0=0;rw [h,eval_zero]))
  have nz : N=0 := eq_zero_of_dvd_of_degree_lt dN small
  have h0 := congrArg (eval 0) nz
  change (∑ j,C (a j)*num j).eval 0=(0 : K[X]).eval 0 at h0
  simp only [eval_finset_sum,eval_mul,eval_C,atZero,eval_zero,← mul_assoc,← Finset.sum_mul] at h0
  exact (mul_eq_zero.mp h0).resolve_right den

#print axioms weights_of_adjugate
end
end WTensor.BinaryCover
