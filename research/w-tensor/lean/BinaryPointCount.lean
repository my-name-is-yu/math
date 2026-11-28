import BinaryReduced
import Mathlib.RingTheory.Artinian.Module

open scoped BigOperators Polynomial
open Polynomial Matrix

universe u
namespace WTensor.BinaryCover
noncomputable section
open scoped Classical
variable {K : Type u} [Field K] [IsAlgClosed K]
variable {A : Type u} [CommRing A] [Algebra K A] [FiniteDimensional K A]

private def residueEquiv (m : Ideal A) [m.IsMaximal] : K ≃ₐ[K] A ⧸ m := by
  letI : Field (A ⧸ m) := Ideal.Quotient.field m
  exact AlgEquiv.ofBijective (Algebra.ofId K _) IsAlgClosed.algebraMap_bijective_of_isIntegral

/-- Dimension counts distinct points over an algebraically closed field
    when the finite coordinate algebra is reduced. This explicitly produces
    the simultaneous evaluations making the whole algebra a power of K. -/
theorem split_reduced_algebra [IsReduced A] :
    Nonempty (A ≃ₐ[K] (Fin (Module.finrank K A) → K)) := by
  classical
  letI : IsArtinianRing A := IsArtinianRing.of_finite K A
  let I := MaximalSpectrum A
  letI : Fintype I := Fintype.ofFinite _
  let f (m : I) := (residueEquiv (K := K) m.asIdeal).symm.toAlgHom.comp (Ideal.Quotient.mkₐ K m.asIdeal)
  let F := Pi.algHom K (fun _ : I => K) f
  have factor : F.toRingHom = (RingEquiv.piCongrRight (fun m : I =>
      (residueEquiv (K := K) m.asIdeal).symm.toRingEquiv)).toRingHom.comp (IsArtinianRing.equivPi A).toRingHom := by
    ext x m
    rfl
  have bij : Function.Bijective F := by
    change Function.Bijective F.toRingHom
    rw [factor]
    exact (RingEquiv.piCongrRight (fun m : I => (residueEquiv (K := K) m.asIdeal).symm.toRingEquiv)).bijective.comp (IsArtinianRing.equivPi A).bijective
  let e := AlgEquiv.ofBijective F bij
  have card : Fintype.card I=Module.finrank K A := by simpa using e.toLinearEquiv.finrank_eq.symm
  let reindex := Fintype.equivFinOfCardEq card
  let changeIndex : (I → K) ≃ₐ[K] (Fin (Module.finrank K A) → K) :=
    { Equiv.arrowCongr reindex (Equiv.refl K) with
      map_mul' := fun _ _ => rfl
      map_add' := fun _ _ => rfl
      commutes' := fun _ => rfl }
  exact ⟨e.trans changeIndex⟩

/-- A matrix of differences annihilates x-φ(x). Its determinant specializes
    to a unit at φ. The adjugate therefore supplies a global annihilator of
    the difference of any element from its value at φ. -/
theorem reduced_of_point_matrices {V : Type*} [Fintype V] [DecidableEq V]
    (x : V → A) (gen : Algebra.adjoin K (Set.range x)=⊤)
    (regular : ∀ φ : A →ₐ[K] K, ∃ M : Matrix V V A,
       M.mulVec (fun i => x i-algebraMap K A (φ (x i)))=0 ∧ φ M.det ≠ 0) : IsReduced A := by
  classical
  constructor
  intro a nilp
  by_contra an
  let ann := (Submodule.span A ({a} : Set A)).annihilator
  have proper : ann ≠ ⊤ := by
    intro eq
    have m : (1 : A) ∈ ann := eq ▸ Submodule.mem_top
    have h := (Submodule.mem_annihilator_span_singleton a 1).mp m
    exact an (by simpa using h)
  obtain ⟨m,hm,le⟩ := Ideal.exists_le_maximal ann proper
  letI : m.IsMaximal := hm
  let φ := (residueEquiv (K := K) m).symm.toAlgHom.comp (Ideal.Quotient.mkₐ K m)
  obtain ⟨M,zero,atφ⟩ := regular φ
  let D := M.det
  have dx (i : V) : D*x i=D*algebraMap K A (φ (x i)) := by
    have h := congrArg M.adjugate.mulVec zero
    rw [Matrix.mulVec_zero,Matrix.mulVec_mulVec,Matrix.adjugate_mul,Matrix.smul_mulVec_assoc,
      Matrix.one_mulVec] at h
    simpa only [Pi.smul_apply,smul_eq_mul,mul_sub,Pi.zero_apply,sub_eq_zero,D] using congrFun h i
  have all (b : A) : D*b = D*(algebraMap K A (φ b)) := by
    have hb : b ∈ Algebra.adjoin K (Set.range x) := gen ▸ Algebra.mem_top
    induction hb using Algebra.adjoin_induction with
    | mem y hy => obtain ⟨i,rfl⟩ := hy;exact dx i
    | algebraMap k => rw [φ.commutes];rfl
    | add b c _ _ hb hc => rw [map_add,map_add,mul_add,mul_add,hb,hc]
    | mul b c _ _ hb hc =>
      rw [map_mul,map_mul,← mul_assoc,hb,mul_right_comm D _ c,hc];ring
  have hD : D*a=0 := by simpa [(nilp.map φ).eq_zero] using all a
  have dm := le ((Submodule.mem_annihilator_span_singleton a D).mpr hD)
  have z : Ideal.Quotient.mk m D=0 := Ideal.Quotient.eq_zero_iff_mem.mpr dm
  apply atφ
  change (residueEquiv (K := K) m).symm (Ideal.Quotient.mk m D)=0
  rw [z,map_zero]

#print axioms split_reduced_algebra
#print axioms reduced_of_point_matrices
end
end WTensor.BinaryCover
