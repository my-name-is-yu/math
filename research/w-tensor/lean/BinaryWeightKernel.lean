import BinaryPresentation
import Mathlib.LinearAlgebra.Dual.Lemmas
open scoped BigOperators Polynomial
open Polynomial
universe u
namespace WTensor.BinaryCover
noncomputable section
open scoped Classical
variable {K : Type u} [Field K]

/-- One common weight system on the entire ordered support is equivalent to
    a single linear kernel inclusion for all linear combinations of tests. -/
theorem common_weights_iff {A : Type*} [CommRing A] [Algebra K A] {J S : Type*}
    [Fintype J] [Fintype S] (split : A ≃ₐ[K] (S → K)) (tests : J → A) (target : J → K) :
    (∃ w : S → K, ∀ j, target j=∑ s,w s*split (tests j) s) ↔
    ∀ a : J → K, (∑ j,a j • tests j)=0 → (∑ j,a j*target j)=0 := by
  classical
  let row (v : J → K) : (J → K) →ₗ[K] K :=
    ∑ j, v j • LinearMap.proj j
  have entry (v a : J → K) : row v a=∑ j,a j*v j := by
    simp [row,LinearMap.sum_apply,mul_comm]
  let E (s : S) := row (fun j => split (tests j) s)
  constructor
  · rintro ⟨w,hw⟩ a zero
    have vanish (s : S) := congrFun (congrArg split zero) s
    simp only [map_sum,map_smul,map_zero,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply] at vanish
    simp_rw [hw,Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro s _
    simpa [Finset.mul_sum,mul_left_comm,mul_assoc] using congrArg (w s * ·) (vanish s)
  · intro kernel
    have sub : (⨅ s, LinearMap.ker (E s)) ≤ LinearMap.ker (row target) := by
      intro a ha
      rw [LinearMap.mem_ker,entry]
      apply kernel a
      apply split.injective
      ext s
      have hs := (Submodule.mem_iInf _).mp ha s
      change row _ a = 0 at hs
      simpa [entry,map_sum,map_smul] using hs
    obtain ⟨w,rel⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp (mem_span_of_iInf_ker_le_ker sub)
    refine ⟨w,fun j => ?_⟩
    have eq := LinearMap.congr_fun rel (Pi.single j 1)
    simpa [E,LinearMap.sum_apply,entry,Pi.single_apply] using eq.symm

/-- Distinct projections in a split coordinate ring differ on some generator. -/
theorem split_separates {A : Type*} [CommRing A] [Algebra K A] {S V : Type*} [DecidableEq S]
    (split : A ≃ₐ[K] (S → K)) (z : V → A) (gen : Algebra.adjoin K (Set.range z)=⊤) :
    Function.Injective (fun s i => split (z i) s) := by
  classical
  intro s r h
  let ev (s : S) := (Pi.evalAlgHom K (fun _ : S => K) s).comp split.toAlgHom
  have eq : ev s=ev r := AlgHom.ext_of_adjoin_eq_top gen (by
    rintro _ ⟨i,rfl⟩
    exact congrFun h i)
  by_contra ne
  have d := DFunLike.congr_fun eq (split.symm (Pi.single s (1 : K)))
  change split (split.symm _) s=split (split.symm _) r at d
  simp [ne,Ne.symm ne] at d

#print axioms common_weights_iff
#print axioms split_separates
/-- The distinct evaluations of the actual algebra give ordered affine
    tuples with no dependence on a separating base parameter. -/
theorem normalized_distinct_tuples [IsAlgClosed K] [CharZero K] (bs : List (AffineBlock K))
    [Nonempty (Slots bs)] (free : BaseFree bs) :
    ∃ bad : Finset K, ∀ e ∉ bad, ∃ (t : Fin (cutSize bs) → K) (z : Fin (cutSize bs) → Slots bs → K),
      Function.Injective z ∧
      (∀ s i, (slotBlock bs i).g.eval (z s i)=t s*(slotBlock bs i).q.eval (z s i)) ∧
      (∀ s, (∏ i,(slotBlock bs i).L.eval (z s i))=e*t s*∏ i,(z s i)^(slotBlock bs i).δ) := by
  classical
  obtain ⟨bad,fibers⟩ := normalized_cut_points bs free
  refine ⟨bad,fun e he => ?_⟩
  obtain ⟨iso⟩ := fibers e he
  let ps := bs.map AffineBlock.pencil
  let ideal := Ideal.span ({finalEquation ps e} : Set _)
  let A := CutAlgebra bs e
  let f := Ideal.Quotient.mkₐ K[X] ideal
  let T := algebraMap K[X] A X
  let B := slotBlock bs
  obtain ⟨Z,hz,ell,po,gen⟩ := presentation_image bs f
  let ev (s : Fin (cutSize bs)) : A →ₐ[K] K := (Pi.evalAlgHom K _ s).comp iso.toAlgHom
  let z s i := ev s (Z i)
  let t s := ev s T
  have evalφ (s i) (h : K[X]) : ev s (aeval (Z i) h)=h.eval (z s i) := by
    simpa [z] using (aeval_algHom_apply (ev s) (Z i) h).symm
  have localEq (s i) : (B i).g.eval (z s i) = t s*(B i).q.eval (z s i) := by
    simpa only [map_mul,evalφ,t,T,B] using congrArg (ev s) (hz i)
  refine ⟨t,z,?_,localEq,?_⟩
  · let coord := fun i : Option (Slots bs) => i.elim T Z
    have generate : Algebra.adjoin K (Set.range coord)=⊤ := by
      apply top_unique
      intro y _
      obtain ⟨x,rfl⟩ := Ideal.Quotient.mkₐ_surjective K[X] ideal y
      exact gen _ (Algebra.subset_adjoin (Set.mem_range_self none))
        (fun i => Algebra.subset_adjoin (Set.mem_range_self (some i))) x
    intro s r eq
    apply split_separates iso coord generate
    funext v
    cases v with
    | some i => exact congrFun eq i
    | none =>
      let i : Slots bs := Classical.choice inferInstance
      have ci := (isCoprime_iff_aeval_ne_zero_of_isAlgClosed K K _ _).mp (B i).cop (z s i)
      have nq : (B i).q.eval (z s i) ≠ 0 := by
        intro zero
        simpa [zero,localEq s i] using ci
      apply mul_right_cancel₀ nq
      change t s*(B i).q.eval (z s i)=t r*(B i).q.eval (z s i)
      rw [← localEq,eq,localEq]
  · intro s
    have cut : f (finalEquation ps e)=0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
    rw [finalEquation,map_sub,map_smul,sub_eq_zero,Algebra.smul_def,map_mul] at cut
    have Cmap : algebraMap K[X] A (C e)=algebraMap K A e :=
      (IsScalarTower.algebraMap_apply K K[X] A e).symm
    rw [Cmap,← ell,← po] at cut
    simpa only [map_prod,map_mul,map_pow,evalφ,AlgHom.commutes,z,t,T] using congrArg (ev s) cut

#print axioms normalized_distinct_tuples
end
end WTensor.BinaryCover
