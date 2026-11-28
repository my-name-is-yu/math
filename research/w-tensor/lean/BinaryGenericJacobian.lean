import Mathlib.FieldTheory.Differential.Basic
import Mathlib.Algebra.TrivSqZeroExt
import Mathlib.RingTheory.Localization.FractionRing

open scoped BigOperators Polynomial nonZeroDivisors Differential
open Polynomial

universe u
namespace WTensor.BinaryCover
noncomputable section
open scoped Classical
variable {K : Type u} [Field K]

/-- On K(E) the coefficient of the infinitesimal in E ↦ E+η gives a
    derivation killing K and sending E to 1. All nonzero polynomials map to
    units in the dual numbers, so the map extends to the fraction field. -/
theorem parameter_derivation (F : Type*) [Field F] [Algebra K F] [Algebra K[X] F]
    [IsScalarTower K K[X] F] [IsFractionRing K[X] F] :
    ∃ d : Differential F, d.deriv (algebraMap K[X] F X)=1 ∧ ∀ k : K, d.deriv (algebraMap K F k)=0 := by
  classical
  let B := TrivSqZeroExt F F
  let ι := algebraMap K[X] F
  let const := (TrivSqZeroExt.inlHom F F).comp (algebraMap K F)
  let v := eval₂RingHom const ((ι X,1) : B)
  let π : B →+* F := (TrivSqZeroExt.fstHom F F F).toRingHom
  have fst : π.comp v=ι := by
    apply Polynomial.ringHom_ext
    · intro k
      change π (eval₂ const ((ι X,1):B) (C k))=_
      rw [eval₂_C]
      exact IsScalarTower.algebraMap_apply K K[X] F k
    · change π (eval₂ const ((ι X,1):B) X)=_
      rw [eval₂_X];rfl
  have units (m : K[X]⁰) : IsUnit (v m.val) := by
    apply TrivSqZeroExt.isUnit_iff_isUnit_fst.mpr
    change IsUnit ((π.comp v) _)
    rw [fst,isUnit_iff_ne_zero]
    exact (map_ne_zero_iff _ (IsFractionRing.injective K[X] F)).mpr (mem_nonZeroDivisors_iff_ne_zero.mp m.property)
  let lift : F →+* B := IsLocalization.lift (M := K[X]⁰) units
  have ground (p : K[X]) : lift (ι p)=v p := IsLocalization.lift_eq units _
  have split : π.comp lift = RingHom.id F := by
    apply IsLocalization.ringHom_ext K[X]⁰
    apply RingHom.ext
    intro p
    change π (lift (ι p))=ι p
    rw [ground]
    exact DFunLike.congr_fun fst p
  have first (x : F) : (lift x).fst = x := DFunLike.congr_fun split x
  let add := (TrivSqZeroExt.sndHom F F).toAddMonoidHom.comp lift.toAddMonoidHom
  let d : Derivation ℤ F F := Derivation.mk' add.toIntLinearMap (by
    intro a b
    change (lift (a*b)).snd = a*(lift b).snd + b*(lift a).snd
    rw [map_mul,TrivSqZeroExt.snd_mul,first,first]
    simp [smul_eq_mul,mul_comm])
  refine ⟨⟨d⟩,?_,fun k => ?_⟩
  · change (lift (ι X)).snd=1
    rw [ground];simp only [v,coe_eval₂RingHom,eval₂_X];rfl
  · change (lift (algebraMap K F k)).snd=0
    rw [IsScalarTower.algebraMap_apply K K[X] F]
    change (lift (ι (C k))).snd=0
    rw [ground]
    change (eval₂ const ((ι X,1):B) (C k)).snd=0
    rw [eval₂_C];rfl

private theorem derivative_product {B I : Type*} [Field B] [Differential B] [DecidableEq I]
    (s : Finset I) (f : I → B) :
    (∏ i ∈ s, f i)′ = ∑ i ∈ s, (f i)′ * ∏ j ∈ s.erase i, f j := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih =>
    rw [Finset.prod_insert hx,Derivation.leibniz,ih,Finset.sum_insert hx,Finset.erase_insert hx]
    simp only [smul_eq_mul,Finset.mul_sum]
    rw [mul_comm (∏ i ∈ s,f i),add_comm]
    congr 1
    apply Finset.sum_congr rfl
    intro i hi
    have ne : i ≠ x := fun h => hx (h ▸ hi)
    rw [Finset.erase_insert_of_ne ne.symm,Finset.prod_insert (fun h => hx (Finset.mem_of_mem_erase h))]
    ring

/-- In a finite extension of the generic parameter field the coordinate
    velocities solve the differentiated equations. Thus any solution on a
    simple base sheet with nonzero denominator is transverse. -/
theorem generic_transverse [CharZero K] {I : Type*} [Fintype I]
    (g q L P : I → K[X]) (B : Type u) [Field B] [Algebra (FractionRing K[X]) B]
    [FiniteDimensional (FractionRing K[X]) B] (t : B) (z : I → B) :
    let F := FractionRing K[X]
    let e := algebraMap F B (algebraMap K[X] F X)
    let coeff := (algebraMap F B).comp (algebraMap K F)
    let ev := fun i (f : K[X]) => eval₂ coeff (z i) f
    let dp := fun i => ev i (g i).derivative - t*ev i (q i).derivative
    let dir := fun i => ev i (q i) / dp i
    let along := fun a : I → K[X] => ∑ i, (ev i (a i).derivative * dir i) *
      ∏ j ∈ Finset.univ.erase i, ev j (a j)
    (∀ i, ev i (g i)= t*ev i (q i)) →
    (∏ i, ev i (L i)) = e*t*∏ i, ev i (P i) →
    (∀ i, dp i ≠ 0) → t*(∏ i, ev i (P i)) ≠ 0 →
    along L - e*((∏ i, ev i (P i))+t*along P) ≠ 0 := by
  classical
  dsimp only
  let F := FractionRing K[X]
  let e := algebraMap F B (algebraMap K[X] F X)
  let coeff := (algebraMap F B).comp (algebraMap K F)
  let ev := fun i (f : K[X]) => eval₂ coeff (z i) f
  let dp := fun i => ev i (g i).derivative-t*ev i (q i).derivative
  let dir := fun i => ev i (q i)/dp i
  let along := fun a : I → K[X] => ∑ i, (ev i (a i).derivative*dir i) * ∏ j ∈ Finset.univ.erase i, ev j (a j)
  change (∀ i, ev i (g i)=t*ev i (q i)) → _ = e*t*_ → (∀ i,dp i≠0) → _ →
    along L - e*((∏ i, ev i (P i))+t*along P)≠0
  intro eqs final ns denom bad
  obtain ⟨d,de,dk⟩ := parameter_derivation (K := K) F
  letI : Differential F := d
  letI : Differential B := Differential.differentialFiniteDimensional F B
  letI : DifferentialAlgebra F B := Differential.differentialAlgebraFiniteDimensional
  have ee : e′=1 := by
    change (algebraMap F B _)′=1
    rw [deriv_algebraMap,show (algebraMap K[X] F X)′=1 from de,map_one]
  have ce (a : K) : (coeff a)′=0 := by
    change (algebraMap F B (algebraMap K F a))′=0
    rw [deriv_algebraMap,show (algebraMap K F a)′=0 from dk a,map_zero]
  have derivative (i : I) (f : K[X]) : (ev i f)′ = ev i f.derivative * (z i)′ := by
    induction f using Polynomial.induction_on' with
    | add p r hp hr =>
      simp only [ev,eval₂_add,derivative_add,map_add] at *;rw [hp,hr,add_mul]
    | monomial j a =>
      rw [← C_mul_X_pow_eq_monomial]
      simp [ev,derivative_mul,derivative_X_pow,Derivation.leibniz,ce,Derivation.leibniz_pow,smul_eq_mul,nsmul_eq_mul]
      <;> ring
  have velocity (i : I) : (z i)′=dir i*t′ := by
    have eq := congrArg Differential.deriv (eqs i)
    rw [derivative,Derivation.leibniz,derivative] at eq
    change _ = _*_+_*_ at eq
    change (z i)′=(ev i (q i)/dp i)*t′
    rw [div_mul_eq_mul_div]
    apply (eq_div_iff (ns i)).mpr
    dsimp [dp];linear_combination eq
  have prod_rule (a : I → K[X]) : (∏ i, ev i (a i))′=along a*t′ := by
    rw [derivative_product]
    simp only [along,derivative,velocity,Finset.sum_mul,smul_eq_mul]
    apply Finset.sum_congr rfl;intro i _;ring
  have last := congrArg Differential.deriv final
  rw [prod_rule,Derivation.leibniz,Derivation.leibniz,ee,prod_rule] at last
  simp only [smul_eq_mul,mul_one] at last
  apply denom
  linear_combination t′*bad - last

#print axioms parameter_derivation
#print axioms generic_transverse
end
end WTensor.BinaryCover
