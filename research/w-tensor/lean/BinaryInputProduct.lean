import BinaryInputPencil
import BinaryGenericBasis
import BinaryAdjugate
open scoped BigOperators Polynomial TensorProduct Kronecker
open Polynomial
universe u
namespace WTensor.BinaryCover
noncomputable section
open scoped Classical
variable {K : Type u} [Field K]

structure SourceBlock (K : Type u) [Field K] where
  form : BinaryForm K
  model : InputPencil form

def SourceBlock.pencil (s : SourceBlock K) := s.model.block.pencil
def sourcePencils (s : List (SourceBlock K)) := s.map SourceBlock.pencil

def Exponents : List (SourceBlock K) → Type
  | [] => Unit
  | _::bs => ℕ × Exponents bs

def inBox : (s : List (SourceBlock K)) → Exponents s → Prop
  | [], _ => True
  | f::s, j => j.1 ≤ f.form.d ∧ inBox s j.2

def testPower : (s : List (SourceBlock K)) → Exponents s → (coordinateRing (sourcePencils s)).carrier
  | [], _ => 1
  | f::s, j => (AdjoinRoot.root f.pencil.equation ^ j.1) ⊗ₜ[K[X]] testPower s j.2

def targetMoment : (s : List (SourceBlock K)) → Exponents s → K
  | [], _ => 1
  | f::s, j => f.model.moment (X^j.1) * targetMoment s j.2

def sourceObserver : (s : List (SourceBlock K)) → (coordinateRing (sourcePencils s)).carrier →ₗ[K[X]] K[X]
  | [] => LinearMap.id
  | f::s => (TensorProduct.lid K[X] K[X]).toLinearMap.comp (TensorProduct.map
      (pencilObserver f.pencil (fun j => f.model.moment (X^j))) (sourceObserver s))

private theorem observe_tmul (f : SourceBlock K) (s : List (SourceBlock K))
    (x : AdjoinRoot f.pencil.equation) (y : (coordinateRing (sourcePencils s)).carrier) :
    sourceObserver (f::s) (x ⊗ₜ[K[X]] y)=
    pencilObserver f.pencil (fun j => f.model.moment (X^j)) x * sourceObserver s y := by
  change (TensorProduct.lid K[X] K[X]) ((TensorProduct.map _ _) (x ⊗ₜ[K[X]] y))=_
  rw [TensorProduct.map_tmul,TensorProduct.lid_tmul];rfl

/-- Every transformed input coordinate is recovered at the base t=0. -/
theorem original_product_at_zero (s : List (SourceBlock K)) (j : Exponents s) (inRange : inBox s j) :
    ((sourceObserver s (testPower s j)).eval 0)=targetMoment s j := by
  induction s with
  | nil => exact eval_one
  | cons f s ih =>
    change (sourceObserver (f::s) (_ ⊗ₜ[K[X]] _)).eval 0=_
    rw [observe_tmul,eval_mul,ih _ inRange.2]
    exact congrArg (· * _) (f.model.at_zero j.1 inRange.1)

def midIndex : (s : List (SourceBlock K)) → Fiber (sourcePencils s)
  | [] => ()
  | f::s => (Fin.last f.model.block.n,midIndex s)

def middle (s : List (SourceBlock K)) := (coordinateRing (sourcePencils s)).basis (midIndex s)

/-- Multiplying this row by the middle power yields constant entries, even
    when the original forms and their minimal apolar polynomials repeat. -/
theorem constant_product_middle (s : List (SourceBlock K)) (j : Fiber (sourcePencils s)) :
    ∃ a : K, sourceObserver s (middle s*(coordinateRing (sourcePencils s)).basis j)=C a := by
  induction s with
  | nil =>
    refine ⟨1,?_⟩
    cases j
    change (Basis.singleton Unit K[X]) () * (Basis.singleton Unit K[X]) () = C (1 : K)
    rw [Basis.singleton_apply,one_mul,map_one]
  | cons f s ih =>
    obtain ⟨a,ha⟩ := ih j.2
    let p := f.pencil
    let n := f.model.block.n
    let r := AdjoinRoot.root p.equation
    have basis (i : Fiber (sourcePencils (f::s))) :
        (coordinateRing (sourcePencils (f::s))).basis i=
        p.basis i.1 ⊗ₜ[K[X]] (coordinateRing (sourcePencils s)).basis i.2 := by
      exact Basis.tensorProduct_apply' ..
    rw [middle,basis,basis,Algebra.TensorProduct.tmul_mul_tmul,observe_tmul]
    change ∃ a : K, (pencilObserver p _ (p.basis (Fin.last n)*p.basis j.1))*
      sourceObserver s (middle s*(coordinateRing (sourcePencils s)).basis j.2)=C a
    rw [ha,p.basis_pow,p.basis_pow,← pow_add]
    have lim : n+j.1.val≤2*n := by have hj := j.1.isLt;change j.1.val<n+1 at hj;omega
    have h := f.model.stable (n+j.1.val) lim
    refine ⟨f.model.moment (X^(n+j.1.val))*a,?_⟩
    rw [map_mul C]
    exact congrArg (· * C a) h

#print axioms original_product_at_zero
#print axioms constant_product_middle
/-- Adjoin one genuine, separate coordinate for each block. -/
def sourceCoord : (s : List (SourceBlock K)) → Fin s.length → (coordinateRing (sourcePencils s)).carrier
  | [], i => i.elim0
  | f::s, i => Fin.cases ((AdjoinRoot.root f.pencil.equation) ⊗ₜ[K[X]] (1 : (coordinateRing (sourcePencils s)).carrier))
      (fun j => (1 : AdjoinRoot f.pencil.equation) ⊗ₜ[K[X]] sourceCoord s j) i

private theorem inv_data (s : List (SourceBlock K)) (i : Fin s.length) :
    let B := (coordinateRing (sourcePencils s)).basis
    ∃ (d : K[X]) (V : Mat K (Fiber (sourcePencils s))), d≠0 ∧ Bounded V d.natDegree ∧
      Algebra.leftMulMatrix B (sourceCoord s i)*V=d • 1 := by
  classical
  induction s with
  | nil => exact i.elim0
  | cons f s ih =>
    let p := f.pencil
    let tail := coordinateRing (sourcePencils s)
    refine Fin.cases ?_ (fun i => ?_) i
    · let W := (1 : Mat K (Fiber (sourcePencils s)))
      let Vp : Mat K (Fin p.dim) := invNum p.a
      refine ⟨p.a 0,Vp ⊗ₖ W,?_,?_,?_⟩
      · intro h;have eq := p.varying;rw [h,natDegree_zero] at eq;omega
      · intro x y
        change (_ * W x.2 y.2).natDegree≤_
        rw [p.varying]
        by_cases eq : x.2=y.2
        · simpa [W,Matrix.one_apply,eq] using invNum_bound p.a p.affine x.1 y.1
        · simp [W,Matrix.one_apply,eq]
      · change (Algebra.leftMulMatrix (p.localRing.basis.tensorProduct tail.basis)
            ((AdjoinRoot.root p.equation : p.localRing.carrier) ⊗ₜ[K[X]] (1 : tail.carrier)))*(Vp ⊗ₖ W)=p.a 0 • 1
        rw [leftMul_tmul p.localRing tail]
        change (Algebra.leftMulMatrix p.basis (AdjoinRoot.root p.equation) ⊗ₖ
          Algebra.leftMulMatrix tail.basis 1)*(Vp ⊗ₖ W)=_
        rw [map_one,← Matrix.mul_kronecker_mul,show Algebra.leftMulMatrix p.basis (AdjoinRoot.root p.equation)*Vp=p.a 0 • 1 by rw [p.leftMul_shift];exact shift_clear p.a,Matrix.one_mul,
          Matrix.smul_kronecker,show W=1 from rfl,Matrix.one_kronecker_one]
    · obtain ⟨d,V,dn,bound,eq⟩ := ih i
      let W := (1 : Mat K (Fin p.dim))
      refine ⟨d,W ⊗ₖ V,dn,?_,?_⟩
      · intro x y
        change (W x.1 y.1*_).natDegree≤_
        by_cases same : x.1=y.1
        · simpa [W,Matrix.one_apply,same] using bound x.2 y.2
        · simp [W,Matrix.one_apply,same]
      · change (Algebra.leftMulMatrix (p.localRing.basis.tensorProduct tail.basis)
           ((1 : p.localRing.carrier) ⊗ₜ[K[X]] (sourceCoord s i : tail.carrier)))*(W ⊗ₖ V)=d • 1
        rw [leftMul_tmul p.localRing tail]
        change (Algebra.leftMulMatrix p.basis 1 ⊗ₖ
          Algebra.leftMulMatrix tail.basis (sourceCoord s i))*(W ⊗ₖ V)=_
        rw [map_one,← Matrix.mul_kronecker_mul,eq,Matrix.one_mul,Matrix.kronecker_smul,show W=1 from rfl,
          Matrix.one_kronecker_one]

/-- The inverse-coordinate bound for the degree box holds in the generic
    algebra of the whole product, including repeated factors. -/
theorem source_inverse_regular (s : List (SourceBlock K)) (i : Fin s.length) :
    let S := coordinateRing (sourcePencils s)
    ∃ y : RatFunc K ⊗[K[X]] S.carrier,
      (1 ⊗ₜ[K[X]] sourceCoord s i)*y=1 ∧ boundedMultiplier (S.basis.baseChange (RatFunc K)) y := by
  obtain ⟨d,V,dn,bd,eq⟩ := inv_data s i
  exact generic_inverse _ _ V d dn bd eq

#print axioms source_inverse_regular
private theorem ell_one (s : List (SourceBlock K)) : (coordinateRing (sourcePencils s)).ell=1 := by
  induction s with
  | nil => rfl
  | cons f s ih =>
    let p := f.pencil
    have head : p.localRing.ell=1 := by
      change (∑ j : Fin (f.model.block.δ+1), (C (f.model.block.L.coeff j) : K[X]) • AdjoinRoot.root p.equation ^ j.val)=1
      rw [f.model.one,Finset.sum_eq_single 0]
      · simp
      · intro j _ ne
        have v : j.val ≠ 0 := fun h => ne (Fin.ext h)
        simp [coeff_one,v]
      · simp
    change p.localRing.ell ⊗ₜ[K[X]] (coordinateRing (sourcePencils s)).ell = _
    rw [head,ih];rfl

/-- The determinant at t=0 is exactly one for source-derived pencils. -/
theorem source_det_at_zero (s : List (SourceBlock K)) (e : K) :
    (Algebra.leftMulMatrix (coordinateRing (sourcePencils s)).basis (finalEquation (sourcePencils s) e)).det.eval 0=1 := by
  let b := (coordinateRing (sourcePencils s)).basis
  let D := finalEquation (sourcePencils s) e
  have m : (evalRingHom 0).mapMatrix (Algebra.leftMulMatrix b D) = 1 := by
    ext i j
    simp only [D,finalEquation,ell_one,map_sub,map_one,map_smul,RingHom.mapMatrix_apply,Matrix.map_apply,
      Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,coe_evalRingHom,eval_sub,eval_mul,eval_C,eval_X,mul_zero,zero_mul,sub_zero]
  change (evalRingHom 0) (Algebra.leftMulMatrix b D).det=1
  rw [RingHom.map_det,m,Matrix.det_one]

/-- Starting with any list of input pencils, this constructs one simultaneous
    observed value for every algebra element and one weight per point. To
    recover the input target it remains to identify the reduced numerators. -/
theorem source_product_rule (s : List (SourceBlock K)) [IsAlgClosed K] [CharZero K] :
    let ps := sourcePencils s
    let bs := s.map (fun f => f.model.block)
    let R := coordinateRing ps
    ∃ bad : Finset K, ∀ e ∉ bad,
      ∃ split : (R.carrier ⧸ Ideal.span ({finalEquation ps e} : Set R.carrier)) ≃ₐ[K] (Fin (cutSize bs) → K),
      let D := finalEquation ps e
      let M := Algebra.leftMulMatrix R.basis D
      let row := fun i => sourceObserver s (R.basis i)
      let obs := fun x : R.carrier => ((adjugateTest R.basis D row x %ₘ normalize M.det).eval 0)
      ∃ w : Fin (cutSize bs) → K, ∀ x : R.carrier,
        obs x=∑ i,w i*split (Ideal.Quotient.mk _ x) i := by
  classical
  let bs := s.map (fun f => f.model.block)
  obtain ⟨bad,good⟩ := numerator_one_cut bs (by
    intro b hb
    obtain ⟨f,_,rfl⟩ := List.mem_map.mp hb
    exact f.model.one)
  refine ⟨bad,fun e he => ?_⟩
  obtain ⟨split⟩ := good e he
  let ps := sourcePencils s
  let R := coordinateRing ps
  let D := finalEquation ps e
  let row := fun i => sourceObserver s (R.basis i)
  have eqps : bs.map AffineBlock.pencil=ps := by simp [bs,ps,sourcePencils,List.map_map,Function.comp_def,SourceBlock.pencil]
  have iso : (R.carrier ⧸ Ideal.span ({D} : Set R.carrier)) ≃ₐ[K] (Fin (cutSize bs) → K) := by
    change ((coordinateRing ps).carrier ⧸ Ideal.span ({finalEquation ps e} : Set _)) ≃ₐ[K] _
    rw [← eqps];exact split
  refine ⟨iso,?_⟩
  obtain ⟨lift,_,weights⟩ := adjugate_idempotent_weights R.basis D row iso (by rw [source_det_at_zero];exact one_ne_zero)
  refine ⟨fun i => (adjugateTest R.basis D row (lift i) %ₘ normalize (Algebra.leftMulMatrix R.basis D).det).eval 0,?_⟩
  intro x
  have den1 : (Algebra.leftMulMatrix R.basis D).det.eval 0=1 := source_det_at_zero s e
  simpa only [den1,div_one] using weights x

#print axioms source_det_at_zero
#print axioms source_product_rule
/-- In the adjugate certificate, the constant term of each numerator is the
    input moment. Hence only properness of those numerators is needed. -/
theorem source_numerator_at_zero (s : List (SourceBlock K)) (e : K)
    (k : Exponents s) (hk : inBox s k) :
    let R := coordinateRing (sourcePencils s)
    let D := finalEquation (sourcePencils s) e
    let row := fun i => sourceObserver s (R.basis i)
    (adjugateTest R.basis D row (testPower s k)).eval 0=targetMoment s k := by
  classical
  let R := coordinateRing (sourcePencils s)
  let D := finalEquation (sourcePencils s) e
  let φ : K[X] →+* K := evalRingHom 0
  let M := Algebra.leftMulMatrix R.basis D
  let x := testPower s k
  have m : φ.mapMatrix M=1 := by
    ext i j
    simp only [φ,M,D,finalEquation,ell_one,map_sub,map_one,map_smul,RingHom.mapMatrix_apply,Matrix.map_apply,
      Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,coe_evalRingHom,eval_sub,eval_mul,eval_C,eval_X,mul_zero,zero_mul,sub_zero]
  have adj : M.adjugate.map φ=1 := by
    change φ.mapMatrix M.adjugate=1
    rw [RingHom.map_adjugate,m,Matrix.adjugate_one]
  have entry i : φ (M.adjugate.mulVec (R.basis.equivFun x) i)=φ (R.basis.equivFun x i) := by
    rw [RingHom.map_mulVec,adj,Matrix.one_mulVec];rfl
  have roweq : (∑ i,sourceObserver s (R.basis i)*R.basis.equivFun x i)=sourceObserver s x := by
    conv_rhs => rw [← R.basis.sum_repr x,map_sum]
    simp only [map_smul,smul_eq_mul]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  change φ ((∑ i,sourceObserver s (R.basis i) • LinearMap.proj i : (_ → K[X]) →ₗ[K[X]] K[X])
    (M.adjugate.mulVec (R.basis.equivFun x)))=_
  simp only [LinearMap.sum_apply,LinearMap.smul_apply,LinearMap.proj_apply,smul_eq_mul,map_sum,map_mul,entry]
  rw [show (∑ i, φ (sourceObserver s (R.basis i))*φ (R.basis.equivFun x i))=
      φ (sourceObserver s x) by rw [← roweq,map_sum];simp only [map_mul]]
  exact original_product_at_zero s k hk

#print axioms source_numerator_at_zero
/-- A finite, purely polynomial degree test suffices for a single common
    weight system on the entire input degree box. -/
theorem source_weights_of_degree [IsAlgClosed K] [CharZero K] (s : List (SourceBlock K)) :
    let ps := sourcePencils s
    let bs := s.map (fun f => f.model.block)
    let R := coordinateRing ps
    ∃ bad : Finset K, ∀ e ∉ bad,
      let D := finalEquation ps e
      let M := Algebra.leftMulMatrix R.basis D
      let row := fun i => sourceObserver s (R.basis i)
      (∀ k : Exponents s, inBox s k → (adjugateTest R.basis D row (testPower s k)).degree<M.det.degree) →
      ∃ (split : (R.carrier ⧸ Ideal.span ({D} : Set _)) ≃ₐ[K] (Fin (cutSize bs) → K))
        (w : Fin (cutSize bs) → K), ∀ k : Exponents s, inBox s k →
        targetMoment s k=∑ i,w i*split (Ideal.Quotient.mk _ (testPower s k)) i := by
  obtain ⟨bad,h⟩ := source_product_rule s
  refine ⟨bad,fun e he proper => ?_⟩
  obtain ⟨iso,w,hw⟩ := h e he
  refine ⟨iso,w,fun k hk => ?_⟩
  let R := coordinateRing (sourcePencils s)
  let D := finalEquation (sourcePencils s) e
  let M := Algebra.leftMulMatrix R.basis D
  let row := fun i => sourceObserver s (R.basis i)
  let num := adjugateTest R.basis D row (testPower s k)
  have dn : M.det≠0 := by
    intro eq
    have h0 : M.det.eval 0=1 := source_det_at_zero s e
    simp [eq] at h0
  have less : num.degree<(normalize M.det).degree := by
    rw [degree_normalize];exact proper k hk
  have rem : num %ₘ normalize M.det=num := (modByMonic_eq_self_iff (monic_normalize dn)).mpr less
  exact (source_numerator_at_zero s e k hk).symm.trans
    ((congrArg (eval 0) rem.symm).trans (hw (testPower s k)))

#print axioms source_weights_of_degree
end
end WTensor.BinaryCover
