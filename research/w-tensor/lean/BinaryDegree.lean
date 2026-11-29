import BinaryInputProduct

open scoped BigOperators Polynomial TensorProduct
open Polynomial Matrix
universe u
namespace WTensor.BinaryCover
noncomputable section
open scoped Classical
variable {K : Type u} [Field K]
local notation "F" => RatFunc K
local notation "v∞" => FunctionField.inftyValuation K

def indexPower : (s : List (SourceBlock K)) → (Fin s.length → ℕ) → Exponents s
  | [], _ => ()
  | f::s, k => (k (⟨0,by simp⟩),indexPower s (fun i => k i.succ))

def powersOf : (s : List (SourceBlock K)) → Exponents s → (Fin s.length → ℕ)
  | [], _ => Fin.elim0
  | _::s, k => Fin.cases k.1 (powersOf s k.2)

private theorem index_powers (s : List (SourceBlock K)) (k : Exponents s) :
    indexPower s (powersOf s k)=k := by
  induction s with
  | nil => rfl
  | cons f s ih => exact Prod.ext rfl (ih _)

private theorem power_product (s : List (SourceBlock K)) (k : Fin s.length → ℕ) :
    ∏ i,sourceCoord s i^k i=testPower s (indexPower s k) := by
  induction s with
  | nil => simp [testPower,indexPower]
  | cons f s ih =>
    let term (i : Fin (s.length+1)) := sourceCoord (f::s) i ^ k i
    trans term 0 * ∏ j : Fin s.length,term j.succ
    · exact Fin.prod_univ_succ term
    dsimp only [term]
    let S := coordinateRing (sourcePencils s)
    let R := AdjoinRoot f.pencil.equation
    let emb : S.carrier →ₐ[K[X]] R ⊗[K[X]] S.carrier := Algebra.TensorProduct.includeRight
    have rem : (∏ i : Fin s.length, sourceCoord (f::s) i.succ ^ k i.succ) =
        emb (testPower s (indexPower s (fun i => k i.succ))) := by
      rw [← ih (fun i => k i.succ),map_prod]
      apply Finset.prod_congr rfl
      intro i _
      exact (map_pow emb _ _).symm
    rw [rem]
    change (((AdjoinRoot.root f.pencil.equation : R) ⊗ₜ[K[X]] (1 : S.carrier))^k ⟨0,by simp⟩ *
      ((1 : R) ⊗ₜ[K[X]] (testPower s (indexPower s (fun i => k i.succ)) : S.carrier)) : R ⊗[K[X]] S.carrier) = _
    rw [Algebra.TensorProduct.tmul_pow,one_pow,Algebra.TensorProduct.tmul_mul_tmul,mul_one,one_mul]
    rfl

private theorem middle_power (s : List (SourceBlock K)) :
    ∏ i,sourceCoord s i ^ (s.get i).model.block.n = middle s := by
  rw [power_product]
  induction s with
  | nil => change 1=(Basis.singleton Unit K[X]) ();simp
  | cons f s ih =>
    change (_ ⊗ₜ[K[X]] testPower s _) = _
    rw [show middle (f::s)=f.pencil.basis (Fin.last f.model.block.n) ⊗ₜ[K[X]] middle s
      from Basis.tensorProduct_apply' ..,f.pencil.basis_pow,← ih]
    rfl

private theorem pole_power (s : List (SourceBlock K)) :
    ∏ i,sourceCoord s i ^ (s.get i).model.block.δ = (coordinateRing (sourcePencils s)).pole := by
  rw [power_product]
  induction s with
  | nil => rfl
  | cons f s ih =>
    change (_ ⊗ₜ[K[X]] testPower s _) = _ ⊗ₜ[K[X]] _
    exact congrArg (fun a => (AdjoinRoot.root f.pencil.equation ^ f.model.block.δ) ⊗ₜ[K[X]] a) ih

private theorem exponents_bound (s : List (SourceBlock K)) (k : Exponents s) (hk : inBox s k)
    (i : Fin s.length) : powersOf s k i ≤ 2*(s.get i).model.block.n+(s.get i).model.block.δ := by
  rw [(s.get i).model.degree]
  induction s with
  | nil => exact i.elim0
  | cons f s ih => exact Fin.cases hk.1 (fun j => ih k.2 hk.2 j) i

private theorem degree_of_proper {p q : K[X]} (hq : q≠0)
    (h : v∞ (algebraMap K[X] F p / algebraMap K[X] F q)<1) : p.degree<q.degree := by
  by_cases hp : p=0
  · rw [hp,degree_zero,degree_eq_natDegree hq];exact WithBot.bot_lt_coe _
  rw [map_div₀,div_lt_iff₀,one_mul] at h
  · simp only [FunctionField.inftyValuation_apply,FunctionField.inftyValuation.polynomial _ hp,
      FunctionField.inftyValuation.polynomial _ hq,WithZero.coe_lt_coe] at h
    rw [degree_eq_natDegree hp,degree_eq_natDegree hq,Nat.cast_lt]
    change (p.natDegree : ℤ)<q.natDegree at h
    exact_mod_cast h
  · rw [FunctionField.inftyValuation_apply,FunctionField.inftyValuation.polynomial _ hq]
    exact WithZero.zero_lt_coe _

/-- Clearing the inverse by the adjugate gives its actual scalar response
    to the polynomial observer. -/
theorem adjugate_response {A : Type u} {J : Type*} [CommRing A] [Algebra K A] [Algebra K[X] A] [IsScalarTower K K[X] A]
    [Fintype J] [DecidableEq J] (b : Basis J K[X] A) (D x : A)
    (obs : A →ₗ[K[X]] K[X]) (dn : (Algebra.leftMulMatrix b D).det ≠ 0) :
    let E := Algebra.TensorProduct.includeRight (R := K[X]) (A := F) (B := A)
    let row := (TensorProduct.AlgebraTensorModule.rid K[X] F F).toLinearMap.comp (obs.baseChange F)
    let M := Algebra.leftMulMatrix b D
    ∃ y : F ⊗[K[X]] A, E D*y=E x ∧ row y =
      algebraMap K[X] F (adjugateTest b D (fun i => obs (b i)) x) / algebraMap K[X] F M.det := by
  classical
  let E := Algebra.TensorProduct.includeRight (R := K[X]) (A := F) (B := A)
  let row := (TensorProduct.AlgebraTensorModule.rid K[X] F F).toLinearMap.comp (obs.baseChange F)
  let M := Algebra.leftMulMatrix b D
  let f := algebraMap K[X] F
  let a := b.equivFun.symm (M.adjugate.mulVec (b.equivFun x))
  have coord : b.equivFun a=M.adjugate.mulVec (b.equivFun x) := b.equivFun.apply_symm_apply _
  have eq : D*a=M.det • x := by
    apply b.equivFun.injective
    funext i
    change b.repr (D*a) i=_
    rw [← Algebra.leftMulMatrix_mulVec_repr]
    change M.mulVec (b.equivFun a) i=_
    rw [coord,Matrix.mulVec_mulVec,Matrix.mul_adjugate,Matrix.smul_mulVec_assoc,Matrix.one_mulVec,map_smul]
  have on (v : A) : row (E v)=f (obs v) := by
    change (TensorProduct.AlgebraTensorModule.rid K[X] F F) ((obs.baseChange F) (1 ⊗ₜ[K[X]] v))=_
    rw [LinearMap.baseChange_tmul,TensorProduct.AlgebraTensorModule.rid_tmul,Algebra.smul_def,mul_one]
  have oa : obs a=adjugateTest b D (fun i => obs (b i)) x := by
    conv_lhs => rw [← b.sum_repr a,map_sum]
    change _=(∑ i,obs (b i) • LinearMap.proj i : (J → K[X]) →ₗ[K[X]] K[X]) (M.adjugate.mulVec (b.equivFun x))
    rw [← coord]
    simp [LinearMap.sum_apply,smul_eq_mul,mul_comm]
  have fd : f M.det≠0 := by simpa [f,M] using (IsFractionRing.injective K[X] F).ne dn
  refine ⟨(f M.det)⁻¹ • E a,?_,?_⟩
  · change E D * ((f M.det)⁻¹ • E a) = E x
    rw [mul_smul_comm,← map_mul,eq,map_smul]
    change _⁻¹ • (M.det • E x) = E x
    rw [← algebraMap_smul F M.det (E x),smul_smul,inv_mul_cancel₀ fd,one_smul]
  · change row (_ • E a) = _
    rw [map_smul,on,oa,smul_eq_mul,div_eq_mul_inv,mul_comm]


/-- Every numerator in the closed source degree box is strictly below the cut
    determinant, for every nonzero cut parameter. -/
theorem source_numerator_degree (s : List (SourceBlock K)) (e : K) (he : e≠0)
    (k : Exponents s) (hk : inBox s k) :
    let R := coordinateRing (sourcePencils s)
    let D := finalEquation (sourcePencils s) e
    (adjugateTest R.basis D (fun i => sourceObserver s (R.basis i)) (testPower s k)).degree <
      (Algebra.leftMulMatrix R.basis D).det.degree := by
  classical
  let R := coordinateRing (sourcePencils s)
  let D := finalEquation (sourcePencils s) e
  let E := Algebra.TensorProduct.includeRight (R := K[X]) (A := F) (B := R.carrier)
  let B := R.basis.baseChange F
  let row := (TensorProduct.AlgebraTensorModule.rid K[X] F F).toLinearMap.comp ((sourceObserver s).baseChange F)
  let z (i : Fin s.length) := E (sourceCoord s i)
  let n (i : Fin s.length) := (s.get i).model.block.n
  let δ (i : Fin s.length) := (s.get i).model.block.δ
  have mapped (h : Fin s.length → ℕ) : ∏ i,z i ^ h i = E (∏ i,sourceCoord s i ^ h i) := by
    rw [map_prod];simp only [map_pow,z]
  have mid : ∏ i,z i ^ n i = E (middle s) := (mapped n).trans (congrArg E (middle_power s))
  have midb : E (middle s)=B (midIndex s) := (Basis.baseChange_apply ..).symm
  have mreg : boundedCoordinates B (∏ i,z i ^ n i) := by
    intro i
    rw [mid,midb]
    change v∞ (B.repr (B (midIndex s)) i)≤1
    simp only [Basis.repr_self,Finsupp.single_apply]
    split <;> simp only [map_one,map_zero,le_refl,zero_le_one]
  have left (i) : v∞ (row ((∏ i,z i^n i)*B i))≤1 := by
    rw [mid,show B i=E (R.basis i) from Basis.baseChange_apply ..,← map_mul]
    obtain ⟨a,ha⟩ := constant_product_middle s i
    change v∞ ((TensorProduct.AlgebraTensorModule.rid K[X] F F)
      (((sourceObserver s).baseChange F) (1 ⊗ₜ[K[X]] (middle s*R.basis i))))≤1
    rw [LinearMap.baseChange_tmul,TensorProduct.AlgebraTensorModule.rid_tmul,Algebra.smul_def,mul_one,ha,RatFunc.algebraMap_C]
    by_cases zero : a=0
    · rw [zero,map_zero,map_zero];exact zero_le_one
    · simp [zero]
  choose inv unit regular using source_inverse_regular s
  have dn : (Algebra.leftMulMatrix R.basis D).det≠0 := by
    intro eq
    have h := source_det_at_zero s e
    change (Algebra.leftMulMatrix R.basis D).det.eval 0=1 at h
    simp [eq] at h
  obtain ⟨y,eq,obs⟩ := adjugate_response R.basis D (testPower s k) (sourceObserver s) dn
  have cut : E D = 1 - algebraMap F _ (RatFunc.C e*RatFunc.X)* ∏ i,z i^δ i := by
    rw [mapped,pole_power]
    change E (_ - (C e*X) • R.pole)=_
    rw [map_sub,map_smul,ell_one,map_one,← algebraMap_smul F (C e*X) (E R.pole),map_mul,RatFunc.algebraMap_C,RatFunc.algebraMap_X,Algebra.smul_def]
  have rhs : E (testPower s k)=∏ i,z i^(powersOf s k i) := by
    rw [mapped,power_product,index_powers]
  apply degree_of_proper dn
  rw [← obs]
  apply degree_box_response B z inv unit regular n δ (powersOf s k) (exponents_bound s k hk)
    1 y e he row mreg left
  · rw [one_mul];exact bounded_powers B regular δ
  · rw [← cut,← rhs];exact eq

/-- A cofinite choice of cut works simultaneously for all input moments. -/
theorem source_weights [IsAlgClosed K] [CharZero K] (s : List (SourceBlock K)) :
    let ps := sourcePencils s
    let bs := s.map (fun f => f.model.block)
    let R := coordinateRing ps
    ∃ bad : Finset K, ∀ e ∉ bad,
      let D := finalEquation ps e
      ∃ (split : (R.carrier ⧸ Ideal.span ({D} : Set _)) ≃ₐ[K] (Fin (cutSize bs) → K))
        (w : Fin (cutSize bs) → K), ∀ k : Exponents s, inBox s k →
        targetMoment s k=∑ i,w i*split (Ideal.Quotient.mk _ (testPower s k)) i := by
  classical
  obtain ⟨bad,h⟩ := source_weights_of_degree s
  refine ⟨insert 0 bad,fun e he => ?_⟩
  simp only [Finset.mem_insert,not_or] at he
  exact h e he.2 (source_numerator_degree s e he.1)

#print axioms adjugate_response
#print axioms source_numerator_degree
#print axioms source_weights


private theorem target_product (s : List (SourceBlock K)) (k : Fin s.length → ℕ) :
    targetMoment s (indexPower s k) = ∏ i,(s.get i).model.moment (X^k i) := by
  induction s with
  | nil => simp [targetMoment]
  | cons a s ih =>
    let term (i : Fin (s.length+1)) := ((a::s).get i).model.moment (X^k i)
    trans term 0 * ∏ i : Fin s.length,term i.succ
    · exact congrArg (_ * ·) (ih (fun i => k i.succ))
    · exact (Fin.prod_univ_succ term).symm

private theorem inside_index (s : List (SourceBlock K)) (k : Fin s.length → ℕ)
    (h : ∀ i,k i≤(s.get i).form.d) : inBox s (indexPower s k) := by
  induction s with
  | nil => trivial
  | cons a s ih => exact ⟨h ⟨0,by simp⟩, ih (fun i => k i.succ) (fun i => h i.succ)⟩

/-- Evaluate the coordinate functions themselves to obtain affine nodes in
    the input charts and ordinary scalar powers at every node. -/
theorem source_affine_nodes [IsAlgClosed K] [CharZero K] (s : List (SourceBlock K)) :
    let N := cutSize (s.map (fun f => f.model.block))
    ∃ (w : Fin N → K) (z : Fin N → Fin s.length → K),
      ∀ k : Fin s.length → ℕ, (∀ i,k i≤(s.get i).form.d) →
      ∏ i,(s.get i).model.moment (X^k i)=∑ a,w a*∏ i,z a i^k i := by
  classical
  obtain ⟨bad,h⟩ := source_weights s
  obtain ⟨e,he⟩ := Infinite.exists_not_mem_finset bad
  obtain ⟨split,w,hw⟩ := h e he
  let D := finalEquation (sourcePencils s) e
  let ev := fun a => (Pi.evalAlgHom K _ a).comp (split.toAlgHom.comp (Ideal.Quotient.mkₐ K (Ideal.span ({D} : Set _))))
  refine ⟨w,fun a i => ev a (sourceCoord s i),fun k hk => ?_⟩
  rw [← target_product,hw _ (inside_index s k hk),← power_product]
  apply Finset.sum_congr rfl
  intro a _
  congr 1
  change ev a (∏ i, sourceCoord s i ^ k i)=_
  rw [map_prod];simp only [map_pow]

#print axioms source_affine_nodes


/-- At the top corner the coefficient just below the degree of the
    determinant is determined by the middle moment. It need not vanish. -/
theorem corner_coefficient (s : List (SourceBlock K)) (e : K) (he : e≠0) (h : ℕ) :
    let R := coordinateRing (sourcePencils s)
    let D := finalEquation (sourcePencils s) e
    let det := (Algebra.leftMulMatrix R.basis D).det
    let num := adjugateTest R.basis D (fun i => sourceObserver s (R.basis i))
    let corner := indexPower s (fun i => (s.get i).form.d)
    let center := indexPower s (fun i => 2*(s.get i).model.block.n)
    det.natDegree=h+1 →
      e*(num (testPower s corner)).coeff h = -(det.leadingCoeff*targetMoment s center) := by
  classical
  let ps := sourcePencils s
  let R := coordinateRing ps
  let D := finalEquation ps e
  let det := (Algebra.leftMulMatrix R.basis D).det
  let num := adjugateTest R.basis D (fun i => sourceObserver s (R.basis i))
  let center := indexPower s (fun i => 2*(s.get i).model.block.n)
  let v := testPower s center
  let x := testPower s (indexPower s (fun i => (s.get i).form.d))
  change det.natDegree=h+1 → e*(num x).coeff h = -(det.leadingCoeff*targetMoment s center)
  intro top
  have inside : inBox s center := inside_index s _ (fun i => by have := (s.get i).model.degree;omega)
  have pv : R.pole*v=x := by
    change (coordinateRing (sourcePencils s)).pole*testPower s (indexPower s _)=testPower s (indexPower s _)
    rw [← pole_power,← power_product,← power_product,← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i _
    rw [← pow_add,add_comm,(s.get i).model.degree]
  have midv : v=middle s*middle s := by
    change testPower s (indexPower s _)=_
    rw [← power_product,← middle_power,← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i _
    rw [← pow_add,two_mul]
  obtain ⟨a,ha⟩ := constant_product_middle s (midIndex s)
  have constant : sourceObserver s v=C a := midv ▸ ha
  have val := original_product_at_zero s center inside
  change (sourceObserver s v).eval 0=targetMoment s center at val
  rw [constant,eval_C] at val
  have multiple := adjugate_on_multiple R.basis D (fun i => sourceObserver s (R.basis i)) v
  have sum : (∑ i,sourceObserver s (R.basis i)*R.basis.equivFun v i)=sourceObserver s v := by
    conv_rhs => rw [← R.basis.sum_repr v,map_sum]
    simp only [map_smul,smul_eq_mul]
    exact Finset.sum_congr rfl (fun i _ => mul_comm _ _)
  have eq : D*v=v-(C e*X) • x := by
    change (R.ell-(C e*X) • R.pole)*v=_
    rw [sub_mul,show R.ell=1 from ell_one s,one_mul,smul_mul_assoc,pv]
  change num (D*v)=det*_ at multiple
  rw [eq,map_sub,map_smul,sum,constant,smul_eq_mul] at multiple
  have coeff := congrArg (fun P : K[X] => P.coeff (h+1)) multiple
  have smaller : (num v).coeff (h+1)=0 := by
    apply coeff_eq_zero_of_degree_lt
    have bound := source_numerator_degree s e he center inside
    change (num v).degree<det.degree at bound
    exact bound.trans_le (degree_le_natDegree.trans (by rw [top]))
  simp only [coeff_sub,mul_assoc,coeff_C_mul,coeff_X_mul,coeff_mul_C,smaller,zero_sub] at coeff
  rw [← top,coeff_natDegree] at coeff
  rw [← val]
  linear_combination -coeff

#print axioms corner_coefficient

end
end WTensor.BinaryCover
