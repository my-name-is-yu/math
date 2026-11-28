import BinaryPencilChart
import BinarySheets
import Mathlib.RingTheory.LocalProperties.Reduced

open scoped BigOperators Polynomial TensorProduct
open Polynomial

universe u v
namespace WTensor.BinaryCover
noncomputable section
variable {K : Type u} [Field K] {T : Type v} [CommRing T] [Algebra K[X] T]

/-- Ordered coordinates over an arbitrary value of t, encoded by the algebra
    structure on T. The same pencil may occur repeatedly in this list. -/
def Points (T : Type v) [CommRing T] [Algebra K[X] T] : List (Pencil K) → Type v
  | [] => PUnit
  | p::ps => {x : T // aeval x p.equation = 0} × Points T ps

def atPoint : (ps : List (Pencil K)) → Points T ps → (coordinateRing ps).carrier →ₐ[K[X]] T
  | [], _ => Algebra.ofId _ _
  | p::ps, xy => Algebra.TensorProduct.lift (AdjoinRoot.liftHom p.equation xy.1.val xy.1.property)
      (atPoint ps xy.2) (fun _ _ => Commute.all ..)

def monomialAt : (ps : List (Pencil K)) → Points T ps → Fiber ps → T
  | [], _, _ => 1
  | _::ps, xy, ij => xy.1.val ^ ij.1.val * monomialAt ps xy.2 ij.2

theorem atPoint_basis (ps : List (Pencil K)) (v : Points T ps) (j : Fiber ps) :
    atPoint ps v ((coordinateRing ps).basis j) = monomialAt ps v j := by
  induction ps with
  | nil => exact (congrArg _ (Basis.singleton_apply Unit K[X] j)).trans (map_one _)
  | cons p ps ih =>
    rcases j with ⟨a,b⟩
    change atPoint (p::ps) v ((p.basis.tensorProduct (coordinateRing ps).basis) (a,b)) = _
    rw [Basis.tensorProduct_apply',atPoint]
    change AdjoinRoot.liftHom p.equation v.1.val v.1.property (p.basis a) * atPoint ps v.2 ((coordinateRing ps).basis b) = _
    rw [p.basis_pow,map_pow,AdjoinRoot.liftHom_root,ih]; rfl

/-- An elementary tensor grid of distinct roots detects every basis
    coefficient by repeated univariate interpolation. -/
theorem grid_detects {E : Type v} [Field E] [Algebra K[X] E] (ps : List (Pencil K))
    (simple : ∀ p ∈ ps, ∃ z : Fin p.dim → E, Function.Injective z ∧
      ∀ i, aeval (z i) p.equation = 0)
    (b : Fiber ps → E) (zero : ∀ xy : Points E ps, ∑ j, b j * monomialAt ps xy j = 0) :
    ∀ j, b j=0 := by
  classical
  induction ps with
  | nil =>
    intro j
    have h := zero PUnit.unit
    change (∑ a : Unit, b a * 1)=0 at h
    cases j
    simpa using h
  | cons p ps ih =>
    obtain ⟨z,inj,root⟩ := simple p List.mem_cons_self
    rintro ⟨a,j⟩
    apply ih (fun q h => simple q (List.mem_cons_of_mem _ h)) (fun j => b (a,j)) _ j
    intro y
    let v := fun k : Fin p.dim => ∑ j, b (k,j)*monomialAt ps y j
    let P := BinaryBlock.coefficientsPoly v
    have ev (k : Fin p.dim) : P.eval (z k)=0 := by
      have h := zero (⟨z k,root k⟩,y)
      change (∑ ij : Fin p.dim × Fiber ps, b ij * (z k ^ ij.1.val * monomialAt ps y ij.2)) = 0 at h
      rw [Fintype.sum_prod_type] at h
      simp only [P,BinaryBlock.coefficientsPoly,eval_finset_sum,eval_mul,eval_C,eval_pow,eval_X,v,
        Finset.sum_mul]
      convert h using 1
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro l _
      ring
    have eq : P=0 := eq_zero_of_natDegree_lt_card_of_eval_eq_zero P inj ev (by
      rw [Fintype.card_fin]
      exact Nat.lt_succ_of_le (BinaryBlock.coefficientsPoly_degree v))
    simpa [P,BinaryBlock.coefficientsPoly_coeff,v] using congrArg (fun f : E[X] => f.coeff a) eq

/-- There are at most finitely many bad base times for the pencil coming from
    two coprime binary forms. The exceptional sets for different factors may
    coincide in full. -/
def GoodTimes (p : Pencil K) : Prop :=
  ∃ bad : Finset K, ∀ t ∉ bad, ((p.equation.map (evalRingHom t)).rootSet K |> Fintype.card) = p.dim

theorem pencilOf_goodTimes [IsAlgClosed K] [CharZero K] (n δ : ℕ) (g q L : K[X])
    (gm : g.Monic) (dg : g.natDegree=n+1) (dq : q.natDegree ≤ n) (hq : q.coeff 0 ≠ 0)
    (cop : IsCoprime g q) : GoodTimes (pencilOf n δ g q L hq) := by
  classical
  obtain ⟨bad,hbad⟩ := BinaryBlock.cofinite_separable_pencil cop (by omega)
  refine ⟨bad.image Neg.neg, fun t ht => ?_⟩
  have sep := hbad (-t) (fun h => ht (Finset.mem_image.mpr ⟨-t,h,neg_neg _⟩))
  have image (P : K[X]) : (P.map C).map (evalRingHom t)=P := by
    ext i
    simp [coeff_map]
  rw [pencilOf_equation _ _ _ _ _ gm dg dq hq,Polynomial.map_sub,Polynomial.map_mul,map_C,image,image]
  simp only [coe_evalRingHom,eval_X]
  change Fintype.card ((g-C t*q).rootSet K) = n+1
  rw [card_rootSet_eq_natDegree (by simpa [sub_eq_add_neg] using sep) (IsAlgClosed.splits_domain _),
    natDegree_sub_eq_left_of_natDegree_lt ((natDegree_C_mul_le _ _).trans_lt (by omega)),dg]

/-- The entire affine fiber product over the t-line is reduced. Freeness
    supplies polynomial basis coefficients, and evaluation detects them at
    every common simple time. No assumption on the final fiber is used. -/
theorem coordinateRing_reduced [Infinite K] (ps : List (Pencil K)) (good : ∀ p ∈ ps, GoodTimes p) :
    IsReduced (coordinateRing ps).carrier := by
  classical
  constructor
  intro x nilp
  apply (coordinateRing ps).basis.repr.injective
  apply Finsupp.ext
  intro j
  simp only [map_zero,Finsupp.zero_apply]
  let b := (coordinateRing ps).basis
  change b.repr x j=0
  by_contra xn
  let S := {p : Pencil K // p ∈ ps}
  letI : Fintype S := Fintype.ofFinset ps.toFinset (fun _ => List.mem_toFinset)
  choose bad hb using fun s : S => good s.val s.property
  obtain ⟨t,ht⟩ := Infinite.exists_not_mem_finset
    ((Finset.univ.biUnion bad) ∪ (b.repr x j).roots.toFinset)
  have notbad (s : S) : t ∉ bad s := fun h => ht
    (Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨s,Finset.mem_univ _,h⟩))
  letI : Algebra K[X] K := (evalRingHom t).toAlgebra
  have grid (p : Pencil K) (hp : p ∈ ps) :
      ∃ z : Fin p.dim → K, Function.Injective z ∧ ∀ i, aeval (z i) p.equation=0 := by
    have card := hb ⟨p,hp⟩ t (notbad ⟨p,hp⟩)
    let e := (Fintype.equivFinOfCardEq card).symm
    refine ⟨fun i => (e i).val,Subtype.val_injective.comp e.injective, fun i => ?_⟩
    have hz := (mem_rootSet.mp (e i).property).2
    change eval₂ (evalRingHom t) (e i).val p.equation = 0
    simpa [eval_map] using hz
  have vanish (y : Points K ps) : atPoint ps y x = 0 := (nilp.map (atPoint ps y)).eq_zero
  have h := grid_detects ps grid (fun i => (b.repr x i).eval t) (fun xy => by
    have h := congrArg (atPoint ps xy) (b.sum_repr x)
    rw [vanish] at h
    simp only [map_sum,map_smul] at h
    simp only [b,Algebra.smul_def,atPoint_basis] at h
    exact h) j
  exact ht (Finset.mem_union_right _ (Multiset.mem_toFinset.mpr ((mem_roots xn).mpr h)))

/-- With no common base point the graph equation y*E=x is exactly the
    localization at y, including when the starting ring has zero divisors. -/
def graphEquivAway {A : Type*} [CommRing A] (x y : A) (base : IsCoprime x y) :
    AdjoinRoot (C y * X - C x) ≃ₐ[A] Localization.Away y := by
  let f : A[X] := C y * X - C x
  let B := AdjoinRoot f
  let L := Localization.Away y
  let ι := algebraMap A B
  let τ := AdjoinRoot.root f
  have rel : ι y * τ = ι x := by
    have h := AdjoinRoot.eval₂_root f
    simpa [f,ι,τ,AdjoinRoot.algebraMap_eq,sub_eq_zero] using h
  have yi : IsUnit (ι y) := by
    obtain ⟨u,v,h⟩ := base
    apply isUnit_iff_exists_inv.mpr
    refine ⟨ι u * τ + ι v,?_⟩
    calc
      _ = ι u*(ι y*τ)+ι v*ι y := by ring
      _ = 1 := by rw [rel,← map_mul,← map_mul,← map_add,h,map_one]
  let ρ := algebraMap A L
  let invy : L := IsLocalization.Away.invSelf y
  have cancel : ρ y * invy = 1 := IsLocalization.Away.mul_invSelf y
  have hf : aeval (ρ x*invy) f=0 := by
    simp only [f,map_sub,map_mul,aeval_C,aeval_X,sub_eq_zero]
    change ρ y*(ρ x*invy)=ρ x
    rw [mul_left_comm,cancel,mul_one]
  let forward : B →ₐ[A] L := AdjoinRoot.liftHom f _ hf
  let backward : L →ₐ[A] B := {
    (IsLocalization.Away.lift y yi : L →+* B) with
    commutes' := fun a => IsLocalization.Away.lift_eq y yi a }
  have fixed : backward (forward τ)=τ := by
    apply yi.mul_right_inj.mp
    change ι y * backward (AdjoinRoot.liftHom f _ hf (AdjoinRoot.root f)) = _
    rw [AdjoinRoot.liftHom_root,← backward.commutes y,← map_mul]
    change backward (ρ y*(ρ x*invy)) = backward (ρ y)*τ
    rw [mul_left_comm,cancel,mul_one,backward.commutes,backward.commutes]
    exact rel.symm
  have left : backward.comp forward = AlgHom.id A B := AdjoinRoot.algHom_ext fixed
  have right : Function.RightInverse backward forward := by
    have eq : (forward.comp backward).toRingHom = RingHom.id L := by
      apply IsLocalization.ringHom_ext (Submonoid.powers y)
      apply RingHom.ext
      intro a
      change forward (backward (algebraMap A L a)) = algebraMap A L a
      rw [backward.commutes,forward.commutes]
    exact fun a => DFunLike.congr_fun eq a
  exact AlgEquiv.ofAlgHom forward backward (AlgHom.ext right) left

/-- The universal final equation, localized further at any set of parameter
    denominators, is reduced. The ordinary closed fiber may still be nonreduced. -/
theorem graph_localization_reduced {A : Type*} [CommRing A] [IsReduced A] (x y : A)
    (base : IsCoprime x y) (D : Submonoid (AdjoinRoot (C y * X - C x))) :
    IsReduced (Localization D) := by
  let e := graphEquivAway x y base
  letI : IsReduced (AdjoinRoot (C y * X - C x)) := isReduced_of_injective e e.injective
  infer_instance

#print axioms graphEquivAway
#print axioms graph_localization_reduced

#print axioms grid_detects
#print axioms pencilOf_goodTimes
#print axioms coordinateRing_reduced
end
end WTensor.BinaryCover
