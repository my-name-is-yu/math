import BinaryCut
import BinaryPencilChart

open scoped BigOperators Polynomial TensorProduct
open Polynomial

universe u
namespace WTensor.BinaryCover
noncomputable section
open scoped Classical
variable {K : Type u} [Field K]

/-- A normalized input block, with the pole placed at zero. -/
structure AffineBlock (K : Type u) [Field K] where
  n : ℕ
  δ : ℕ
  g : K[X]
  q : K[X]
  L : K[X]
  monic : g.Monic
  dg : g.natDegree=n+1
  dq : q.natDegree≤n
  hq : q.coeff 0 ≠ 0
  dl : L.natDegree≤δ
  cop : IsCoprime g q

def AffineBlock.pencil (b : AffineBlock K) : Pencil K := pencilOf b.n b.δ b.g b.q b.L b.hq

def Slots : List (AffineBlock K) → Type u
  | [] => PEmpty
  | _::bs => Option (Slots bs)

instance slotsFinite : (bs : List (AffineBlock K)) → Fintype (Slots bs)
  | [] => inferInstanceAs (Fintype PEmpty)
  | _::bs => by letI := slotsFinite bs;exact inferInstanceAs (Fintype (Option (Slots bs)))

def slotBlock : (bs : List (AffineBlock K)) → Slots bs → AffineBlock K
  | [], i => i.elim
  | b::bs, i => i.elim b (slotBlock bs)

private theorem poly_mem {R : Type*} [CommRing R] {A : Type*} [CommRing A] [Algebra R A]
    [Algebra K A] (S : Subalgebra K A) (hr : ∀ r : R, algebraMap R A r ∈ S)
    {z : A} (hz : z ∈ S) (p : R[X]) : aeval z p ∈ S := by
  rw [aeval_def,eval₂_eq_sum]
  apply Subalgebra.sum_mem
  intro j _
  exact S.mul_mem (hr _) (S.pow_mem hz _)

/-- For each homomorphism, exhibit coordinates for its entire image, including
    how the two products evaluate. This uses the polynomial generators before
    the cut, so generation descends to every quotient. -/
theorem presentation_image (bs : List (AffineBlock K)) {A : Type u} [CommRing A]
    [Algebra K A] [Algebra K[X] A] [IsScalarTower K K[X] A]
    (f : (coordinateRing (bs.map AffineBlock.pencil)).carrier →ₐ[K[X]] A) :
    ∃ z : Slots bs → A,
      (∀ i, aeval (z i) (slotBlock bs i).g = algebraMap K[X] A X*aeval (z i) (slotBlock bs i).q) ∧
      (∏ i, aeval (z i) (slotBlock bs i).L) = f (coordinateRing (bs.map AffineBlock.pencil)).ell ∧
      (∏ i,(z i)^(slotBlock bs i).δ) = f (coordinateRing (bs.map AffineBlock.pencil)).pole ∧
      ∀ S : Subalgebra K A, algebraMap K[X] A X ∈ S → (∀ i, z i ∈ S) →
        ∀ y, f y ∈ S := by
  classical
  have constants (S : Subalgebra K A) (ht : algebraMap K[X] A X ∈ S) (p : K[X]) :
      algebraMap K[X] A p ∈ S := by
    have h := poly_mem S S.algebraMap_mem ht p
    rwa [aeval_algebraMap_apply,aeval_X_left] at h
  induction bs with
  | nil =>
    refine ⟨fun i => i.elim,fun i => i.elim,?_,?_,?_⟩
    · change (∏ i : PEmpty, _) = f 1
      simp
    · change (∏ i : PEmpty, _) = f 1
      simp
    · intro S ht _ p
      exact (f.commutes p) ▸ constants S ht p
  | cons b bs ih =>
    let p := b.pencil
    let R := coordinateRing (bs.map AffineBlock.pencil)
    let fL : AdjoinRoot p.equation →ₐ[K[X]] A := f.comp Algebra.TensorProduct.includeLeft
    let fR : R.carrier →ₐ[K[X]] A := f.comp Algebra.TensorProduct.includeRight
    let x := fL (AdjoinRoot.root p.equation)
    obtain ⟨zs,loc,ell,pole,gen⟩ := ih fR
    have prod_map (a : AdjoinRoot p.equation) (b : R.carrier) :
        f (a ⊗ₜ[K[X]] b)=fL a*fR b := by
      change f (a ⊗ₜ[K[X]] b)=f (a ⊗ₜ[K[X]] 1)*f (1 ⊗ₜ[K[X]] b)
      rw [← map_mul,Algebra.TensorProduct.tmul_mul_tmul,mul_one,one_mul]
    refine ⟨fun i => i.elim x zs,?_,?_,?_,?_⟩
    · intro i
      cases i with
      | some j => exact loc j
      | none =>
        have root := AdjoinRoot.aeval_algHom_eq_zero p.equation fL
        change aeval x p.equation = 0 at root
        rw [show p.equation = _ from pencilOf_equation _ _ _ _ _ b.monic b.dg b.dq b.hq] at root
        change aeval x (b.g.map (algebraMap K K[X]) - C X * b.q.map (algebraMap K K[X])) = 0 at root
        simpa only [map_sub,map_mul,aeval_C,aeval_map_algebraMap,sub_eq_zero] using root
    · change (∏ i : Option (Slots bs), _) = _
      rw [Fintype.prod_option]
      change aeval x b.L * (∏ i, aeval (zs i) (slotBlock bs i).L) = f (_ ⊗ₜ[K[X]] _)
      rw [ell,prod_map]
      congr 1
      have repr := BinaryBlock.coefficientsPoly_repr b.L b.dl
      conv_lhs => rw [← repr]
      change _ = fL (∑ j : Fin (b.δ+1), (C (b.L.coeff j) : K[X]) • AdjoinRoot.root p.equation^j.val)
      simp only [BinaryBlock.coefficientsPoly,map_sum,map_mul,aeval_C,map_pow,aeval_X,map_smul,
        Algebra.smul_def,x]
      congr 1
      funext j
      rw [fL.commutes,IsScalarTower.algebraMap_apply K K[X] A];rfl
    · change (∏ i : Option (Slots bs), _) = _
      rw [Fintype.prod_option]
      change x^b.δ*(∏ i,(zs i)^(slotBlock bs i).δ)=f (_ ⊗ₜ[K[X]] _)
      rw [pole,prod_map]
      exact congrArg (· * _) (map_pow fL _ _).symm
    · intro S ht hz y
      have hx : x ∈ S := hz none
      have hr := gen S ht fun i => hz (some i)
      have hl (a : AdjoinRoot p.equation) : fL a ∈ S := by
        obtain ⟨P,rfl⟩ := AdjoinRoot.mk_surjective a
        rw [← AdjoinRoot.aeval_eq,← aeval_algHom_apply]
        exact poly_mem S (constants S ht) hx P
      change f y ∈ S
      induction y using TensorProduct.induction_on with
      | zero => rw [map_zero]; exact S.zero_mem
      | tmul a b => rw [prod_map]; exact S.mul_mem (hl a) (hr b)
      | add a b ha hb => rw [map_add];exact S.add_mem ha hb

def cutSize (bs : List (AffineBlock K)) : ℕ :=
  let ps := bs.map AffineBlock.pencil
  dimension ps + (ps.map (fun p => p.excess*(dimension ps/p.dim))).sum

abbrev CutAlgebra (bs : List (AffineBlock K)) (e : K) :=
  (coordinateRing (bs.map AffineBlock.pencil)).carrier ⧸ Ideal.span ({finalEquation (bs.map AffineBlock.pencil) e} : Set _)

def BaseFree (bs : List (AffineBlock K)) : Prop := ∀ (t : K) (z : Slots bs → K),
  (∀ i, (slotBlock bs i).g.eval (z i) = t*(slotBlock bs i).q.eval (z i)) →
  t*(∏ i, (z i)^(slotBlock bs i).δ)=0 → (∏ i,(slotBlock bs i).L.eval (z i)) ≠ 0

/-- The actual algebra used to compute the length splits into exactly N
    copies of the ground field. The same bad set works for all its points. -/
theorem normalized_cut_points [IsAlgClosed K] [CharZero K] (bs : List (AffineBlock K))
    (free : BaseFree bs) : ∃ bad : Finset K, ∀ e ∉ bad,
    Nonempty (CutAlgebra bs e ≃ₐ[K] (Fin (cutSize bs) → K)) := by
  classical
  let B := slotBlock bs
  let pole := fun i => (X : K[X])^(B i).δ
  obtain ⟨bad,split⟩ := cofinite_split_cut (fun i => (B i).g) (fun i => (B i).q)
    (fun i => (B i).L) pole
    (fun i => by dsimp only;rw [(B i).dg];exact Nat.lt_succ_of_le (B i).dq)
    (fun i => (B i).cop) (fun i => pow_ne_zero _ X_ne_zero) (by simpa [BaseFree,pole,B] using free)
  refine ⟨insert 0 bad,fun e he => ?_⟩
  have en : e ≠ 0 := fun h => he (h ▸ Finset.mem_insert_self ..)
  let ps := bs.map AffineBlock.pencil
  let ideal := Ideal.span ({finalEquation ps e} : Set _)
  let A := CutAlgebra bs e
  let f := Ideal.Quotient.mkₐ K[X] ideal
  let t := algebraMap K[X] A X
  have length : Module.finrank K A=cutSize bs := fiber_length ps en
  have dim_pos (ps : List (Pencil K)) : 0<dimension ps := by
    induction ps with
    | nil => exact Nat.zero_lt_one
    | cons p ps ih => exact Nat.mul_pos (Nat.zero_lt_succ _) ih
  haveI : FiniteDimensional K A := Module.finite_of_finrank_pos (by
    rw [length];exact Nat.add_pos_left (dim_pos ps) _)
  obtain ⟨z,loc,ell,po,gen⟩ := presentation_image bs f
  let coord := fun v : Option (Slots bs) => v.elim t z
  have generate : Algebra.adjoin K (Set.range coord)=⊤ := by
    apply top_unique
    intro y _
    obtain ⟨x,rfl⟩ := Ideal.Quotient.mkₐ_surjective K[X] ideal y
    exact gen _ (Algebra.subset_adjoin (Set.mem_range_self none))
      (fun i => Algebra.subset_adjoin (Set.mem_range_self (some i))) x
  have cut : (∏ i,aeval (z i) (B i).L) = algebraMap K A e*t*∏ i,aeval (z i) (pole i) := by
    have eq : f (finalEquation ps e)=0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
    rw [finalEquation,map_sub,map_smul,sub_eq_zero] at eq
    simp only [pole,map_pow,aeval_X]
    rw [ell,po,eq,Algebra.smul_def,map_mul]
    rw [IsScalarTower.algebraMap_apply K K[X] A e]
    rfl
  have h := split e (fun h => he (Finset.mem_insert_of_mem h)) A t z generate loc cut
  rwa [length] at h

#print axioms presentation_image
#print axioms normalized_cut_points
end
end WTensor.BinaryCover
