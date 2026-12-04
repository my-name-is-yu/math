import Mathlib

namespace ModFourGrowth
open Finset Matrix
noncomputable section
variable {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]

/-- Polynomial first-order remainder; e is arbitrary, not required to be a unit. -/
theorem det_linear_remainder
    (L H : Matrix ι ι R) (e : R) :
    ∃ z : R,(L+e • H).det = L.det+e*(L.adjugate*H).trace+e^2*z := by
  classical
  let f := (Matrix.detRowAlternating : (ι → R) [⋀^ι]→ₗ[R] R).toMultilinearMap
  let x : ι → ι → R := fun i => L i
  let y : ι → ι → R := fun i => H i
  have high (s : Finset ι) (hs : 2 ≤ s.card) : e^2 ∣ f (s.piecewise (e • y) x) := by
    let b := s.piecewise y x
    have rep : s.piecewise (e • y) x = s.piecewise (fun i => e • b i) b := by
      funext i
      by_cases hi : i∈s <;> simp [hi,b]
    rw [rep,f.map_piecewise_smul]
    simp only [prod_const,smul_eq_mul]
    exact dvd_mul_of_dvd_left (pow_dvd_pow e hs) _
  have sumD := Finset.dvd_sum (s:=univ.filter fun s : Finset ι => 2 ≤ s.card)
    (fun s hs => high s (mem_filter.mp hs).2)
  obtain ⟨z,hz⟩ := sumD
  refine ⟨z,?_⟩
  change f (x+e • y)=_
  rw [f.map_add_eq_map_add_linearDeriv_add,hz,map_smul]
  change L.det+e*_+_=L.det+e*_+_
  congr 3
  rw [MultilinearMap.linearDeriv_apply,Matrix.trace_mul_comm]
  apply sum_congr rfl
  intro i _
  change (L.updateRow i (H i)).det = (H*L.adjugate) i i
  rw [← Matrix.cramer_transpose_apply, Matrix.cramer_eq_adjugate_mulVec,←Matrix.adjugate_transpose]
  simp [Matrix.mulVec,dotProduct,Matrix.mul_apply,mul_comm]

/-- First-order determinant identity over a square-zero direction in any commutative ring. -/
theorem det_square_zero (L H : Matrix ι ι R) (e : R) (he : e^2=0) :
    (L+e • H).det = L.det+e*(L.adjugate*H).trace := by
  obtain ⟨z,h⟩ := det_linear_remainder L H e
  simpa only [he,zero_mul,add_zero] using h

def oddPart (X : Matrix ι ι R) : R :=
  ∑ σ : Equiv.Perm ι, if Equiv.Perm.sign σ = -1 then ∏ i, X (σ i) i else 0

theorem permanent_det_odd (X : Matrix ι ι R) :
    X.permanent=X.det+2*oddPart X := by
  rw [Matrix.permanent,Matrix.det_apply',oddPart,Finset.mul_sum,←Finset.sum_add_distrib]
  apply sum_congr rfl
  intro σ _
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h|h <;> simp [h]; ring

theorem odd_lift_equation {κ : Type*} [Fintype κ] [DecidableEq κ]
    (X : Matrix ι ι R) (L H : Matrix κ κ R) (four : (2:R)^2=0)
    (rep : (L+(2:R) • H).det=X.permanent) :
    2*oddPart X = L.det-X.det+2*(L.adjugate*H).trace := by
  rw [det_square_zero L H 2 four,permanent_det_odd] at rep
  linear_combination -rep

#print axioms det_square_zero
#print axioms permanent_det_odd
#print axioms odd_lift_equation
end
end ModFourGrowth

namespace ModFourGrowth
open MvPolynomial Matrix
abbrev reduction : ZMod 4 →+* ZMod 2 := ZMod.castHom (by decide : 2 ∣ 4) _
abbrev P4 (σ : Type*) := MvPolynomial σ (ZMod 4)

theorem cancel_double {σ : Type*} (p q : P4 σ) (h : 2*p=2*q) :
    MvPolynomial.map reduction p = MvPolynomial.map reduction q := by
  ext d
  simp only [MvPolynomial.coeff_map]
  have cancel : ∀ a b : ZMod 4, 2*a=2*b → reduction a=reduction b := by decide
  apply cancel
  have h' := congrArg (MvPolynomial.coeff d) h
  change MvPolynomial.coeff d (C 2*p) = MvPolynomial.coeff d (C 2*q) at h'
  simpa only [MvPolynomial.coeff_C_mul] using h'

/-- A half-difference records the carry made by the chosen coefficient lift.
The conclusion is equality of polynomials over F₂, including in affine variables. -/
theorem odd_mod_two {σ ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (X : Matrix ι ι (P4 σ)) (L H : Matrix κ κ (P4 σ)) (carry : P4 σ)
    (lift : L.det-X.det=2*carry)
    (rep : (L+(2:P4 σ) • H).det=X.permanent) :
    MvPolynomial.map reduction (oddPart X) =
      MvPolynomial.map reduction (carry+(L.adjugate*H).trace) := by
  apply cancel_double
  have four : (2:P4 σ)^2=0 := by
    have e := congrArg (C : ZMod 4 →+* P4 σ) (show (2:ZMod 4)^2=0 by decide)
    simpa only [map_pow,map_ofNat,map_zero] using e
  rw [odd_lift_equation X L H four rep,lift,mul_add]

#print axioms cancel_double
#print axioms odd_mod_two
end ModFourGrowth

namespace ModFourGrowth
open Matrix
/-- Inner dimension of an arbitrary lift of a unit/even-pivot matrix.
The rows indexed by b=true carry a factor two; a multiple of four can
change their quotients only by an even amount. -/
theorem pivot_width {S F ι κ : Type*} [CommRing S] [IsDomain S] [Field F]
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (red : S →+* F) (red2 : red 2=0) (nz : (2:S)≠0)
    (b : ι → Bool) (C E : Matrix ι ι S) (U : Matrix ι κ S) (V : Matrix κ ι S)
    (coeff : U*V=diagonal (fun i => if b i then (2:S) else 1)*C+(4:S) • E)
    (invert : (C.map red).det≠0) : Fintype.card ι ≤ Fintype.card κ := by
  let d (i : ι) : S := if b i then 2 else 1
  let W : Matrix ι ι S := Matrix.of fun i j => C i j+(if b i then (2:S) else 4)*E i j
  have fac : U*V=diagonal d*W := by
    rw [coeff]
    ext i j
    cases e : b i <;> simp [d,W,diagonal_mul,e]; ring
  have red4 : red 4=0 := by
    rw [show (4:S)=2*2 by norm_num,map_mul,red2,zero_mul]
  have equal : W.map red=C.map red := by
    ext i j
    cases e : b i <;> simp [W,e,red2,red4]
  have detW : W.det≠0 := by
    intro zero
    apply invert
    rw [←equal]
    change (red.mapMatrix W).det=0
    rw [←red.map_det,zero,map_zero]
  have detD : (diagonal d).det≠0 := by
    rw [det_diagonal]
    apply Finset.prod_ne_zero_iff.mpr
    intro i _
    cases e : b i <;> simp [d,e,nz]
  have nonzero : (U*V).det≠0 := by
    rw [fac,det_mul]
    exact mul_ne_zero detD detW
  calc
    _ = (U*V).rank := (rank_of_det_mem_nonZeroDivisors (mem_nonZeroDivisors_of_ne_zero nonzero)).symm
    _ ≤ U.rank := rank_mul_le_left _ _
    _ ≤ _ := rank_le_card_width _

#print axioms pivot_width
end ModFourGrowth

namespace ModFourGrowth
open Matrix
noncomputable section
/-- Version of the width bound directly over S/(4), for any integral domain S
with a residue-field map of characteristic two and 2 nonzero in S. -/
theorem quotient_pivot_width {S F ι κ : Type*} [CommRing S] [IsDomain S] [Field F]
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (red : S →+* F) (red2 : red 2=0) (nz : (2:S)≠0)
    (b : ι → Bool) (C : Matrix ι ι S) (invert : (C.map red).det≠0)
    (U : Matrix ι κ (S ⧸ Ideal.span {(4:S)}))
    (V : Matrix κ ι (S ⧸ Ideal.span {(4:S)}))
    (fac : U*V=(diagonal (fun i => if b i then (2:S) else 1)*C).map
      (Ideal.Quotient.mk (Ideal.span {(4:S)}))) : Fintype.card ι ≤ Fintype.card κ := by
  classical
  let I : Ideal S := Ideal.span {(4:S)}
  let f := Ideal.Quotient.mk I
  let u : Matrix ι κ S := U.map (fun x => (Ideal.Quotient.mk_surjective (I:=I) x).choose)
  let v : Matrix κ ι S := V.map (fun x => (Ideal.Quotient.mk_surjective (I:=I) x).choose)
  have uf : u.map f=U := by ext i j; exact (Ideal.Quotient.mk_surjective (I:=I) (U i j)).choose_spec
  have vf : v.map f=V := by ext i j; exact (Ideal.Quotient.mk_surjective (I:=I) (V i j)).choose_spec
  let D := diagonal (fun i => if b i then (2:S) else 1)*C
  have same : (u*v).map f=D.map f := by rw [Matrix.map_mul,uf,vf]; exact fac
  have entry (i j : ι) : (4:S) ∣ ((u*v) i j-D i j) := by
    apply Ideal.mem_span_singleton.mp
    apply (Ideal.Quotient.eq_zero_iff_mem (I:=I)).mp
    change f ((u*v) i j-D i j)=0
    rw [map_sub,sub_eq_zero]
    exact congrFun (congrFun same i) j
  choose E hE using entry
  apply pivot_width red red2 nz b C (Matrix.of E) u v _ invert
  ext i j
  exact sub_eq_iff_eq_add'.mp (hE i j)

#print axioms quotient_pivot_width
end
end ModFourGrowth
