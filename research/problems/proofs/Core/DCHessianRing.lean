import Core.ModFourArrowJetGrowth
import Mathlib.RingTheory.WittVector.Complete
import Mathlib.RingTheory.WittVector.DiscreteValuationRing

namespace DCHessian
noncomputable section
open Matrix
abbrev Fld := AlgebraicClosure (ZMod 2)
abbrev DVR := WittVector 2 Fld
abbrev Ring4 := DVR ⧸ Ideal.span {(4:DVR)}
abbrev mk4 := Ideal.Quotient.mk (Ideal.span {(4:DVR)})
abbrev residue := (WittVector.constantCoeff : DVR →+* Fld)

theorem four_zero : (4:Ring4)=0 := by
  change mk4 4=0; exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))

def red : Ring4 →+* Fld := Ideal.Quotient.lift _ residue (by
  intro x hx; obtain ⟨y,rfl⟩ := Ideal.mem_span_singleton.mp hx
  change residue (4*y)=0
  rw [map_mul, map_ofNat, show (4:Fld)=2*2 by norm_num,show (2:Fld)=0 from CharP.cast_eq_zero Fld 2] <;> simp)

theorem red_mk (x : DVR) : red (mk4 x)=residue x := rfl

theorem residue_surj : Function.Surjective residue := WittVector.constantCoeff_surjective 2

theorem red_surj : Function.Surjective red := by
  intro y; obtain ⟨x,rfl⟩ := residue_surj y; exact ⟨mk4 x,rfl⟩

theorem red_unit (x : Ring4) (h : red x≠0) : IsUnit x := by
  obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective (I:=Ideal.span {(4:DVR)}) x
  exact (WittVector.isUnit_of_coeff_zero_ne_zero a h).map mk4

theorem red_even {x : Ring4} (h : red x=0) : ∃ y,x=2*y := by
  obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective (I:=Ideal.span {(4:DVR)}) x
  obtain ⟨b,hb⟩ := Ideal.mem_span_singleton.mp ((WittVector.mem_span_p_iff_coeff_zero_eq_zero a).mpr h)
  use mk4 b; change mk4 a=_; rw [hb,map_mul]; rfl

theorem two_equal {x y : Ring4} (h : red x=red y) : 2*x=2*y := by
  obtain ⟨b,hb⟩ := red_even (x:=x-y) (by rw [map_sub,h,sub_self])
  linear_combination 2*hb+b*four_zero

abbrev lift (x : Ring4) : DVR := (Ideal.Quotient.mk_surjective (I:=Ideal.span {(4:DVR)}) x).choose
theorem lift_spec (x : Ring4) : mk4 (lift x)=x :=
  (Ideal.Quotient.mk_surjective (I:=Ideal.span {(4:DVR)}) x).choose_spec

/-- Count the two blocks in the inner dimension of a factorization. The second
block is specified by its half before reduction. -/
theorem both_width {I J T : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [Fintype T] [DecidableEq T] (H : Matrix (I ⊕ J) (I ⊕ J) Ring4) (B : Matrix J J Ring4)
    (unitA : ((H.submatrix Sum.inl Sum.inl).map red).det≠0)
    (unitB : (B.map red).det≠0)
    (cross : ∀ i j, red (H (.inl i) (.inr j))=0 ∧ red (H (.inr j) (.inl i))=0)
    (even : ∀ i j,H (.inr i) (.inr j)=2*B i j)
    (U : Matrix (I ⊕ J) T Ring4) (V : Matrix T (I ⊕ J) Ring4) (fac : U*V=H) :
    Fintype.card I + Fintype.card J ≤ Fintype.card T := by
  choose b hb using fun j i => red_even (cross i j).2
  let W : Matrix (I ⊕ J) (I ⊕ J) Ring4 := fromBlocks (H.submatrix Sum.inl Sum.inl)
    (H.submatrix Sum.inl Sum.inr) (Matrix.of b) B
  let C := W.map lift
  let flag : I ⊕ J → Bool := Sum.elim (fun _=>false) (fun _=>true)
  have wproj (i j) : mk4 (C i j)=W i j := lift_spec _
  have res (i j) : residue (C i j)=red (W i j) := by rw [←red_mk,wproj]
  have eqn : C.map residue=fromBlocks ((H.submatrix Sum.inl Sum.inl).map red) 0
      ((Matrix.of b).map red) (B.map red) := by
    ext (i|i) (j|j) : 2 <;> change residue (C _ _)=_ <;> rw [res]
    · rfl
    · exact (cross i j).1
    · rfl
    · rfl
  have inv : (C.map residue).det≠0 := by rw [eqn,det_fromBlocks_zero₁₂]; exact mul_ne_zero unitA unitB
  have match' : U*V=(diagonal (fun i => if flag i then (2:DVR) else 1)*C).map mk4 := by
    rw [fac]; ext (i|i) (j|j) : 2 <;> simp [Matrix.map_apply,diagonal_mul,flag,wproj,W,hb,even] <;> rfl
  have bound := ModFourGrowth.quotient_pivot_width residue (by change residue (2:DVR)=0; rw [map_ofNat]; exact CharP.cast_eq_zero Fld 2) (WittVector.p_nonzero 2 Fld)
    flag C inv U V match'
  simpa using bound
end
end DCHessian
