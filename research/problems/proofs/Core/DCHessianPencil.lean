import Core.DCHessianNormalize
namespace DCHessian
noncomputable section
open Matrix Polynomial Finset
variable {ι J : Type*} [Fintype ι] [DecidableEq ι] {n m : ℕ}

/-- Expose the whole polynomial along each affine line, including after
extension of coefficients and relabeling of the input variables. -/
theorem pencil_lines {S : Type*} [CommRing S] (f : ZMod 4 →+* S) (e : ι ≃ Fin n) (has : ModFourDC.HasSize (ModFourDC.generic (ZMod 4) n).permanent m)
    (a : Mat ι S) :
    ∃ B : Mat (Fin m) S,∃ G : Mat ι S →ₗ[S] Mat (Fin m) S,
      ∀ y,(line B (G y)).det=(line a y).permanent := by
  classical
  obtain ⟨M,aff,eqn⟩ := has
  let v (p : ModFourDC.Ix n) := (e.symm p.1,e.symm p.2)
  let c (i j : Fin m) (p : ModFourDC.Ix n) := f ((M i j).coeff (Finsupp.single p 1))
  let B : Mat (Fin m) S := fun i j => f ((M i j).coeff 0) + ∑ p,c i j p*a (v p).1 (v p).2
  let G : Mat ι S →ₗ[S] Mat (Fin m) S := {
    toFun y i j := ∑ p,c i j p*y (v p).1 (v p).2
    map_add' y z := by ext i j; simp [mul_add,sum_add_distrib]; rfl
    map_smul' t y := by ext i j; simp [smul_eq_mul,mul_left_comm,←mul_sum]; rfl }
  refine ⟨B,G,fun y => ?_⟩
  let p := line a y
  let ev := MvPolynomial.eval₂Hom (C.comp f) (fun i : ModFourDC.Ix n => p (v i).1 (v i).2)
  have entries : M.map ev=line B (G y) := by
    ext i j : 1
    have h := congrArg ev (DCAudit.affine_coefficients (M i j) (aff i j))
    change ev (M i j)=_; rw [h]
    simp only [ev,map_add,map_sum,map_mul,MvPolynomial.eval₂Hom_C,MvPolynomial.eval₂Hom_X',RingHom.comp_apply]
    change C (f ((M i j).coeff 0))+∑ x,C (c i j x)*(C (a (v x).1 (v x).2)+X*C (y (v x).1 (v x).2))=C (f ((M i j).coeff 0)+∑ x,c i j x*a (v x).1 (v x).2)+X*C (∑ x,c i j x*y (v x).1 (v x).2)
    simp only [map_add,map_sum,map_mul,mul_add,sum_add_distrib,mul_sum,add_assoc]
    congr 2; apply sum_congr rfl; intro x _; ring
  have gen : (ModFourDC.generic (ZMod 4) n).map ev=p.submatrix e.symm e.symm := by
    ext i j : 1; simp [ModFourDC.generic,Matrix.map_apply,ev,v]
  rw [←entries]; calc _ = ev M.det := (ev.map_det M).symm
                      _ = _ := by
                        rw [eqn,←DCAudit.map_permanent,gen]
                        unfold Matrix.permanent
                        apply Fintype.sum_equiv e.symm.permCongr; intro σ
                        apply Fintype.prod_equiv e.symm; intro i
                        simp [Equiv.permCongr_apply,p]

private theorem eval0 {α : Type*} (A H : Mat α Ring4) :
    (line A H).map (evalRingHom 0)=A := by ext i j : 1; simp [line,Matrix.map_apply,smul_eq_mul]

/-- A smooth zero supplies a unit cofactor over the residue field by the
linear jet alone. No global statement about the singular locus is needed. -/
theorem smooth_width (e : ι ≃ Fin n) (has : ModFourDC.HasSize (ModFourDC.generic (ZMod 4) n).permanent m)
    (a : Mat ι Ring4) (zero : a.permanent=0) (v : Mat ι Ring4)
    (smooth : red ((line a v).permanent.coeff 1)≠0) (Y : J → Mat ι Ring4) :
    ∃ (T : Type) (_ : Fintype T), Fintype.card T=2*m ∧
      ∃ (U : Matrix J T Ring4) (V : Matrix T J Ring4),∀ i j,(U*V) i j=polar (perQ a) (Y i) (Y j) := by
  classical
  let f : ZMod 4 →+* Ring4 := ZMod.castHom (m:=ringChar Ring4) (ringChar.dvd (show ((4:ℕ):Ring4)=0 from four_zero)) _
  obtain ⟨B,G,rep⟩ := pencil_lines f e has a
  have bz : B.det=0 := by
    have eqn := congrArg (evalRingHom (0:Ring4)) (rep 0)
    rw [(evalRingHom (0:Ring4)).map_det,←DCAudit.map_permanent] at eqn
    change ((line B (G 0)).map (evalRingHom 0)).det=_ at eqn
    rw [eval0] at eqn; exact eqn.trans (by rw [eval0,zero])
  have bb : (B.map red).det=0 := (red.map_det B).symm.trans (by rw [bz,map_zero])
  have small : ¬ 2 ≤ m-(B.map red).rank := by
    intro h
    have dv := (DCAudit.rank_order (B.map red) 2).mpr (by simpa using h) ((G v).map red)
    have vanish := X_pow_dvd_iff.mp dv 1 (by decide)
    apply smooth
    rw [←rep,←Polynomial.coeff_map]
    change ((Polynomial.mapRingHom red) (line B (G v)).det).coeff 1=0
    rw [(Polynomial.mapRingHom red).map_det]
    change (((line B (G v)).map (Polynomial.mapRingHom red)).det).coeff 1=0
    rw [line_map]; exact vanish
  have lt := DCAudit.det_rank_drop _ bb
  obtain ⟨s,d,P,Q,hm,punit,qunit,norm⟩ := normal_at B bz (by omega)
  let F : Mat ι Ring4 →ₗ[Ring4] Mat (Border s) Ring4 := {
    toFun y := P*((G y).submatrix d d)*Q
    map_add' y z := by simp [Matrix.submatrix_add,Matrix.mul_add,Matrix.add_mul]
    map_smul' t y := by simp [Matrix.submatrix_smul] }
  let u : Ring4ˣ := punit.unit*qunit.unit
  have jetc (y) : detQ (base s) (F y)=(u:Ring4)*perQ a y := by
    have tr : line (base s) (F y)=P.map C * (line B (G y)).submatrix d d * Q.map C := by
      rw [←norm]; simp [F,line,Matrix.map_mul (f:=C),Matrix.mul_add,Matrix.add_mul,
        Matrix.mul_smul,Matrix.smul_mul,Matrix.submatrix_add,Matrix.submatrix_smul]; rfl
    unfold detQ perQ; rw [tr,det_mul,det_mul,det_submatrix_equiv_self,rep]
    change ((C.mapMatrix P).det*_*(C.mapMatrix Q).det).coeff 2=_
    rw [←C.map_det,←C.map_det,coeff_mul_C,coeff_C_mul]; simp [u]; ring
  obtain ⟨p,q,pq⟩ := normal_width (fun i => F (Y i))
  let U := fromCols pᵀ qᵀ
  let V := fromRows q p
  refine ⟨_,inferInstance,?_,(↑u⁻¹ : Ring4) • U,V,?_⟩
  · simp [Fintype.card_sum,Fintype.card_option,hm,two_mul]
  · intro i j
    rw [Matrix.smul_mul,Matrix.smul_apply,smul_eq_mul]
    change (↑u⁻¹ : Ring4)*(fromCols pᵀ qᵀ*fromRows q p) i j=_
    rw [fromCols_mul_fromRows,←pq,polar,←map_add,jetc,jetc,jetc,←mul_sub,←mul_sub,
      ←mul_assoc,Units.inv_mul,one_mul]; rfl
end
end DCHessian
