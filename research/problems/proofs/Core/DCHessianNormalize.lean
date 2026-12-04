import Core.DCHessianJet
import Core.DCHessianRing
namespace DCHessian
noncomputable section
open Matrix Polynomial Finset
variable {m r : ℕ}

private theorem clear_border (Z : Mat (Border r) Ring4) (redZ : Z.map red=base r) (detZ : Z.det=0) :
    ∃ P Q : Mat (Border r) Ring4, IsUnit P.det ∧ IsUnit Q.det ∧ P*Z*Q=base r := by
  let B := Z.toBlocks₁₁
  let V := Z.toBlocks₁₂
  let U := Z.toBlocks₂₁
  let E := Z.toBlocks₂₂
  have eqn : Z=fromBlocks B V U E := (fromBlocks_toBlocks Z).symm
  have br : B.map red=1 := by
    ext i j : 1; exact congrFun (congrFun redZ (.inl i)) (.inl j)
  have bu : IsUnit B.det := red_unit _ (by rw [red.map_det]; change (B.map red).det≠0; rw [br,det_one]; exact one_ne_zero)
  let P := fromBlocks B⁻¹ 0 (-(U*B⁻¹)) (1 : Mat (Fin 1) Ring4)
  let Q := fromBlocks (1 : Mat (Fin r) Ring4) (-(B⁻¹*V)) 0 (1 : Mat (Fin 1) Ring4)
  have pu : IsUnit P.det := by
    dsimp only [P]; rw [det_fromBlocks_zero₁₂,det_one,mul_one,det_nonsing_inv]; exact bu.ringInverse
  have qu : IsUnit Q.det := by simp [Q,det_fromBlocks_zero₂₁]
  have form : P*Z*Q=fromBlocks (1:Mat (Fin r) Ring4) 0 0 (-(U*B⁻¹)*V+E) := by
    rw [eqn]; simp [P,Q,fromBlocks_multiply,B.nonsing_inv_mul bu,Matrix.mul_assoc]
  have dz : (P*Z*Q).det=0 := by simp [det_mul,detZ]
  rw [form,det_fromBlocks_zero₁₂,det_one,one_mul,det_fin_one] at dz
  have last : -(U*B⁻¹)*V+E=0 := by ext i j; fin_cases i; fin_cases j; exact dz
  exact ⟨P,Q,pu,qu,by rw [form,last]; rfl⟩

/-- A matrix of determinant zero whose reduction has corank one has a
split unit block over the original ring. All coordinate changes are constant. -/
theorem normal_at (B : Mat (Fin m) Ring4) (dz : B.det=0) (cor : m-(B.map red).rank=1) :
    ∃ (r : ℕ) (e : Border r ≃ Fin m) (P Q : Mat (Border r) Ring4),
      m=r+1 ∧ IsUnit P.det ∧ IsUnit Q.det ∧ P*(B.submatrix e e)*Q=base r := by
  let Bf := B.map red
  obtain ⟨p,q,e,hp,hq,eqn⟩ := Bf.exists_rank_normal_form
  generalize he : Fintype.card (Fin m)-Bf.rank=d at e eqn
  have : d=1 := he.symm.trans (by simpa [Bf] using cor); clear he; subst d
  let liftF (x : Fld) : Ring4 := (red_surj x).choose
  have ls (x) : red (liftF x)=x := (red_surj x).choose_spec
  let P := (p.map liftF).submatrix e.symm e.symm
  let Q := (q.map liftF).submatrix e.symm e.symm
  let X := B.submatrix e.symm e.symm
  let Z := P*X*Q
  have remove (v : Mat (Fin m) Fld) : (v.map liftF).map red=v := by ext i j; exact ls _
  have du (v : Mat (Fin m) Fld) (unit : IsUnit v) :
      IsUnit ((v.map liftF).submatrix e.symm e.symm).det := by
    rw [det_submatrix_equiv_self]; apply red_unit
    rw [red.map_det]; change ((v.map liftF).map red).det≠0
    rw [remove]; exact ((Matrix.isUnit_iff_isUnit_det _).mp unit).ne_zero
  have zr : Z.map red=base Bf.rank := by
    have z : Z=((p.map liftF)*B*(q.map liftF)).submatrix e.symm e.symm := by
      simp only [Z,P,Q,X,Matrix.submatrix_mul_equiv]
    rw [z,←Matrix.submatrix_map,Matrix.map_mul,Matrix.map_mul,remove,remove]
    change (p*Bf*q).submatrix e.symm e.symm=_
    rw [eqn]; ext i j : 1; simp [base]
  have zd : Z.det=0 := by simp [Z,X,det_mul,det_submatrix_equiv_self,dz]
  obtain ⟨p',q',p'u,q'u,ok⟩ := clear_border Z zr zd
  have lt := DCAudit.det_rank_drop Bf (by change (red.mapMatrix B).det=0; rw [←red.map_det,dz,map_zero])
  refine ⟨_,e.symm,p'*P,Q*q',?_,by rw [det_mul]; exact p'u.mul (du p hp),
    by rw [det_mul]; exact (du q hq).mul q'u,?_⟩
  · change m-Bf.rank=1 at cor; omega
  · simpa only [Z,X,Matrix.mul_assoc] using ok
end
end DCHessian
