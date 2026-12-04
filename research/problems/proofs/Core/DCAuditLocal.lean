import Core.DCAuditBridge
namespace DCAudit
noncomputable section
open Matrix MvPolynomial Finset
abbrev Four := ZMod 4
abbrev Two := ZMod 2
abbrev Vars := ModFourDC.Ix 3
abbrev Poly4 := MvPolynomial Vars Four
abbrev M3 (R : Type*) := Sq 3 R

def atZero : Poly4 →+* Two :=
  eval₂Hom ModFourDC.reduce4 (fun _ => 0)

private theorem schur_cross {i j R : Type*} [Fintype i] [DecidableEq i] [Fintype j] [DecidableEq j]
    [CommRing R] (A : Mat i R) (B : Matrix i j R) (C' : Matrix j i R) (D : Mat j R) :
    A.det^Fintype.card j*(fromBlocks A B C' D).det=
      A.det*(A.det • D-C'*A.adjugate*B).det := by
  let S := A.det • D-C'*A.adjugate*B
  let T : Mat (i ⊕ j) R := fromBlocks 1 0 (-(C'*A.adjugate)) (A.det • 1)
  have eqn : T*(fromBlocks A B C' D)=fromBlocks A B 0 S := by
    simp [T,fromBlocks_multiply,Matrix.mul_assoc,Matrix.adjugate_mul,Matrix.mul_smul,
      S,sub_eq_add_neg,add_comm]
  have h := congrArg Matrix.det eqn
  simpa [T,det_fromBlocks_zero₁₂,det_fromBlocks_zero₂₁,det_smul] using h

/-- Local presentation of the germ. Units are certified by their value at the origin mod two. -/
structure LocalData (d : ℕ) where
  S : Sq d Poly4
  a : Poly4
  b : Poly4
  ua : atZero a=1
  ub : atZero b=1
  zero : S.map atZero=0
  eqn : b*S.det=a*(ModFourDC.generic Four 3).permanent

private def lift (x : Two) : Poly4 := MvPolynomial.C ((x.val:ℕ):Four)

private theorem reduce_lift (x : Two) : atZero (lift x)=x := by
  simp [atZero,lift]

theorem local_data {m : ℕ} (M : Sq m Poly4)
    (hM : M.det=(ModFourDC.generic Four 3).permanent) :
    Nonempty (LocalData (m-(M.map atZero).rank)) := by
  classical
  let L := M.map atZero
  suffices out : Nonempty (LocalData (Fintype.card (Fin m) - L.rank)) by simpa [L] using out
  obtain ⟨P,Q,e,hP,hQ,h⟩ := L.exists_rank_normal_form
  let U := P.map lift
  let V := Q.map lift
  let T := (U*M*V).submatrix e.symm e.symm
  let A := T.submatrix Sum.inl Sum.inl
  let B := T.submatrix Sum.inl Sum.inr
  let C' := T.submatrix Sum.inr Sum.inl
  let D := T.submatrix Sum.inr Sum.inr
  have hT : fromBlocks A B C' D=T := by ext i j; cases i <;> cases j <;> rfl
  have L1 : U.map atZero=P := by ext; simp [U,reduce_lift]
  have L2 : V.map atZero=Q := by ext; simp [V,reduce_lift]
  have norm : T.map atZero=normal := by
    change ((U*M*V).map atZero).submatrix e.symm e.symm=_
    simp only [Matrix.map_mul (f:=atZero),L1,L2]
    change (P*L*Q).submatrix _ _=_
    rw [h]; ext i j; simp [normal]
  have oa : A.map atZero=1 := congrArg (fun W => W.submatrix Sum.inl Sum.inl) norm
  have ob : B.map atZero=0 := congrArg (fun W => W.submatrix Sum.inl Sum.inr) norm
  have oc : C'.map atZero=0 := congrArg (fun W => W.submatrix Sum.inr Sum.inl) norm
  have od : D.map atZero=0 := congrArg (fun W => W.submatrix Sum.inr Sum.inr) norm
  have dt (N : Sq m Poly4) : atZero N.det=(N.map atZero).det := atZero.map_det N
  have uP : atZero U.det=1 := by
    rw [dt,L1]; exact (by decide : ∀ x : Two,x≠0 → x=1) _ ((isUnit_iff_isUnit_det _).mp hP).ne_zero
  have uQ : atZero V.det=1 := by
    rw [dt,L2]; exact (by decide : ∀ x : Two,x≠0 → x=1) _ ((isUnit_iff_isUnit_det _).mp hQ).ne_zero
  have uA : atZero A.det=1 := by
    exact (atZero.map_det A).trans ((congrArg det oa).trans det_one)
  refine ⟨⟨A.det • D-C'*A.adjugate*B,A.det^(Fintype.card (Fin m)-L.rank)*(U.det*V.det),A.det,?_,uA,?_,?_⟩⟩
  · simp [uA,uP,uQ]
  · ext i j
    have base := congrFun (congrFun od i) j
    change atZero (A.det * D i j - (C'*A.adjugate*B) i j)=0
    rw [map_sub,map_mul,uA,one_mul]; change atZero (D i j)=0 at base
    rw [base,zero_sub,neg_eq_zero]
    change ((C'*A.adjugate*B).map atZero) i j=0
    have zz : (C'*A.adjugate*B).map atZero=0 := by rw [Matrix.map_mul (f:=atZero),Matrix.map_mul (f:=atZero),oc,Matrix.zero_mul,Matrix.zero_mul]
    exact congrFun (congrFun zz i) j
  · have eqn := schur_cross A B C' D
    rw [hT] at eqn
    dsimp only [T] at eqn
    rw [det_submatrix_equiv_self,det_mul,det_mul,hM] at eqn
    rw [←eqn,Fintype.card_fin]; ring

end
end DCAudit
