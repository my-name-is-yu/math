import Core.DCLadderBase
namespace DCLadder
noncomputable section
open Matrix Polynomial Module DCAudit
variable {k : Type*} [Field k] {n l : ℕ}

structure Jet (a h : Sq n k) (l : ℕ) where
  Q : Sq n k → k
  coeff : ∀ s y, ((line (a+s • h) y).det).coeff 2=s^l*Q y
  embed : Sq 2 k →ₗ[k] Sq n k
  scale : k
  nz : scale≠0
  test : ∀ z,Q (embed z)=scale*z.det

/-- Strip the two zero rows at the constant term, leaving the transverse
two-by-two minor independently of the other entries of the direction. -/
theorem input_second (A : Sq l k) (H : Mat (Fin l ⊕ Fin 2) k) :
    ((line (fromBlocks A 0 0 (0:Sq 2 k)) H).det).coeff 2=
      A.det*(H.submatrix Sum.inr Sum.inr).det := by
  let a := fromBlocks A 0 0 (0:Sq 2 k)
  let T : Mat (Fin l ⊕ Fin 2) k[X] := Matrix.of fun i j => match i with
    | .inl p => line a H (.inl p) j
    | .inr p => C (H (.inr p) j)
  let g : Fin l ⊕ Fin 2 → k[X] := Sum.elim (fun _ => 1) (fun _ => X)
  have eqn : line a H=diagonal g*T := by
    ext i j : 2; rw [diagonal_mul]; cases i <;> cases j <;> simp [g,T,line,a]
  have detg : (diagonal g).det=X^2 := by simp [det_diagonal,g,Fintype.prod_sum_type]
  have ev : T.map (evalRingHom 0)=
      fromBlocks A 0 (H.submatrix Sum.inr Sum.inl) (H.submatrix Sum.inr Sum.inr) := by
    ext i j; cases i <;> cases j <;> simp [T,line,a]
  rw [eqn,det_mul,detg,coeff_X_pow_mul',if_pos (le_refl 2),Nat.sub_self,coeff_zero_eq_eval_zero]
  exact ((evalRingHom (0:k)).map_det T).trans (by change (T.map (evalRingHom 0)).det=_; rw [ev,det_fromBlocks_zero₁₂])

/-- The joint normal form only constrains the constant block of the
two-parameter input. It also allows a nonzero rank-one base point. -/
theorem jet_of_blocks (a h : Sq n k) (P Q : Sq n k) (e : Fin n ≃ Fin l ⊕ Fin 2)
    (hp : P.det≠0) (hq : Q.det≠0) (A D : Sq l k)
    (base : (P*a*Q).submatrix e.symm e.symm=fromBlocks A 0 0 (0:Sq 2 k))
    (dir : (P*h*Q).submatrix e.symm e.symm=fromBlocks D 0 0 (0:Sq 2 k))
    (lead : ∀ s : k,(A+s • D).det=s^l) : Nonempty (Jet a h l) := by
  let f (x : Sq n k) := (P*x*Q).submatrix e.symm e.symm
  let η := P.det*Q.det
  have nη : η≠0 := mul_ne_zero hp hq
  let block (z : Sq 2 k) : Sq n k := (fromBlocks (0:Sq l k) 0 0 z).submatrix e e
  let insert : Sq 2 k →ₗ[k] Sq n k := {
    toFun z := P⁻¹*block z*Q⁻¹
    map_add' z w := by
      have h1 : fromBlocks (0:Sq l k) 0 0 (z+w)=fromBlocks 0 0 0 z+fromBlocks 0 0 0 w := by
        ext i j; cases i <;> cases j <;> simp
      have h2 : block (z+w)=block z+block w := congrArg (fun Z => Z.submatrix e e) h1
      rw [h2,Matrix.mul_add,Matrix.add_mul]
    map_smul' t z := by
      have h1 : fromBlocks (0:Sq l k) 0 0 (t • z)=t • fromBlocks 0 0 0 z := by
        ext i j; cases i <;> cases j <;> simp
      have h2 : block (t • z)=t • block z := congrArg (fun Z => Z.submatrix e e) h1
      rw [h2,Matrix.mul_smul,Matrix.smul_mul]; rfl }
  have section' (z) : f (insert z)=fromBlocks 0 0 0 z := by
    dsimp only [f,insert,LinearMap.coe_mk,AddHom.coe_mk]
    simp only [← Matrix.mul_assoc,Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hp),Matrix.one_mul]
    rw [Matrix.mul_assoc,Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hq),Matrix.mul_one]
    ext i j; simp [block]
  refine ⟨⟨fun y => η⁻¹*((f y).submatrix Sum.inr Sum.inr).det,?_,insert,η⁻¹,inv_ne_zero nη,?_⟩⟩
  · intro s y
    have eqn : (line (f (a+s • h)) (f y)).det=C η*(line (a+s • h) y).det := by
      change ((line (P*(a+s • h)*Q) (P*y*Q)).submatrix e.symm e.symm).det=_
      rw [det_submatrix_equiv_self,line_transport,det_mul,det_mul]
      have cp : (P.map (C : k →+* k[X])).det=C P.det := (C.map_det P).symm
      have cq : (Q.map (C : k →+* k[X])).det=C Q.det := (C.map_det Q).symm
      rw [cp,cq]
      simp [η]; ring
    have form : f (a+s • h)=fromBlocks (A+s • D) 0 0 (0:Sq 2 k) := by
      have add : f (a+s • h)=f a+s • f h := by simp [f,Matrix.mul_add,Matrix.add_mul]; rfl
      rw [add]; change (P*a*Q).submatrix e.symm e.symm+s • (P*h*Q).submatrix e.symm e.symm=_
      rw [base,dir]; ext i j; cases i <;> cases j <;> simp
    rw [form] at eqn
    have hh := congrArg (fun p : k[X] => p.coeff 2) eqn
    simp only [input_second,lead,coeff_C_mul] at hh
    field_simp; linear_combination -hh
  · intro z; rw [section']; rfl

theorem jet_at_zero (h : Sq n k) (rank : n-h.rank=2) : Nonempty (Jet 0 h h.rank) := by
  obtain ⟨P,Q,e,hp,hq,he⟩ := h.exists_rank_normal_form
  have diff : Fintype.card (Fin n)-h.rank=2 := by simpa using rank
  generalize hnum : Fintype.card (Fin n)-h.rank=d at e he
  have two := hnum.symm.trans diff
  clear hnum; subst d
  apply jet_of_blocks 0 h P Q e ((isUnit_iff_isUnit_det _).mp hp).ne_zero
    ((isUnit_iff_isUnit_det _).mp hq).ne_zero (0:Sq h.rank k) 1
  · ext i j; cases i <;> cases j <;> simp
  · rw [he]; ext; simp
  · intro s; simp [det_smul]
end
end DCLadder
