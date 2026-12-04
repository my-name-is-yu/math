import Core.DCLadderBase

namespace DCLadder
noncomputable section
open Matrix Polynomial Finset DCAudit
variable {k : Type*} [Field k] {r : ℕ}
abbrev Row (r : ℕ) (k : Type*) := Matrix (Fin 1) (Fin r) k
abbrev Col (r : ℕ) (k : Type*) := Matrix (Fin r) (Fin 1) k

/-- Taking the second coefficient removes the two border factors. -/
theorem second_border (J D : Sq r k) (u : Row r k) (v : Col r k) :
    ((line (fromBlocks J 0 0 (0 : Sq 1 k)) (fromBlocks D v u 0)).det).coeff 2 =
      (fromBlocks J v u (0 : Sq 1 k)).det := by
  let a := fromBlocks J 0 0 (0 : Sq 1 k)
  let h := fromBlocks D v u (0 : Sq 1 k)
  have z := double_factor a h (by rintro (i|i) <;> rfl) (by rintro (i|i) <;> rfl) rfl
  rw [z,coeff_X_pow_mul',if_pos (le_refl 2),Nat.sub_self,coeff_zero_eq_eval_zero]
  change (evalRingHom (0:k)) (fromBlocks _ _ _ _).det=_
  rw [(evalRingHom (0:k)).map_det]
  apply congrArg Matrix.det; ext i j : 1; cases i <;> cases j
  · change (line a h (.inl _) (.inl _)).eval 0=J _ _
    simp [line,a]
  · change (C (v _ _)).eval 0=_; simp
  · change (C (u _ _)).eval 0=_; simp
  · change (0:k[X]).eval 0=0; simp

theorem border_adjugate {R : Type*} [CommRing R] [IsDomain R] (J : Sq r R)
    (u : Row r R) (v : Col r R) (unit : J.det≠0) :
    (fromBlocks J v u (0 : Sq 1 R)).det= -(u*J.adjugate*v) 0 0 := by
  let T := fromBlocks (1 : Sq r R) 0 (-(u*J.adjugate)) (J.det • (1:Sq 1 R))
  have he : T*fromBlocks J v u (0:Sq 1 R)=fromBlocks J v 0 (-(u*J.adjugate*v)) := by
    simp [T,fromBlocks_multiply,Matrix.mul_assoc,adjugate_mul,Matrix.smul_mul,Matrix.mul_smul]
  have dets := congrArg Matrix.det he
  simp [T,det_mul,det_fromBlocks_zero₁₂,det_fromBlocks_zero₂₁,det_smul,det_fin_one] at dets
  exact mul_left_cancel₀ unit (by simpa only [mul_neg] using dets)

/-- Read the initial moments of a polynomial recurrence without dividing
by the characteristic, or by a factorial. -/
theorem scalar_moments (p : ℕ → k[X]) (u : ℕ → k) (d : k[X]) (c : k) (l : ℕ)
    (base : d.eval 0=1) (eqn : ∀ j,p j+X*p (j+1)=C (u j)*d)
    (first : p 0=X^l*C c) :
    (∀ j,j<l → u j=0) ∧ u l=(-1)^l*c := by
  have chain (j) (hj : j≤l) : p j=X^(l-j)*C ((-1)^j*c) := by
    induction j with
    | zero => simpa using first
    | succ j ih =>
      have lt : j<l := by omega
      have pos : l-j≠0 := by omega
      have h := eqn j
      rw [ih (by omega)] at h
      have ev := congrArg (Polynomial.eval 0) h
      simp [pos,base] at ev
      rw [←ev,map_zero,zero_mul] at h
      apply mul_left_cancel₀ (X_ne_zero (R:=k))
      calc X*p (j+1)= -(X^(l-j)*C ((-1)^j*c)) := by linear_combination h
           _=X*(X^(l-(j+1))*C ((-1)^(j+1)*c)) := by
             rw [show l-j=l-(j+1)+1 by omega,pow_succ X,pow_succ (-1:k)]
             simp; ring
  have at0 (j) : (p j).eval 0=u j := by
    have h := congrArg (Polynomial.eval 0) (eqn j); simpa [base] using h
  constructor
  · intro j hj; rw [←at0,chain j hj.le]; simp [show l-j≠0 by omega]
  · rw [←at0,chain l le_rfl]; simp

/-- A single rank-test direction controls all the powers of its internal block.
The parameter z has already been removed by second_border. -/
theorem border_moments [Infinite k] (D : Sq r k) (u : Row r k) (v : Col r k)
    (l : ℕ) (q : k) (identity : ∀ s : k,
      (fromBlocks (1+s • D) v u (0 : Sq 1 k)).det=s^l*q) :
    (∀ j,j<l → (u*D^j*v) 0 0=0) ∧ (u*D^l*v) 0 0=(-1)^(l+1)*q := by
  let J := line 1 D
  let c := (C : k →+* k[X])
  let x (j : ℕ) := (u*D^j).map c
  let v' := v.map c
  let p (j : ℕ) := (x j*J.adjugate*v') 0 0
  let m (j : ℕ) := (u*D^j*v) 0 0
  have base : J.det.eval 0=1 := by rw [line_value]; simp
  have nz : J.det≠0 := by intro eqn; simp [eqn] at base
  have first : (fromBlocks J v' (u.map c) (0:Sq 1 k[X])).det=X^l*C q := by
    apply Polynomial.funext; intro s
    change (evalRingHom s) _=_
    rw [(evalRingHom s).map_det]
    have mat : (fromBlocks J v' (u.map c) (0:Sq 1 k[X])).map (evalRingHom s)=
        fromBlocks (1+s • D) v u (0:Sq 1 k) := by
      ext i j; rcases i with i|i <;> rcases j with j|j <;> simp [J,line,v',c]
      by_cases h : i=j <;> simp [Matrix.one_apply,h] <;> ring
    change ((fromBlocks J v' (u.map c) (0:Sq 1 k[X])).map (evalRingHom s)).det=_
    rw [mat,identity]; change s^l*q=(X^l*C q).eval s; simp; ring
  rw [border_adjugate _ _ _ nz] at first
  have step (j : ℕ) : p j+X*p (j+1)=C (m j)*J.det := by
    have product : x j*J=x j+(X:k[X]) • x (j+1) := by
      simp [x,J,line,c,pow_succ,Matrix.mul_add,Matrix.mul_smul,Matrix.mul_assoc,
        Matrix.map_mul (f:=C)]
    have eqn := congrArg (fun M : Sq r k[X] => x j*M*v') (mul_adjugate J)
    simp only [←Matrix.mul_assoc,product,Matrix.add_mul,Matrix.smul_mul,Matrix.mul_smul,
      Matrix.mul_one] at eqn
    have h := congrFun (congrFun eqn 0) 0
    change p j+X*p (j+1) = J.det * (x j*v') 0 0 at h
    rw [h,mul_comm J.det]
    apply congrArg (· * J.det)
    have eqm : (u*D^j*v).map c=x j*v' := Matrix.map_mul (f:=c)
    exact congrFun (congrFun eqm.symm 0) 0
  have p0 : p 0=X^l*C (-q) := by
    simp [p,x]
    simpa [neg_mul,mul_neg] using congrArg Neg.neg first
  have h := scalar_moments p m J.det (-q) l base step p0
  simpa [m,pow_succ,mul_assoc] using h

end
end DCLadder
