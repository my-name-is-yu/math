import Core.DCAuditLocal
namespace DCAudit
noncomputable section
open Matrix Polynomial Finset
variable {R : Type*} [CommRing R] (f : Four →+* R)

/-- Substitute the straight line t ↦ tx into a polynomial with mod-four coefficients. -/
def cv (x : M3 R) : Poly4 →+* R[X] := MvPolynomial.eval₂Hom (C.comp f)
  (fun i => C (x i.1 i.2)*X)

def zval (p : Poly4) : R := f (MvPolynomial.constantCoeff p)
def grad (p : Poly4) : M3 R →ₗ[R] R where
  toFun x := ∑ i : Vars, zval f (MvPolynomial.pderiv i p)*x i.1 i.2
  map_add' _ _ := by simp [mul_add,sum_add_distrib]
  map_smul' _ _ := by simp [mul_left_comm,mul_sum]

private theorem grad_Xmul (p : Poly4) (j : Vars) (x : M3 R) :
    grad f (p*MvPolynomial.X j) x=zval f p*x j.1 j.2 := by
  classical
  simp [grad,zval,Derivation.leibniz,MvPolynomial.pderiv_X,Pi.single_apply,apply_ite,ite_mul]

theorem jets (p : Poly4) (x : M3 R) :
    (cv f x p).coeff 0=zval f p ∧ (cv f x p).coeff 1=grad f p x := by
  classical
  induction p using MvPolynomial.induction_on with
  | C a => simp [cv,zval,grad]
  | add p q hp hq =>
    simp [map_add,coeff_add,zval,grad,add_mul,sum_add_distrib] at *
    grind
  | mul_X p j ih =>
    have sx : cv f x (MvPolynomial.X j)=C (x j.1 j.2)*X := by simp [cv]
    simp [sx,←mul_assoc,coeff_mul_X,zval,grad_Xmul,ih.1]

def tangent {d : ℕ} (S : Sq d Poly4) : M3 R →ₗ[R] Sq d R where
  toFun x i j := grad f (S i j) x
  map_add' _ _ := by ext; simp; rfl
  map_smul' _ _ := by ext; simp; rfl

theorem tangent_map {R' : Type*} [CommRing R'] (g : R →+* R') {d : ℕ} (S : Sq d Poly4) (x : M3 R) :
    (tangent f S x).map g = tangent (g.comp f) S (x.map g) := by
  funext i j
  change g (∑ p : Vars, zval f (MvPolynomial.pderiv p (S i j)) * x p.1 p.2) =
    ∑ p : Vars, zval (g.comp f) (MvPolynomial.pderiv p (S i j)) * g (x p.1 p.2)
  simp [zval]

end
end DCAudit
