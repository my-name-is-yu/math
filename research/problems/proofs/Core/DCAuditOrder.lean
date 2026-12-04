import Core.ModFourRegular
open Matrix Polynomial Finset
namespace DCAudit
noncomputable section
variable {k : Type*} [Field k]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
abbrev Mat (ι k : Type*) := Matrix ι ι k

/-- Formal restriction to the line through A with direction H. -/
def line (A H : Mat ι k) : Mat ι k[X] := A.map C + (X:k[X]) • H.map C

omit [Fintype ι] [DecidableEq ι] in
theorem eval_line (A H : Mat ι k) (t : k) :
    (line A H).map (evalRingHom t)=A+t • H := by
  ext i j; simp [line]; exact mul_comm _ _

omit [DecidableEq ι] in
theorem line_transport (P A H Q : Mat ι k) :
    line (P*A*Q) (P*H*Q)=P.map C * line A H * Q.map C := by
  simp only [line,Matrix.map_mul (f:=C),Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.smul_mul]

variable {a b : Type*} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
def normal : Mat (a ⊕ b) k := fromBlocks 1 0 0 0
def missing : Mat (a ⊕ b) k := fromBlocks 0 0 0 1

theorem normal_order (H : Mat (a ⊕ b) k) :
    (X : k[X])^Fintype.card b ∣ (line normal H).det := by
  let B : Mat (a ⊕ b) k[X] := Matrix.of fun i j => match i with
    | .inl p => line normal H (.inl p) j
    | .inr p => C (H (.inr p) j)
  let g : a ⊕ b → k[X] := Sum.elim (fun _ => 1) (fun _ => X)
  have eqn : line normal H = diagonal g * B := by
    ext i j : 2; rw [diagonal_mul]; cases i <;> cases j <;> simp [B,g,line,normal]
  rw [eqn,det_mul,det_diagonal]
  simp [g,Fintype.prod_sum_type]

theorem transversal :
    (line (normal (a:=a) (b:=b) (k:=k)) missing).det=X^Fintype.card b := by
  have eqn : line (normal (a:=a) (b:=b) (k:=k)) missing =
      diagonal (Sum.elim (fun _ : a => (1:k[X])) (fun _ : b => X)) := by
    ext i j : 2; cases i <;> cases j <;> simp [normal,missing,line,Matrix.one_apply,diagonal_apply,apply_ite]
  rw [eqn,det_diagonal]; simp [Fintype.prod_sum_type]

theorem rank_order (A : Mat ι k) (l : ℕ) :
    (∀ H : Mat ι k, (X:k[X])^l ∣ (line A H).det) ↔ l ≤ Fintype.card ι - A.rank := by
  classical
  obtain ⟨P,Q,e,hP,hQ,he⟩ := A.exists_rank_normal_form
  let f (H : Mat ι k) := (P*H*Q).submatrix e.symm e.symm
  have hA : f A=normal := by
    dsimp only [f]; rw [he]; ext i j; simp [normal]
  have hd (H : Mat ι k) : (line (f A) (f H)).det = C P.det*(line A H).det*C Q.det := by
    have eqn : line (f A) (f H) = (line (P*A*Q) (P*H*Q)).submatrix e.symm e.symm := rfl
    rw [eqn,det_submatrix_equiv_self,line_transport,det_mul,det_mul]; exact congrArg₂ (· * ·) (congrArg (· * (line A H).det) (C.map_det P).symm) (C.map_det Q).symm
  have hp := (Matrix.isUnit_iff_isUnit_det _).mp hP
  have hq := (Matrix.isUnit_iff_isUnit_det _).mp hQ
  have iff' (H : Mat ι k) : (X:k[X])^l ∣ (line normal (f H)).det ↔ (X:k[X])^l ∣ (line A H).det := by
    rw [← hA,hd, (hq.map (C : k →+* k[X])).dvd_mul_right, (hp.map (C : k →+* k[X])).dvd_mul_left]
  constructor
  · intro all
    let H : Mat ι k := P⁻¹ * (missing.submatrix e e) * Q⁻¹
    have hh : f H=missing := by
      dsimp only [H,f]; simp only [← Matrix.mul_assoc,Matrix.mul_nonsing_inv _ hp,Matrix.one_mul]; rw [Matrix.mul_assoc,Matrix.nonsing_inv_mul _ hq,Matrix.mul_one]; ext i j; simp
    have z := (iff' H).mpr (all H)
    rw [hh,transversal,Fintype.card_fin] at z
    exact (pow_dvd_pow_iff (Polynomial.X_ne_zero (R:=k)) (Polynomial.not_isUnit_X)).mp z
  · intro le H
    apply (iff' H).mp
    exact (pow_dvd_pow X le).trans (by simpa using normal_order (f H))

/-- Every directional formal derivative, hence every partial derivative, vanishes. -/
theorem lemmaB {n m : ℕ} (A : ModFourDC.Sq m k) (F : ModFourDC.Sq n k →ₗ[k] ModFourDC.Sq m k)
    (x : ModFourDC.Sq n k) (h : 2 ≤ m - (A + F x).rank) (y : ModFourDC.Sq n k) :
    ((line (A+F x) (F y)).det).coeff 1=0 :=
  X_pow_dvd_iff.mp ((rank_order (A+F x) 2).mpr (by simpa using h) (F y)) 1 (by decide)

end
end DCAudit
