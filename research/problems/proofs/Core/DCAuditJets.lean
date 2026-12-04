import Core.DCAuditOrder
namespace DCAudit
noncomputable section
open Matrix Polynomial
variable {k : Type*} [Field k] {r : ℕ}
abbrev Border (r : ℕ) := Fin r ⊕ Fin 1
abbrev edge {r : ℕ} : Border r := Sum.inr 0

private def scaleBorder (r : ℕ) (k : Type*) [Field k] : Mat (Border r) k[X] :=
  diagonal (Sum.elim (fun _ => 1) (fun _ => X))

private theorem scale_det : (scaleBorder r k).det=X := by
  simp [scaleBorder,det_diagonal,Fintype.prod_sum_type]

/-- Remove one factor of the line parameter from the last row. -/
private def stripRow (H : Mat (Border r) k) : Mat (Border r) k[X] := Matrix.of fun i j =>
  match i with
  | .inl p => line normal H (.inl p) j
  | .inr p => C (H (.inr p) j)

private theorem row_det (H : Mat (Border r) k) :
    (line normal H).det=X*(stripRow H).det := by
  have e : line normal H = scaleBorder r k * stripRow H := by
    ext i j : 2; cases i <;> cases j <;> simp [scaleBorder,diagonal_mul,stripRow,line,normal]
  rw [e,det_mul,scale_det]

private theorem row_eval (H : Mat (Border r) k) :
    (stripRow H).det.eval 0 = H edge edge := by
  let bottom := H.submatrix Sum.inr Sum.inr
  have eqn : (stripRow H).map (evalRingHom 0) =
      fromBlocks 1 0 (H.submatrix Sum.inr Sum.inl) bottom := by
    ext i j; cases i <;> cases j <;> simp [stripRow,line,normal,bottom]
  change (evalRingHom (0:k)) (stripRow H).det = _
  rw [(evalRingHom (0:k)).map_det]
  change ((stripRow H).map (evalRingHom 0)).det=_
  rw [eqn,det_fromBlocks_zero₁₂,det_one,one_mul,det_fin_one]; rfl

private theorem zero_of_higher (a : ℕ) (P : k[X]) (h : X^(a+1) ∣ X^a*P) :
    P.eval 0=0 := by
  rw [pow_succ,mul_dvd_mul_iff_left (pow_ne_zero _ X_ne_zero),X_dvd_iff] at h
  simpa [coeff_zero_eq_eval_zero] using h

theorem corner_zero (H : Mat (Border r) k) (h : (X:k[X])^2 ∣ (line normal H).det) :
    H edge edge=0 := by
  rw [row_det] at h
  rw [← row_eval H]
  exact zero_of_higher 1 _ (by simpa using h)

/-- Expose one factor from the border row and one from the border column. -/
private def stripBoth (A H : Mat (Border r) k) : Mat (Border r) k[X] :=
  fromBlocks ((line A H).submatrix Sum.inl Sum.inl)
    ((H.submatrix Sum.inl Sum.inr).map C) ((H.submatrix Sum.inr Sum.inl).map C) 0

theorem double_factor (A H : Mat (Border r) k) (row : ∀ j,A edge j=0)
    (col : ∀ i,A i edge=0) (corner : H edge edge=0) :
    (line A H).det=X^2*(stripBoth A H).det := by
  have eqn : line A H=scaleBorder r k * stripBoth A H * scaleBorder r k := by
    ext i j : 2
    simp only [scaleBorder,mul_diagonal,diagonal_mul]
    rcases i with i|i <;> rcases j with j|j
    · simp [stripBoth]
    · fin_cases j; simp [stripBoth,line,edge] at *; simp_all
    · fin_cases i; simp [stripBoth,line,edge] at *; simp_all
    · fin_cases i; fin_cases j; simp [stripBoth,line,edge] at *; simp_all
  rw [eqn,det_mul,det_mul,scale_det]; ring

theorem quadratic_null (H : Mat (Border r) k) (h : (X:k[X])^3 ∣ (line normal H).det) :
    (∑ i : Fin r,H edge (.inl i)*H (.inl i) edge)=0 := by
  have hz := corner_zero H ((pow_dvd_pow X (by decide : 2≤3)).trans h)
  rw [double_factor normal H (by rintro (j|j) <;> simp [normal,edge])
    (by rintro (i|i) <;> simp [normal,edge]) hz] at h
  have z := zero_of_higher 2 _ h
  have eqn : (stripBoth normal H).map (evalRingHom 0)=
      fromBlocks 1 (H.submatrix Sum.inl Sum.inr) (H.submatrix Sum.inr Sum.inl) 0 := by
    ext i j; cases i <;> cases j <;> simp [stripBoth,line,normal]
  change (evalRingHom (0:k)) (stripBoth normal H).det=0 at z
  rw [(evalRingHom (0:k)).map_det] at z
  change ((stripBoth normal H).map (evalRingHom 0)).det=0 at z
  rw [eqn,det_fromBlocks_one₁₁,Matrix.det_fin_one] at z
  simpa [Matrix.mul_apply,edge] using z

end
end DCAudit
