import Core.ModFourArrowJetGrowth
import Core.DCLadderGrowth

namespace DCHessian
noncomputable section
open Matrix Polynomial Finset
variable {R S ι : Type*} [CommRing R] [CommRing S] [Fintype ι] [DecidableEq ι]

abbrev Mat (ι R : Type*) := Matrix ι ι R
def line (A H : Mat ι R) : Mat ι R[X] := A.map C + (X : R[X]) • H.map C
def detQ (A H : Mat ι R) := (line A H).det.coeff 2
def perQ (A H : Mat ι R) := (line A H).permanent.coeff 2
def polar {V : Type*} [Add V] (q : V → R) (x y : V) := q (x+y)-q x-q y

theorem line_map (f : R →+* S) (A H : Mat ι R) :
    (line A H).map (Polynomial.mapRingHom f)=line (A.map f) (H.map f) := by
  ext i j : 1; simp [line,Matrix.map_apply,smul_eq_mul]

theorem perQ_map (f : R →+* S) (A H : Mat ι R) :
    f (perQ A H)=perQ (A.map f) (H.map f) := by
  unfold perQ
  rw [←Polynomial.coeff_map,←line_map, DCAudit.map_permanent]; rfl

abbrev Jet (R : Type*) [CommRing R] := AdjoinRoot (Polynomial.X^3 : R[X])
abbrev trunc (R : Type*) [CommRing R] := AdjoinRoot.mk (Polynomial.X^3 : R[X])
abbrev const (R : Type*) [CommRing R] := AdjoinRoot.of (Polynomial.X^3 : R[X])
abbrev eps (R : Type*) [CommRing R] := AdjoinRoot.root (Polynomial.X^3 : R[X])

theorem cube : eps R ^3=0 := by
  change (trunc R X)^3=0; rw [←map_pow]; exact AdjoinRoot.mk_self

theorem jet_line (A H : Mat ι R) : (line A H).map (trunc R)=A.map (const R)+eps R • H.map (const R) := by
  ext i j : 1; simp [line,Matrix.map_apply,smul_eq_mul]; exact mul_comm _ _

theorem read_degree_two {p : R[X]} {a b : R}
    (h : trunc R p=eps R*const R a+eps R^2*const R b) : p.coeff 2=b := by
  let q : R[X] := X*C a+X^2*C b
  have eqn : trunc R p=trunc R q := by
    dsimp only [q]; rw [map_add,map_mul,map_mul,map_pow]; exact h
  have hh := X_pow_dvd_iff.mp (AdjoinRoot.mk_eq_mk.mp eqn) 2 (by decide)
  rw [coeff_sub,sub_eq_zero] at hh
  simpa [q,coeff_X_pow_mul',coeff_X_mul] using hh

abbrev Border (r : ℕ) := Fin r ⊕ Fin 1
def base (r : ℕ) : Mat (Border r) R := fromBlocks 1 0 0 0
def corner {r : ℕ} (H : Mat (Border r) R) := H (.inr 0) (.inr 0)
def inner {r : ℕ} (H : Mat (Border r) R) := H.submatrix Sum.inl Sum.inl
def quad {r : ℕ} (H : Mat (Border r) R) :=
  corner H*(inner H).trace-∑ i : Fin r,H (.inr 0) (.inl i)*H (.inl i) (.inr 0)

theorem normal_quad {r : ℕ} (H : Mat (Border r) R) : detQ (base r) H=quad H := by
  let f := const R
  let G := H.map f
  let u := G.submatrix Sum.inr Sum.inl
  let v := G.submatrix Sum.inl Sum.inr
  let a := corner G
  have h := ModFourGrowth.regular_jet (inner G) u v a (eps R) cube
  apply read_degree_two (a:=corner H)
  change trunc R (line (base r) H).det=_
  rw [(trunc R).map_det]
  change ((line (base r) H).map (trunc R)).det=_
  rw [jet_line]
  have form : (base r).map f + eps R • G = fromBlocks (1+eps R • inner G) (eps R • v) (eps R • u) (!![eps R*a]) := by
    ext i j : 1; rcases i with i|i <;> rcases j with j|j
    · simp [base,inner,Matrix.one_apply,apply_ite,Matrix.map_apply]
    · simp [base,v,Matrix.map_apply]
    · simp [base,u,Matrix.map_apply]
    · fin_cases i; fin_cases j; simp [base,a,corner,Matrix.map_apply,smul_eq_mul]
  rw [show (base r).map (const R)+eps R • H.map (const R)=(base r).map f+eps R • G from rfl, form,h]
  simp [a,corner,inner,G,u,v,quad,Matrix.trace,Matrix.mul_apply,Matrix.map_apply,f,map_sum]

/-- The quadratic jet factors into r+1 products; its polar factors through
two copies of this free module, over any commutative coefficient ring. -/
theorem normal_width {J : Type*} {r : ℕ} (H : J → Mat (Border r) R) :
    ∃ P Q : Matrix (Option (Fin r)) J R, ∀ i j,
      polar (detQ (base r)) (H i) (H j)=(Pᵀ*Q+Qᵀ*P) i j := by
  let p (Y : Mat (Border r) R) : Option (Fin r) → R := fun o => o.elim (corner Y) (fun i => -Y (.inr 0) (.inl i))
  let q (Y : Mat (Border r) R) : Option (Fin r) → R := fun o => o.elim (inner Y).trace (fun i => Y (.inl i) (.inr 0))
  refine ⟨fun o i => p (H i) o,fun o i => q (H i) o,?_⟩
  intro i j; change _=(∑ o,p (H i) o*q (H j) o)+(∑ o,q (H i) o*p (H j) o)
  simp only [polar,normal_quad,quad,Matrix.add_apply,Matrix.mul_apply,transpose_apply,Fintype.sum_option]
  simp [p,q,corner,inner,Matrix.submatrix_add,trace_add,add_mul,mul_add,sum_add_distrib,Matrix.add_apply]
  ring_nf
  simp [mul_comm] <;> ring

end
end DCHessian
